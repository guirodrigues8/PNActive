# Feature A (ErrorBank, UC-02): Mutation test log

Ficheiro verificado: `file.dfy` (módulo `PNActiveErrorBank`)
Comando: `~/tools/dafny/dafny/dafny verify file.dfy`
Linha de base (sem mutação): **0 errors**

**Como ler a tabela:** uma mutação por linha. "Detetada" significa que o verificador falhou com erro de pós-condição (não de sintaxe). Se uma mutação continuar a verificar, o contrato tem um buraco: acrescentar a cláusula em falta e registar a correção.

## 1. Registo das mutações

| ID | Alteração ao `Save` | O que simula | Resultado | Cláusula que a detetou | Requisito | Estado |
|----|---------------------|--------------|-----------|------------------------|-----------|--------|
| M1a | Mantém o commit mas devolve `result := Failure("...")` | Grava o erro mas diz ao utilizador que falhou | Detetada (18 verified, 1 error) | `ensures` do sucesso: `result == Ok(old(nextId))` (linha 432) | UC-02 passo 7 (confirmação do registo) | Feito |
| M1b | Apaga o commit e fica só `result := Failure("...")` | `Save` que nunca grava (o contrato antigo deixava passar) | Detetada (18 verified, 1 error) | `result == Ok(old(nextId))` (linha 432) | UC-02 fluxo principal | Feito |
| M2 | `now + REVIEW_DELAY` passa a `now + 3600` | Revisão com prazo errado | Detetada (18 verified, 1 error) | `ensures Valid()` (linha 437), conjunto 2 do invariante: `dueAt == recordedAt + REVIEW_DELAY` (linha 306) | BR-07 | Feito |
| M3 | Apagar `nextId := nextId + 1;` | IDs repetidos | Detetada (18 verified, 1 error) | `ensures Valid()` (linha 437), conjunto 4 do invariante: `id < nextId` (linha 331) | UC-02 (ids únicos) | Feito |
| M4 | `if selectedTopic !in catalog` passa a `if false` | Aceita temas fora do catálogo | Detetada (18 verified, 1 error) | `ensures` do tema inválido: `result == Failure(...)` (linha 420) | Tema pertence ao catálogo (cenário extra, ver observações) | Feito |
| M5 | No ramo do agendador indisponível, acrescentar o append do erro e `nextId := nextId + 1` | **Erro guardado sem revisão** | Detetada (18 verified, 1 error) | `ensures result.Failure? ==> errors == old(errors)` (linha 486) | **BR-08** (atomicidade), UC-02 ext 7a | Feito |
| M6 | `var freshId := nextId;` passa a `var freshId := 0;` | ID não fresco | Detetada (18 verified, 1 error) | `ensures` do sucesso: `result == Ok(old(nextId))` (linha 432) | UC-02 (ids únicos) | Feito |
| M7 | `Pending` passa a `Reviewed` em `newReview` | Revisão criada já concluída | Detetada (18 verified, 1 error) | `ensures ... review.status == Pending` (linha 471) | US-12 (estado da revisão) | Feito |
| M8 | `recordedAt` (4.º argumento de `RecordedError(...)`) passa de `now` a `0` no código | Data de registo errada | Detetada (18 verified, 1 error) | `ensures Valid()` (linha 437), conjunto 2 do invariante: `dueAt == recordedAt + REVIEW_DELAY` (linha 306) | UC-02 passo 7 (data atual), BR-07 | Feito |
| M9 | `recordedAt` passa a `0` no `newError` **e** `dueAt` passa a `0 + REVIEW_DELAY` no `newReview` (mantém o `Valid()` verdadeiro) | Data de registo errada, com invariante consistente | Detetada (18 verified, 1 error) | `ensures ... recordedAt == now` (linha 467), isolada do `Valid()` | UC-02 passo 7 (data atual) | Feito |
| M10 | `nextId := nextId + 1;` passa a `nextId := nextId + 2;` (errado mas coerente com o invariante) | Alocador de ids que salta valores | Detetada (18 verified, 1 error) | `ensures ... nextId == old(nextId) + 1` (linha 481), isolada do `Valid()` | UC-02 (alocação de ids) | Feito |

"A confirmar": a cláusula esperada vem de ler o código. Substituir pelo que o Dafny realmente reportar.

## 2. Traceabilidade inversa (cláusula para requisito)

| Cláusula Dafny | Protege | Mutações que a exercitam |
|----------------|---------|--------------------------|
| `topic.None? ==> result == Failure(...)` | UC-02 ext 6a (sem tema) | por testar |
| `topic.Some? && topic.value !in catalog ==> result == Failure(...)` | Tema pertence ao catálogo | M4 |
| `... && !schedulerAvailable ==> result == Failure(...)` | UC-02 ext 7a, BR-08 | por isolar (M5 foi apanhada pela cláusula seguinte) |
| `... && schedulerAvailable ==> result == Ok(old(nextId))` | UC-02 passos 6 e 7 (sucesso) | M1a, M1b, M6 |
| `result.Failure? ==> errors == old(errors)` | BR-08 (tudo ou nada) | M5 |
| `Valid()`, conjunto 2 (`dueAt == recordedAt + REVIEW_DELAY`) | BR-07 em todos os erros guardados | M2 |
| `Valid()`, conjunto 4 (`id < nextId`) | Identidade dos erros | M3 |
| `... review.dueAt == now + REVIEW_DELAY` (explícita) | BR-07 | não isolável: redundante (ver observações) |
| `nextId == old(nextId) + 1` (explícita) | Identidade dos erros (alocador avança uma vez) | M10 (isolada); M3 apanhada antes pelo `Valid()` |
| `... review.status == Pending` | Estado inicial da revisão (US-12) | M7 |
| `... recordedAt == now` (explícita) | UC-02 passo 7 (data do registo) | M9 (isolada); M8 apanhada antes pelo `Valid()` |

## 3. Observações

1. **Só um erro por mutação.** O Dafny reporta a primeira pós-condição que falha num caminho e assume-a daí para a frente, por isso as seguintes podem ficar "mascaradas". Nas M2 e M3 foi o `Valid()` (linha 437) que apareceu, e não as pós-condições explícitas sobre `dueAt` e `nextId`. Não quer dizer que estas sejam inúteis, só que não sabemos se falhariam sozinhas.
2. **M4 e o BDD.** O cenário "tema fora do catálogo" foi acrescentado pela IA e **não existe nos cenários do Deliverable 2** (a ext. 3a do UC-02 é pesquisa sem correspondência, que é outra coisa). Para a rastreabilidade ficar completa, acrescentar este cenário ao BDD ou justificá-lo no relatório como extensão.
3. **Linhas 306 e 331.** Atribuídas aos conjuntos 2 e 4 do `Valid()` por coerência com a mutação feita. Confirmar abrindo o ficheiro nessas linhas.
4. **M8 e M9.** A primeira tentativa da M8 foi inválida (tinha sido alterada a pós-condição e não o código) e foi repetida alterando só o código, confirmado com `git diff`. A repetição foi detetada pelo `Valid()` (conjunto 2) e não pela cláusula explícita `recordedAt == now`, que ficou mascarada. A M9 altera `recordedAt` e `dueAt` em conjunto, mantendo o `Valid()` verdadeiro, e mostra que a cláusula explícita falha sozinha.
5. **M10.** Isola `nextId == old(nextId) + 1`: o incremento errado mas coerente (`+ 2`) mantém verdadeiros o `id < nextId` e a unicidade, por isso só a cláusula explícita falha.
6. **`dueAt == now + REVIEW_DELAY` é redundante.** Segue-se do conjunto 2 do `Valid()` (`dueAt == recordedAt + REVIEW_DELAY`) juntamente com `recordedAt == now`, ambos verificados antes dela. Qualquer mutação que estrague o `dueAt` viola primeiro uma dessas duas, pelo que a cláusula não pode ser isolada. É um argumento lógico, não um teste; mantém-se no contrato como documentação explícita da BR-07.
7. **M5 e a cláusula do agendador.** A M5 foi apanhada por `errors == old(errors)` (linha 486). A cláusula `!schedulerAvailable ==> Failure(...)` não falhou porque o resultado continuava a ser `Failure`; só o estado estava errado. Isto mostra que as duas cláusulas protegem coisas diferentes (resultado e estado).

## 4. Procedimento seguido (para a secção 6 do relatório)

1. Confirmar linha de base com 0 errors e fazer commit.
2. Criar branch `mutation-tests`; a versão mutada nunca vai para o `main`.
3. Aplicar **uma** mutação, correr `dafny verify`, registar o resultado.
4. Desfazer com `git checkout -- file.dfy` antes da mutação seguinte.