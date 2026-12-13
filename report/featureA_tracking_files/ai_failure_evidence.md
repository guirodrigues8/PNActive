# Feature A (ErrorBank, UC-02): Evidência da sugestão da IA que falhou

Ficheiro: `ai_evidence_v0.dfy.txt` (versão 0, gerada pela IA a partir do prompt do tutorial "From BDD to Dafny")
Comando: `dafny verify` sobre a versão 0
Resultado: **14 verified, 6 errors** (mais um aviso de estilo)

## 1. Output do verificador (tal como saiu)

```
(119,34): Warning: deprecated style: a semi-colon is not needed here
(699,6):  Error: assertion might not hold      assert result == Ok(expectedId);
(800,6):  Error: assertion might not hold      assert result ==
(935,6):  Error: assertion might not hold      assert result ==
(998,6):  Error: assertion might not hold      assert result ==
(1053,6): Error: assertion might not hold      assert firstResult.Ok?;
(1068,6): Error: assertion might not hold      assert secondResult.Ok?;

Dafny program verifier finished with 14 verified, 6 errors
```

## 2. Diagnóstico

Cenário atribuído pela ordem no ficheiro (confirmar abrindo as linhas).

| Linha | Cenário | Asserção | Porque não se prova |
|-------|---------|----------|---------------------|
| 699 | `Scenario_RegisterError` | `result == Ok(expectedId)` | O contrato do `Save` só dizia "se Ok então...", nunca que um pedido válido devolve Ok |
| 800 | `Scenario_MissingTopic` | `result == Failure("A seleção...")` | O contrato não fixava o resultado para tema em falta |
| 935 | `Scenario_SchedulerUnavailable` | `result == Failure("A gravação falhou...")` | Nada obrigava o `Save` a falhar com o agendador indisponível |
| 998 | `Scenario_InvalidTopic` | `result == Failure("...catálogo")` | Idem para tema fora do catálogo |
| 1053 | `Scenario_DistinctIds` | `firstResult.Ok?` | Nada garantia o sucesso |
| 1068 | `Scenario_DistinctIds` | `secondResult.Ok?` | Idem |

O `Save` em si verifica (os 14 verified). Mas o contrato era tão fraco que um `Save` que nunca grava nada também o cumpriria (confirmado pela mutação M1b na versão final: só o contrato novo a rejeita).

## 3. Causas

1. **Contrato unidirecional:** descrevia o que acontece em caso de sucesso e que uma falha não altera o estado, mas não dizia **quando** o `Save` tem de ter sucesso ou de falhar.
2. **Cenários sem precondição:** não diziam se o tema estava no catálogo; o Dafny tratava o `catalog` como arbitrário.

Só aparecem as asserções (e não as pós-condições dos cenários) porque o Dafny assume cada asserção depois de a reportar como falhada, e as consequências passam vacuamente.

## 4. Correção

- Quatro pós-condições de caso no `Save`: tema ausente, tema fora do catálogo, agendador indisponível (todos devolvem `Failure(...)`), e pedido válido com agendador disponível (devolve `Ok(old(nextId))`).
- `requires "..." in catalog` (ou `!in catalog`) nos cenários que dependem do catálogo.
- Retirado o `;` do `const REVIEW_DELAY`.
- Resultado: versão final verifica sem erros; ver `mutation_log_feature_A.md`.

## 5. O que a IA não percebeu

- **Previu o risco no sítio errado.** A IA antecipou dificuldades técnicas de prova (destrutores como `result.id`, indexação e fatiamento de sequências). O problema real era um buraco semântico: o contrato não dizia quando o `Save` tem sucesso.
- **Parecia completo.** Tinha cabeçalho de rastreabilidade, comentários em todo o lado e cenários para cada passo BDD, mas os cenários não eram prováveis. A completude aparente escondeu o contrato fraco.
- **Avisou que não tinha corrido o verificador.** Foi honesto, mas o aviso listava os pontos de dificuldade errados.
- **Acrescentou um cenário que não existe no D2** (tema fora do catálogo), a rever na rastreabilidade.