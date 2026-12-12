# PNActive — Deliverable 3 (Formal Proof)

Formal specification and verification of critical PNActive features in Dafny (RES 2026).

## Verification Setup
- **Tool:** Dafny 4.x via the official VS Code extension (`dafny-lang.ide-vscode`)
- **How to verify (VS Code):**
  1. Install the **Dafny** extension (`dafny-lang.ide-vscode`) in VS Code.
  2. Open any `.dfy` file inside `dafny/` — verification runs automatically and must report **0 errors** in the Problems tab.
- **Optional CLI verification:**
  ```bash
  dafny verify --verification-time-limit 30 dafny/errorbank_featureA/*.dfy dafny/progress_featureB/*.dfy dafny/studyblock_featureC/*.dfy
