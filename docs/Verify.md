# Verify

## Abstract

The formal verification engine architecture: verification targets, specification and adapter declarations with statuses, the obligation ledger with registration and settlement, engine verdicts with completeness statuses, and the trust separation between the engine and the kernel. The module formalizes design.md L0-FOUNDATION-016. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `VerifyTarget`
- `AdapterStatus`
- `SemanticAdapter`
- `VerificationSpec`
- `Obligation`
- `Ledger`
- `registerObligation`
- `settleObligation`
- `EngineVerdict`
- `engineVerdict`
- `Authority`
- `EngineResult`
- `EngineResult.admissible`

## Algorithm

Registration and settlement are O(ledger); the verdict is O(ledger); admissibility is O(1).

## Invariants

1. Settling a registered obligation succeeds (settle_registered).
2. The verdict is deterministic (engineVerdict_det); an empty ledger verifies (engineVerdict_empty).
3. An engine verified verdict is admissible for downstream use only with a kernel certificate reference (EngineResult.admissible, example-checked).
4. Only validated adapters feed the engine (SemanticAdapter.usable).

## Integration Points

**Depends on:** see below.
**Depended on by:** see below.

Depends on: L0.Basic, L0.Diag. Depended on by: root module. The logical kernel L0.Kernel and the certificate kernel L0.CertKernel remain the acceptance authorities.

## Known Limitations

- The engine model is the obligation ledger and verdict layer; the reducer, abstract interpreters, and solver integrations are future specifications (017/018).
