/- CEP:FILE: L0/Smoke.lean
CEP:WHAT: Compile-time smoke examples asserting that the shared foundation's
  registry, substitution, discharge, and derivability pieces behave as specified.
CEP:WHY: design.md 13 requires testing the language itself; these examples are the
  build-time evidence for the foundation contract.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Pure examples; a compile failure is the only failure mode.
CEP:ASSUMES: Lean 4 core only.
CEP:COST: Compile-time only.
CEP:EVIDENCE: design.md 3.1, 5.2, 8.1; the examples below.
-/

import L0.Basic

namespace L0

-- Scaffold smoke test: everything below must compile.

example : ruleOf "implication_elim" = some .impE := by rfl

example : (DiagCode.W004).severity = .error := by rfl

def smokeTerm : Term := .imp (.var "P") (.var "P")

example : Term.subst "x" (.lit (.nat 3)) (.all "y" (.srt .nat) (.eq (.var "x") (.var "x"))) =
    .all "y" (.srt .nat) (.eq (.lit (.nat 3)) (.lit (.nat 3))) := by rfl

example : LCtx.discharge [("h", .var "P")] "h" = some [] := by rfl

-- Deriv smoke test: P -> P is derivable in constructive logic (design.md 5.2 example).
example : Deriv .constructive [] [("h", .var "P")] (.var "P") :=
  .assume _ _ _ _ _ (List.Mem.head _)

end L0
