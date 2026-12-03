# Smoke

## Abstract

The Smoke module contains compile-time examples asserting that the shared foundation's registry resolution, substitution, discharge, and derivability pieces evaluate as specified. Inputs are Lean-level example terms; outputs are compile success or failure.

## Formal Definitions

The module declares no new types or functions. It contains five `example` commands with the following statements:

```lean
example : ruleOf "implication_elim" = some .impE
example : (DiagCode.W004).severity = .error
example : Term.subst "x" (.lit (.nat 3))
      (.all "y" (.srt .nat) (.eq (.var "x") (.var "x"))) =
    .all "y" (.srt .nat) (.eq (.lit (.nat 3)) (.lit (.nat 3)))
example : LCtx.discharge [("h", .var "P")] "h" = some []
example : Deriv .constructive [] [("h", .var "P")] (.var "P")
```

## Algorithm

No runtime algorithm: each example is a closed equation checked by `rfl`, so the Lean kernel evaluates both sides at elaboration time; the cost is the kernel's reduction of each closed term, O(term size) per example, with no input-dependent work.

## Invariants

1. The registry resolves the design.md 5.2 rule names to their identifiers.
2. The diagnostic severity table of design.md 7.2 assigns ERROR to W004 as catalogued.
3. Substitution replaces free occurrences of the target variable under binders whose names do not capture the substitute.
4. Discharge removes the innermost assumption by name.
5. The assumption rule of the derivability calculus derives a named assumption's proposition (design.md 4.1).

## Integration Points

Depends on: `L0.Basic` (ruleOf, DiagCode.severity, Term.subst, LCtx.discharge, Deriv.assume, List.Mem.head).

Depended on by: nothing; the module is a build-time evidence file consumed by `L0.lean`.

## Known Limitations

The examples cover four foundation operations only; the full behavioral coverage lives in `L0.Tests`. The examples are compiled but not executed at runtime.
