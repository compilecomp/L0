# Complexity

## Abstract

The computational model, resource semantics, and complexity space: cost bound expressions with a polynomial-shape checker and degree accounting, bound specifications in which unknown cost is a legitimate declared status (never constant cost), the primitive registry with declared cost contracts, the deterministic machine step that charges exactly the declared cost and faults on unknown bounds, distinct meters for work, current/peak space, time, depth, and communication (so R(n) = (T, S, W, D, C) is representable with space tracked as peak live storage), certified complexity claims that accept unknown only with an explicit declaration, the seven-axis complexity profile with a minimum processor count and the parallel bound T_P ≥ max(W/P, D), overlapping regional classification over regions A-G, and recorded region transitions with declared causes. The module formalizes design.md L0-FOUNDATION-006 and the complexity-space continuation. Inputs are the declared data described below; outputs are the deterministic checkers, classifications, and theorems listed, all total functions over Lean 4 core types.

## Formal Definitions

- `CostBound` — `inductive CostBound | bconst : Nat → CostBound | bsize | bsum : CostBound → CostBound → CostBound | bmul : CostBound → CostBound → CostBound`: bound expressions over one size variable; `CostBound.degree : CostBound → Nat` makes the degree explicit (products add degrees).
- `polyShape (b : CostBound) : Bool` — the polynomial-shape checker: bounds built only from constants, the size variable, sums, and products.
- `BoundSpec` — `inductive BoundSpec | known : CostBound → BoundSpec | unknown`: the declared status of a cost bound. Unknown cost is a legitimate status, not equivalent to constant cost: an unknown bound is never charged and never silently replaced by `bconst k`.
- `CostContract` — `structure CostContract where bound : BoundSpec, evidence : String`: the declared cost contract with the evidence reference that vouches for it.
- `Primitive` — `structure Primitive where name : String, contract : CostContract`; `primitiveRegistry : List Primitive` registers every executable primitive; `registryOk : Bool` checks that each has named evidence and a declared bound.
- `Meters` — `structure Meters where work, spaceNow, spacePeak, time, depth, comm : Nat`: the resource meters. Space is tracked as a pair (current, peak): the peak is the maximum live storage seen so far, never a blind sum across steps (§6.3, §7.1).
- `MachineCfg` — `structure MachineCfg where op : Option String, size : Nat, meters : Meters`; `Fault` — `inductive Fault | unknownPrimitive | unboundedInput | unknownCost`.
- `machineStep (cfg : MachineCfg) : Except Fault MachineCfg` — one deterministic step: charges the declared known work bound evaluated at the input size to work, time, and depth, and raises the peak space meter to the maximum live storage seen; a registered primitive with an unknown bound faults instead of executing; unknown primitives fault.
- `machineSteps (ops : List String) (size : Nat) (m : Meters) : Except Fault Meters` — the sequential composition runner: work, time, and depth accumulate additively; space is tracked as peak live storage.
- `meterVector (m : Meters) : Nat × Nat × Nat × Nat × Nat` — the primary resource vector R(n) = (T, S, W, D, C) read off the meters (time, peak space, work, depth, communication).
- `ComplexityClaim` — `structure ComplexityClaim where className : String, bound : BoundSpec, evidence : String, declaresUnknown : Bool`; `claimCheck (c : ComplexityClaim) : Bool` accepts a known bound as a concrete class only with polynomial shape, a named class, and evidence, and accepts an unknown bound only as the explicit unknown class with the explicit declaration; `claimClass (c : ComplexityClaim) : String` returns the declared classification status.
- `ComplexityProfile` — `structure ComplexityProfile where work, depth, width, spaceAxis, comm : CostBound, pMin : Nat, timeOnP : Nat → Nat`: the seven-axis profile; `pMin` is the declared minimum (least favorable) processor count, never an implicit parameter.
- `profileOk (p : ComplexityProfile) : Bool` — every resource axis must carry a polynomial bound; `profileBoundOk (n : Nat) (p : ComplexityProfile) : Bool` verifies the parallel bound `T_P(n) ≥ max(W(n)/P, D(n))` at `pMin`, with `max 1 pMin` guarding a degenerate zero-processor declaration.
- `ProfileRegion` — `inductive ProfileRegion | sequentialBound | parallelFriendly | dependencyConstrained | spaceBound | communicationBound | superpoly | parameterized`: the region families A-G (A sequential, B highly parallel, C dependency-constrained, D memory-dominated, E communication-dominated, F superpolynomial, G parameterized).
- `classifyRegions (q : RegionQuery) : List ProfileRegion` — deterministic overlapping classification: every region whose declared condition holds over the parameter vector and evaluated resource numbers, listed once each in the fixed order A..G; an empty result is the unclassified case.
- `RegionTransition` — `structure RegionTransition where fromRegion toRegion : ProfileRegion, cause : TransitionCause` with `TransitionCause` — `inductive TransitionCause | densityGrowth | processorCountChange | representationChange | structuralParameterGrowth`; `transitionOk (t : RegionTransition) : Bool` requires distinct endpoints.

## Algorithm

`polyShape` is O(size of bound expression); `machineStep` is O(1) plus the registry lookup; `machineSteps` is O(steps); `classifyRegions` is O(1) (seven fixed condition checks); `claimCheck` is O(size of claim). Division in the parallel bound is Nat division. Region membership is decided by independent declared condition predicates over the parameter vector (input size n and structural parameter k) and the evaluated resource numbers, so classification returns a list of overlapping regions, not one box.

## Invariants

1. The step function is deterministic (`machineStep_det`).
2. Work never decreases under a successful step (`machineStep_meters_mono`).
3. Work and space are charged by distinct rules: work takes the declared contract bound; the operand footprint appears once as peak live space, and the peak dominates the transient footprint of every successful step (`machineStep_peak_ge_step`; example: three equal-size steps raise the peak to one step's footprint, not three times it).
4. Unknown-cost primitives fault instead of executing; unknown cost is never charged as a constant (`machineStep`, example-checked on the `search` primitive).
5. Claims without evidence are rejected (`claimCheck_rejects_no_evidence`).
6. An unknown bound is accepted only as the explicit unknown class with the explicit unknown declaration in the evidence; it classifies as unknown, never as O(1), whatever class name is claimed (`claimCheck`, `claimClass_unknown_not_const`, example-checked).
7. The parallel bound holds at the declared minimum processor count: T_P ≥ max(W/P, D); more processors do not remove a dependency chain, and a degenerate P = 0 falls back to the sequential bound T ≥ W (`profileBoundOk`, example-checked).
8. Region classification is deterministic (`classifyRegions_det`) and honest: each family is checked once in the fixed order A, B, C, D, E, F, G, membership overlaps freely, and no duplicates or reordering occur (example-checked, including six-family overlap).
9. A recorded region transition has distinct endpoints; a same-region "transition" is invalid (`transitionOk`).

## Integration Points

Depends on: L0.Basic, L0.Diag. Depended on by: root module (L0.lean).

Cross-module API: `machineStep (cfg : MachineCfg) : Except Fault MachineCfg`, `machineSteps (ops : List String) (size : Nat) (m : Meters) : Except Fault Meters`, `meterVector (m : Meters) : Nat × Nat × Nat × Nat × Nat`, `claimCheck (c : ComplexityClaim) : Bool`, `claimClass (c : ComplexityClaim) : String`, `profileOk (p : ComplexityProfile) : Bool`, `profileBoundOk (n : Nat) (p : ComplexityProfile) : Bool`, `classifyRegions (q : RegionQuery) : List ProfileRegion`, `transitionOk (t : RegionTransition) : Bool`, `registryOk : Bool`, `polyShape (b : CostBound) : Bool`.

## Known Limitations

- Declared cost contracts are data: the module enforces exact charging, not the truth of the bounds.
- The spec does not claim polynomial-time algorithms for NP-complete problems exist; this module formalizes accounting and claim certification, not such claims.
- Region F (superpoly) and region G (parameterized) membership is decided by pointwise witnesses at the classification point (work exceeding n² with n > 1, and declared k-sensitivity with work at least 2^k); full membership requires the formal growth proof of continuation §7.
