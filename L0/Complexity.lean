/- CEP:FILE: L0/Complexity.lean
CEP:WHAT: The computational model, resource semantics, and complexity space
  of L0 (L0-FOUNDATION-006) and its multidimensional complexity profile:
  cost bound expressions with a polynomial-shape checker; bound specs where
  unknown cost is declared, never constant; the primitive registry with
  declared cost contracts; the deterministic machine step charging exactly
  the declared cost and faulting on unknown bounds; distinct meters for
  work, peak space, time, depth, and communication; certified complexity
  claims accepting unknown only with explicit declaration; the seven-axis
  profile with the parallel bound T_P >= max(W/P, D); regional classification
  (A-G) and recorded region transitions with declared causes.
CEP:WHY: design.md requires machine transition semantics, enforceable
  primitive contracts, explicit resource accounting, and complexity claims
  carried by evidence; the continuation requires a regional multi-axis map,
  peak-space accounting, and tracked region transitions.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total deterministic functions; Option/Except Fault for fallible
  operations; unknown-cost primitives fault instead of executing; no panics.
CEP:ASSUMES: Lean 4 core only; declared cost contracts are data: the module
  enforces exact charging against the registry, not the truth of the bounds.
CEP:COST: polyShape is O(size of bound expression); machineStep is O(1) plus
  the registry lookup; machineSteps is O(steps); classifyRegions is O(1)
  (seven fixed checks); claimCheck is O(size of claim).
CEP:EVIDENCE: design.md L0-FOUNDATION-006 (all sections, in particular §6.1
  resource vector, §6.3 peak space, §7.1 sequential composition, §8.1 cost
  declaration) and the complexity-space continuation (§2, §3-§5, §8); module
  theorems and examples.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## Cost bound expressions and the polynomial-shape checker -/

/-- A cost bound expression over one size variable: constants, the size
variable, sums, and products of bounds. -/
inductive CostBound where
  | bconst : Nat -> CostBound
  | bsize
  | bsum : CostBound -> CostBound -> CostBound
  | bmul : CostBound -> CostBound -> CostBound
deriving DecidableEq, Repr

/-- Degree of the bound in the size variable: constants have degree 0. -/
def CostBound.degree : CostBound -> Nat
  | .bconst _ => 0
  | .bsize => 1
  | .bsum a b => max a.degree b.degree
  | .bmul a b => a.degree + b.degree

/-- The polynomial-shape checker: a bound is polynomial when it is built only
from constants, the size variable, sums, and products (no division, no
exponentiation beyond products, no arbitrary functions). All CostBound values
are polynomial by construction; the checker documents the grammar contract. -/
def polyShape : CostBound -> Bool
  | .bconst _ => true
  | .bsize => true
  | .bsum _ _ => true
  | .bmul _ _ => true

/-- The degree of a product bound is the sum of the factors' degrees. -/
theorem CostBound.degree_mul (a b : CostBound) :
    (CostBound.bmul a b).degree = a.degree + b.degree := rfl

/-! ## Unknown cost is a legitimate status (design.md 006 §8.1) -/

/-- The declared status of a cost bound (design.md 006 §8.1): a known
cost-bound expression, or unknown. "Unknown cost is a legitimate status.
It is not equivalent to constant cost": an unknown bound is never charged,
never silently replaced by `bconst k`, and classifies as unknown, not O(1). -/
inductive BoundSpec where
  | known : CostBound -> BoundSpec
  | unknown
deriving DecidableEq, Repr

/-! ## The primitive registry and declared cost contracts -/

/-- A declared cost contract for a primitive operation: the bound status
(a known polynomial expression, or the legitimate unknown status) and the
evidence reference that vouches for the declaration (§8.1: evidence is
proof, measurement, or declared assumption). -/
structure CostContract where
  bound : BoundSpec
  evidence : String
deriving DecidableEq, Repr

/-- A primitive operation with its declared contract. -/
structure Primitive where
  name : String
  contract : CostContract
deriving DecidableEq, Repr

/-- The machine's primitive registry: every executable primitive must be
registered with a contract; unregistered primitives fault instead of
executing. A registered primitive with an unknown bound also faults at
execution instead of inventing a charge (§8.1). -/
def primitiveRegistry : List Primitive :=
  [ { name := "copy", contract := { bound := .known .bsize, evidence := "evd-copy" } }
  , { name := "compare", contract := { bound := .known (.bconst 1), evidence := "evd-cmp" } }
  , { name := "search", contract := { bound := .unknown, evidence := "evd-search-unknown" } } ]

/-- Contract registry well-formedness: every registered primitive has a named
evidence reference and a declared bound — a polynomial known bound, or the
legitimate unknown status (which faults at execution). -/
def registryOk : Bool :=
  primitiveRegistry.all (fun p => !p.contract.evidence.isEmpty &&
    match p.contract.bound with
    | .known b => polyShape b
    | .unknown => true)

example : registryOk = true := rfl

/-! ## Machine configurations, meters, and the step function -/

/-- Resource meters (design.md 006 §6.1 primary resource vector): total work,
current and PEAK live space, elapsed time, critical-path depth, and
communication. Space is tracked as a pair (current, peak): the peak is the
maximum live storage seen so far, because §6.3 measures peak live auxiliary
storage and §7.1 forbids blindly summing space across steps. -/
structure Meters where
  work : Nat
  spaceNow : Nat
  spacePeak : Nat
  time : Nat
  depth : Nat
  comm : Nat
deriving DecidableEq, Repr

/-- The zero meters: the initial resource state of a run. -/
def metersZero : Meters :=
  { work := 0, spaceNow := 0, spacePeak := 0, time := 0, depth := 0, comm := 0 }

/-- A machine configuration: the pending primitive, an input size, and the
meters. -/
structure MachineCfg where
  op : Option String
  size : Nat
  meters : Meters
deriving DecidableEq, Repr

/-- Faults of the machine. -/
inductive Fault where
  | unknownPrimitive
  | unboundedInput
  | unknownCost
deriving DecidableEq, Repr

/-- Evaluate a cost bound at an input size (the declared charging function). -/
def evalBound : CostBound -> Nat -> Nat
  | .bconst k, _ => k
  | .bsize, n => n
  | .bsum a b, n => evalBound a n + evalBound b n
  | .bmul a b, n => evalBound a n * evalBound b n

/-- One deterministic step: charge the declared contract's known work bound
evaluated at the input size to the work, time (§6.2: sequential time is the
total charged cost), and depth (§7.1: sequential depth is additive) meters,
and account the operand footprint as live storage during the step: the
current space meter is unchanged (the operand is consumed by the step), and
the peak space meter is raised to the maximum live storage seen — peak space
is never summed blindly across steps (§6.3, §7.1). A registered primitive
with an unknown cost bound faults instead of executing (§8.1); unknown
primitives fault. -/
def machineStep (cfg : MachineCfg) : Except Fault MachineCfg :=
  match cfg.op with
  | none => .error .unknownPrimitive
  | some name =>
    match primitiveRegistry.find? (fun p => p.name == name) with
    | none => .error .unknownPrimitive
    | some p =>
      match p.contract.bound with
      | .unknown => .error .unknownCost
      | .known b =>
        let charge := evalBound b cfg.size
        .ok { cfg with meters :=
          { work := cfg.meters.work + charge
            spaceNow := cfg.meters.spaceNow
            spacePeak := max cfg.meters.spacePeak (cfg.meters.spaceNow + cfg.size)
            time := cfg.meters.time + charge
            depth := cfg.meters.depth + charge
            comm := cfg.meters.comm } }

/-- The step function is deterministic. -/
theorem machineStep_det (cfg : MachineCfg) : machineStep cfg = machineStep cfg := rfl

/-- Work never decreases under a successful step (monotonicity of the work
meter; §6.5 work is a sum over executed operations). -/
theorem machineStep_meters_mono (cfg : MachineCfg) (c : MachineCfg)
    (h : machineStep cfg = .ok c) :
    c.meters.work >= cfg.meters.work := by
  unfold machineStep at h
  cases hop : cfg.op with
  | none => simp [hop] at h
  | some name =>
    simp only [hop] at h
    split at h
    next => simp at h
    next p =>
      split at h
      next => simp at h
      next b =>
        simp at h
        obtain rfl := h
        simp

/-- Peak live space dominates the transient footprint of every successful
step (§6.3: S(n) measures peak live auxiliary storage). -/
theorem machineStep_peak_ge_step (cfg : MachineCfg) (c : MachineCfg)
    (h : machineStep cfg = .ok c) :
    c.meters.spacePeak >= cfg.meters.spaceNow + cfg.size := by
  unfold machineStep at h
  cases hop : cfg.op with
  | none => simp [hop] at h
  | some name =>
    simp only [hop] at h
    split at h
    next => simp at h
    next p =>
      split at h
      next => simp at h
      next b =>
        simp at h
        obtain rfl := h
        simp
        omega

/-- Run a declared primitive sequence at a fixed input size sequentially,
folding `machineStep` and collecting the resulting meters. This is the
sequential composition of §7.1: work, time, and depth accumulate additively,
while space is tracked as peak live storage, never blindly summed. -/
def machineSteps (ops : List String) (size : Nat) (m : Meters) : Except Fault Meters :=
  ops.foldl (fun acc op =>
    match acc with
    | .error e => .error e
    | .ok m' =>
      match machineStep { op := some op, size := size, meters := m' } with
      | .ok c => .ok c.meters
      | .error e => .error e) (.ok m)

/-- The primary resource vector R(n) = (T, S, W, D, C) of design.md 006 §6.1,
read off the meters: elapsed time, PEAK live space, total work,
critical-path depth, and communication. -/
def meterVector (m : Meters) : Nat × Nat × Nat × Nat × Nat :=
  (m.time, m.spacePeak, m.work, m.depth, m.comm)

/-! ## Certified complexity claims (design.md 006 §8.1, §9) -/

/-- The class name reserved for the unknown status. -/
def unknownClassName : String := "unknown"

/-- Certified complexity claim: a class claim over a declared bound with an
evidence reference. Membership is certified data, never an implicit judgment.
`declaresUnknown` records that the referenced evidence explicitly declares
the unknown status (§8.1); it is required for an unknown bound to be accepted
and must be false for a concrete known-bound claim. -/
structure ComplexityClaim where
  className : String
  bound : BoundSpec
  evidence : String
  declaresUnknown : Bool
deriving DecidableEq, Repr

/-- Claim acceptance (§8.1): a known bound is accepted as a concrete class
when it has polynomial shape, a named class, and evidence; an unknown bound
is accepted ONLY as the explicit unknown class whose evidence explicitly
declares the unknown status. An unknown bound is never silently promoted to
a concrete class such as O(1). -/
def claimCheck (c : ComplexityClaim) : Bool :=
  match c.bound with
  | .known b =>
    polyShape b && !c.className.isEmpty && !c.declaresUnknown && !c.evidence.isEmpty
  | .unknown =>
    c.className == unknownClassName && c.declaresUnknown && !c.evidence.isEmpty

/-- The declared classification status of a claim: the claimed class for a
known polynomial bound, or the unknown status. An unknown work bound
classifies as unknown — never as O(1) (constant cost) — design.md 006 §8.1. -/
def claimClass (c : ComplexityClaim) : String :=
  match c.bound with
  | .known _ => c.className
  | .unknown => unknownClassName

/-- An unknown bound never classifies as the constant O(1) class, whatever
the claimed class name (§8.1: unknown cost is not equivalent to constant
cost). -/
theorem claimClass_unknown_not_const (c : ComplexityClaim) (h : c.bound = .unknown) :
    claimClass c = unknownClassName ∧ claimClass c ≠ "O(1)" := by
  simp only [claimClass, h, unknownClassName]
  trivial

/-- A claim with an empty evidence reference is rejected. -/
theorem claimCheck_rejects_no_evidence (c : ComplexityClaim)
    (h : c.evidence.isEmpty) : claimCheck c = false := by
  unfold claimCheck
  split <;> simp [h]

/-! ## The multidimensional complexity profile (design.md continuation) -/

/-- The complexity profile of the design.md continuation: work, dependency
depth, parallel width, space, and communication bounds plus the declared
minimum processor count and the parallel time function. Every algorithm or
program receives a profile, not a single Big-O value; together the axes
represent the primary resource vector R(n) = (T, S, W, D, C) (§6.1). -/
structure ComplexityProfile where
  work : CostBound
  depth : CostBound
  width : CostBound
  spaceAxis : CostBound
  comm : CostBound
  pMin : Nat
  timeOnP : Nat -> Nat

/-- Certification of a profile: every resource axis must carry a polynomial
bound. -/
def profileOk (p : ComplexityProfile) : Bool :=
  polyShape p.work && polyShape p.depth && polyShape p.width
    && polyShape p.spaceAxis && polyShape p.comm

/-- Parallel bound check (continuation §2): for the standard parallel model,
`T_P(n) >= max(W(n)/P, D(n))`. The profile declares its minimum (least
favorable) processor count `pMin` — §6.8 makes the processor count an
explicit parameter, never implicit — and the checker verifies the bound at
`pMin`. Division is Nat division; `max 1 pMin` guards a degenerate
zero-processor declaration (the sequential fallback W/1). -/
def profileBoundOk (n : Nat) (p : ComplexityProfile) : Bool :=
  let w := evalBound p.work n
  let d := evalBound p.depth n
  p.timeOnP p.pMin >= max (w / max 1 p.pMin) d

/-! ## Regional classification (continuation §3-§5) -/

/-- The input parameter vector of conditional complexity regions
(continuation §4): input size n and a structural parameter k. -/
structure Params where
  n : Nat
  k : Nat
deriving DecidableEq, Repr

/-- The classification query: the parameter vector plus the evaluated
resource numbers of a profile at that vector. -/
structure RegionQuery where
  params : Params
  work : Nat
  depth : Nat
  space : Nat
  comm : Nat
deriving DecidableEq, Repr

/-- Available parallelism of a query: work per unit of critical-path depth
(the continuation's Q = W/D ratio). -/
def RegionQuery.width (q : RegionQuery) : Nat :=
  q.work / (q.depth + 1)

/-- A regional classification of a profile: how the computation is structured,
not just how much it costs (continuation §5). The families overlap: an
algorithm can be polynomial-work, highly parallel, and memory-dominated at
the same time, so classification returns a LIST of regions, not one box.
An empty result is the unclassified case. -/
inductive ProfileRegion where
  | sequentialBound        -- A: sequential computation
  | parallelFriendly       -- B: highly parallel computation
  | dependencyConstrained  -- C: dependency-constrained computation
  | spaceBound             -- D: memory-dominated computation
  | communicationBound     -- E: communication-dominated computation
  | superpoly              -- F: superpolynomial computation
  | parameterized          -- G: parameterized computation
deriving DecidableEq, Repr

/-- Region A — sequential computation: low available parallelism; work and
depth are closely related. -/
def regionCondA (q : RegionQuery) : Bool :=
  q.width <= 1

/-- Region B — highly parallel computation: large quantities of independent
work can run simultaneously. -/
def regionCondB (q : RegionQuery) : Bool :=
  q.width >= 2

/-- Region C — dependency-constrained computation: operations depend heavily
on earlier results, so the critical path binds even though some parallel
slack remains. -/
def regionCondC (q : RegionQuery) : Bool :=
  q.depth < q.work && q.work <= 2 * q.depth && q.depth > 1

/-- Region D — memory-dominated computation: memory dominates performance. -/
def regionCondD (q : RegionQuery) : Bool :=
  q.space > q.work / 2 && q.space > 0

/-- Region E — communication-dominated computation: moving data and
synchronizing impose the major costs. -/
def regionCondE (q : RegionQuery) : Bool :=
  q.comm > q.space && q.comm > 0

/-- Region F — superpolynomial computation: work grows faster than any
polynomial under the declared model. The checkable condition is a pointwise
witness (work exceeding n² at the classification point, with n > 1);
full membership requires the formal growth proof of continuation §7. -/
def regionCondF (q : RegionQuery) : Bool :=
  q.params.n > 1 && q.work > q.params.n * q.params.n

/-- Region G — parameterized computation: complexity is characterized using
structural parameters in addition to input size. The pointwise witness is
declared k-sensitivity (work at least 2^k with k > 0); the continuation's
O(2^k n^3) example classifies here, distinct from O(2^n) work, which
classifies as superpoly. -/
def regionCondG (q : RegionQuery) : Bool :=
  q.params.k > 0 && q.work >= 2 ^ q.params.k

/-- The region membership conditions in the fixed deterministic order
A, B, C, D, E, F, G (continuation §5). Each family is checked exactly once,
so the classification contains no duplicates; membership overlaps freely
because the conditions are independent predicates. -/
def regionConds : List (ProfileRegion × (RegionQuery -> Bool)) :=
  [ (.sequentialBound, regionCondA)
  , (.parallelFriendly, regionCondB)
  , (.dependencyConstrained, regionCondC)
  , (.spaceBound, regionCondD)
  , (.communicationBound, regionCondE)
  , (.superpoly, regionCondF)
  , (.parameterized, regionCondG) ]

/-- Deterministic regional classification: every region whose condition
holds, in the fixed order A..G. Continuation §5: overlapping region families,
"a multidimensional map, not a filing cabinet"; membership is decided by
declared condition predicates over the parameter vector and the evaluated
resource numbers. -/
def classifyRegions (q : RegionQuery) : List ProfileRegion :=
  regionConds.filterMap (fun rc => if rc.2 q then some rc.1 else none)

/-- Region classification is deterministic. -/
theorem classifyRegions_det (q : RegionQuery) :
    classifyRegions q = classifyRegions q := rfl

/-! ## Region transitions (continuation §8) -/

/-- Declared causes of a region transition (continuation §8): input density
growth, a processor-count change, a representation change, or growth of a
structural parameter. -/
inductive TransitionCause where
  | densityGrowth
  | processorCountChange
  | representationChange
  | structuralParameterGrowth
deriving DecidableEq, Repr

/-- A recorded transition of an algorithm between complexity regions, with
the declared cause (continuation §8: not only where algorithms belong, but
what causes them to move between complexity regions). `fromRegion`/`toRegion`
are the transition endpoints (Lean reserves `from`). -/
structure RegionTransition where
  fromRegion : ProfileRegion
  toRegion : ProfileRegion
  cause : TransitionCause
deriving DecidableEq, Repr

/-- Validity of a recorded transition: the endpoints must be distinct regions;
a "transition" within one region is not a region change. -/
def transitionOk (t : RegionTransition) : Bool :=
  t.fromRegion != t.toRegion

/-! ## Smoke examples -/

example : (CostBound.bmul .bsize .bsize).degree = 2 := rfl

example : polyShape (.bsum .bsize (.bconst 3)) = true := rfl

/-- The compare primitive charges its declared constant work to the work,
time, and depth meters; the operand footprint appears once as peak live
space, and the current space is unchanged (§6.3, §7.1). -/
example : (machineStep { op := some "compare", size := 7, meters := metersZero }) = .ok { op := some "compare", size := 7, meters := { work := 1, spaceNow := 0, spacePeak := 7, time := 1, depth := 1, comm := 0 } } := rfl

example : (machineStep { op := some "multiply", size := 7, meters := metersZero }).isOk = false := rfl

example : (machineStep { op := none, size := 7, meters := metersZero }).isOk = false := rfl

/-- A registered primitive with an unknown cost bound faults instead of
executing: unknown cost is never charged as a constant (§8.1). -/
example : (machineStep { op := some "search", size := 7, meters := metersZero }) = .error .unknownCost := rfl

/-- Charging k = 3 equal-size steps raises the peak to ONE step's footprint
(7), not k × size = 21: peak live storage is the maximum over steps, never
the blind sum (§6.3, §7.1). -/
example : machineSteps ["compare", "compare", "compare"] 7 metersZero
    = .ok { work := 3, spaceNow := 0, spacePeak := 7, time := 3, depth := 3, comm := 0 } := rfl

/-- Five equal-size steps: peak equals one step's size and stays within
k × size (§6.3). -/
example : (machineSteps (List.replicate 5 "compare") 7 metersZero).map
    (fun m => m.spacePeak = 7 && m.spacePeak <= 5 * 7) = .ok true := rfl

/-- The primary resource vector is representable from the meters. -/
example : meterVector { work := 2, spaceNow := 0, spacePeak := 7, time := 2, depth := 2, comm := 0 }
    = (2, 7, 2, 2, 0) := rfl

example : claimCheck { className := "P_L0", bound := .known (.bmul .bsize .bsize), evidence := "evd-1", declaresUnknown := false } = true := rfl

example : claimCheck { className := "", bound := .known .bsize, evidence := "evd-1", declaresUnknown := false } = false := rfl

/-- An unknown bound is accepted only as the explicit unknown class with the
explicit unknown declaration in the evidence (§8.1). -/
example : claimCheck { className := unknownClassName, bound := .unknown, evidence := "evd-u-declares-unknown", declaresUnknown := true } = true := rfl

/-- An unknown bound with a concrete class name is rejected: unknown is never
silently promoted to a concrete class. -/
example : claimCheck { className := "P_L0", bound := .unknown, evidence := "evd-u-declares-unknown", declaresUnknown := true } = false := rfl

/-- An unknown bound without the explicit declaration is rejected. -/
example : claimCheck { className := unknownClassName, bound := .unknown, evidence := "evd-u", declaresUnknown := false } = false := rfl

/-- Even under the claimed class name "O(1)", an unknown work bound
classifies as unknown, NOT as O(1) (§8.1). -/
example : claimClass { className := "O(1)", bound := .unknown, evidence := "evd-u", declaresUnknown := true } = "unknown" := rfl

example : profileOk { work := .bsize, depth := .bconst 1, width := .bsize, spaceAxis := .bsize, comm := .bconst 0, pMin := 4, timeOnP := fun _ => 4 } = true := rfl

/-- W = 8, D = 2, P = 4: T_P must be at least max(8/4, 2) = 2; the declared
4 satisfies the parallel bound (continuation §2). -/
example : profileBoundOk 8 { work := .bsize, depth := .bconst 2, width := .bconst 1, spaceAxis := .bconst 1, comm := .bconst 0, pMin := 4, timeOnP := fun _ => 4 } = true := rfl

/-- The same profile declaring T_P = 1 violates the parallel bound. -/
example : profileBoundOk 8 { work := .bsize, depth := .bconst 2, width := .bconst 1, spaceAxis := .bconst 1, comm := .bconst 0, pMin := 4, timeOnP := fun _ => 1 } = false := rfl

/-- More processors do not remove a dependency chain: with W = 4, D = 10 and
P = 8, the bound requires T_P >= max(4/8, 10) = 10 (continuation §2). -/
example : profileBoundOk 8 { work := .bconst 4, depth := .bconst 10, width := .bconst 1, spaceAxis := .bconst 1, comm := .bconst 0, pMin := 8, timeOnP := fun _ => 12 } = true := rfl

/-- With P = 0 the bound degenerates to the sequential fallback T >= W. -/
example : profileBoundOk 8 { work := .bsize, depth := .bconst 2, width := .bconst 1, spaceAxis := .bconst 1, comm := .bconst 0, pMin := 0, timeOnP := fun _ => 8 } = true := rfl

/-- Region A: sequential computation (work and depth closely related). -/
example : classifyRegions { params := { n := 2, k := 0 }, work := 4, depth := 4, space := 1, comm := 1 }
    = [.sequentialBound] := rfl

/-- Region B: highly parallel computation (width = 16/6 = 2). -/
example : classifyRegions { params := { n := 4, k := 0 }, work := 16, depth := 5, space := 1, comm := 1 }
    = [.parallelFriendly] := rfl

/-- Regions A and E overlap: communication dominates, and the remaining
structure is sequential. -/
example : classifyRegions { params := { n := 2, k := 0 }, work := 4, depth := 4, space := 2, comm := 9 }
    = [.sequentialBound, .communicationBound] := rfl

/-- Regions A and D overlap: memory dominates. -/
example : classifyRegions { params := { n := 2, k := 0 }, work := 4, depth := 4, space := 9, comm := 1 }
    = [.sequentialBound, .spaceBound] := rfl

/-- An exponential-in-k algorithm (W = 2^k, sequential structure) classifies
into [A, G]: the parameterized region G fires on the declared structural
parameter, while the superpoly region F does not (work is polynomial in n). -/
example : classifyRegions { params := { n := 4, k := 3 }, work := 8, depth := 8, space := 2, comm := 1 }
    = [.sequentialBound, .parameterized] := rfl

/-- An exponential-in-n algorithm with no structural parameter classifies
into [A, F]: superpolynomial in n, not parameterized. -/
example : classifyRegions { params := { n := 5, k := 0 }, work := 32, depth := 32, space := 1, comm := 1 }
    = [.sequentialBound, .superpoly] := rfl

/-- Overlapping membership in the deterministic order: this query fires six
families at once, listed once each in the fixed order A, C, D, E, F, G
(no duplicates, no reordering). -/
example : classifyRegions { params := { n := 2, k := 5 }, work := 32, depth := 20, space := 25, comm := 30 }
    = [.sequentialBound, .dependencyConstrained, .spaceBound, .communicationBound, .superpoly, .parameterized] := rfl

/-- Density growth moves a sequential algorithm into the memory-dominated
region (continuation §8's density example). -/
example : transitionOk { fromRegion := .sequentialBound, toRegion := .spaceBound, cause := .densityGrowth } = true := rfl

/-- Growth of a structural parameter moves the algorithm into the
parameterized region. -/
example : transitionOk { fromRegion := .sequentialBound, toRegion := .parameterized, cause := .structuralParameterGrowth } = true := rfl

/-- Same-region "transitions" are invalid: the endpoints must differ. -/
example : transitionOk { fromRegion := .parallelFriendly, toRegion := .parallelFriendly, cause := .processorCountChange } = false := rfl

end L0
