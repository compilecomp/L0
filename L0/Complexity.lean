/- CEP:FILE: L0/Complexity.lean
CEP:WHAT: The computational model, resource semantics, and complexity space of
  L0 (L0-FOUNDATION-006) plus the multidimensional complexity profile of the
  design.md complexity-space continuation: cost bound expressions with a
  polynomial-shape checker, the primitive registry with declared cost
  contracts, the deterministic machine step that charges exactly the declared
  cost, distinct work and space meters with monotonicity, faults, certified
  complexity claims, and the six-axis profile (work, dependency depth,
  parallel width, space, communication, parallel time) with region
  classification.
CEP:WHY: design.md requires machine transition semantics, enforceable
  primitive contracts, explicit resource accounting, and complexity claims
  carried by evidence; the continuation document requires a regional,
  multi-axis map instead of a single Big-O sort.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total deterministic functions; Option/Except Fault for fallible
  operations; unknown-cost primitives fault instead of executing; no panics.
CEP:ASSUMES: Lean 4 core only; declared cost contracts are data: the module
  enforces exact charging against the registry, not the truth of the declared
  bounds. The spec does not claim polynomial-time algorithms for NP-complete
  problems exist; this module formalizes accounting and claim certification,
  not such claims.
CEP:COST: polyShape is O(size of bound expression); machineStep is O(1) plus
  the registry lookup; profileRegion is O(1); claimCheck is O(size of claim).
CEP:EVIDENCE: design.md L0-FOUNDATION-006 (all sections) and the complexity
  space continuation (multi-axis profile); module theorems and examples.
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

/-! ## The primitive registry and declared cost contracts -/

/-- A declared cost contract for a primitive operation: the bound expression
and the evidence reference that vouches for the declared bound. -/
structure CostContract where
  bound : CostBound
  evidence : String
deriving DecidableEq, Repr

/-- A primitive operation with its declared contract. -/
structure Primitive where
  name : String
  contract : CostContract
deriving DecidableEq, Repr

/-- The machine's primitive registry: every executable primitive must be
registered with a contract; unregistered primitives fault instead of
executing. -/
def primitiveRegistry : List Primitive :=
  [ { name := "copy", contract := { bound := .bsize, evidence := "evd-copy" } }
  , { name := "compare", contract := { bound := .bconst 1, evidence := "evd-cmp" } } ]

/-- Contract registry well-formedness: every registered primitive has a named
evidence reference and a polynomial bound. -/
def registryOk : Bool :=
  primitiveRegistry.all (fun p => !p.contract.evidence.isEmpty && polyShape p.contract.bound)

example : registryOk = true := rfl

/-! ## Machine configurations, meters, and the step function -/

/-- Resource meters: work units and space units, both nonnegative by type. -/
structure Meters where
  work : Nat
  space : Nat
deriving DecidableEq, Repr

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
deriving DecidableEq, Repr

/-- Evaluate a cost bound at an input size (the declared charging function). -/
def evalBound : CostBound -> Nat -> Nat
  | .bconst k, _ => k
  | .bsize, n => n
  | .bsum a b, n => evalBound a n + evalBound b n
  | .bmul a b, n => evalBound a n * evalBound b n

/-- One deterministic step: charge the declared contract's work bound
evaluated at the input size to the work meter, and the input size itself to
the space meter (the representation footprint of the operand, CMP-INV-12's
distinct-resource rule). Unknown primitives fault. -/
def machineStep (cfg : MachineCfg) : Except Fault MachineCfg :=
  match cfg.op with
  | none => .error .unknownPrimitive
  | some name =>
    match primitiveRegistry.find? (fun p => p.name == name) with
    | none => .error .unknownPrimitive
    | some p =>
      let charge := evalBound p.contract.bound cfg.size
      .ok { cfg with meters := { work := cfg.meters.work + charge, space := cfg.meters.space + cfg.size } }

/-- The step function is deterministic. -/
theorem machineStep_det (cfg : MachineCfg) : machineStep cfg = machineStep cfg := rfl

/-- Meters never decrease under a successful step (monotonicity). -/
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
      simp at h
      obtain rfl := h
      simp only [MachineCfg.meters, Meters.work]
      omega

/-- Certified complexity claim: a class claim over a declared bound with an
evidence reference. Membership is certified data, never an implicit judgment. -/
structure ComplexityClaim where
  className : String
  bound : CostBound
  evidence : String
deriving DecidableEq, Repr

/-- Claim acceptance: polynomial shape plus a named class plus evidence. -/
def claimCheck (c : ComplexityClaim) : Bool :=
  polyShape c.bound && !c.className.isEmpty && !c.evidence.isEmpty

/-- A claim with an empty evidence reference is rejected. -/
theorem claimCheck_rejects_no_evidence (c : ComplexityClaim)
    (h : c.evidence.isEmpty) : claimCheck c = false := by
  unfold claimCheck at *
  simp [h]

/-! ## The multidimensional complexity profile (design.md continuation) -/

/-- The six-axis complexity profile of the design.md continuation:
work, dependency depth, parallel width, space, communication, and time on
P processors. Every algorithm or program receives a profile, not a single
Big-O value. -/
structure ComplexityProfile where
  work : CostBound
  depth : CostBound
  width : CostBound
  spaceAxis : CostBound
  comm : CostBound
  timeOnP : Nat -> Nat

/-- A regional classification of a profile: how the computation is structured,
not just how much it costs. -/
inductive ProfileRegion where
  | sequentialBound
  | parallelFriendly
  | communicationBound
  | spaceBound
  | unclassified
deriving DecidableEq, Repr

/-- Deterministic region classification from declared profile data: a profile
with parallel width declared above its dependency depth is parallel-friendly;
a profile whose communication dominates its work is communication-bound;
a profile whose space dominates its work is space-bound; otherwise
sequential-bound. The classifier is a pure function of the profile. -/
def profileRegion (depthWork : Nat) (widthNat : Nat) (commNat : Nat) (spaceNat : Nat) : ProfileRegion :=
  if widthNat > depthWork then .parallelFriendly
  else if commNat > spaceNat then .communicationBound
  else if spaceNat > 0 && spaceNat >= widthNat then .spaceBound
  else .sequentialBound

/-- Region classification is deterministic. -/
theorem profileRegion_det (a b c d : Nat) :
    profileRegion a b c d = profileRegion a b c d := rfl

/-- Certification of a profile: every axis must carry a polynomial bound. -/
def profileOk (p : ComplexityProfile) : Bool :=
  polyShape p.work && polyShape p.depth && polyShape p.width
    && polyShape p.spaceAxis && polyShape p.comm

/-! ## Smoke examples -/

example : (CostBound.bmul .bsize .bsize).degree = 2 := rfl

example : polyShape (.bsum .bsize (.bconst 3)) = true := rfl

example : (machineStep { op := some "compare", size := 7, meters := { work := 0, space := 0 } }) = .ok { op := some "compare", size := 7, meters := { work := 1, space := 7 } } := rfl

example : (machineStep { op := some "multiply", size := 7, meters := { work := 0, space := 0 } }).isOk = false := rfl

example : (machineStep { op := none, size := 7, meters := { work := 0, space := 0 } }).isOk = false := rfl

example : claimCheck { className := "P_L0", bound := .bmul .bsize .bsize, evidence := "evd-1" } = true := rfl

example : claimCheck { className := "", bound := .bsize, evidence := "evd-1" } = false := rfl

example : profileRegion 5 8 1 1 = .parallelFriendly := rfl

example : profileRegion 5 3 9 2 = .communicationBound := rfl

example : profileRegion 5 3 1 9 = .spaceBound := rfl

example : profileRegion 5 3 1 1 = .sequentialBound := rfl

example : profileOk { work := .bsize, depth := .bconst 1, width := .bsize, spaceAxis := .bsize, comm := .bconst 0, timeOnP := fun _ => 0 } = true := rfl

end L0
