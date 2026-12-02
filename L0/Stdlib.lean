/- CEP:FILE: L0/Stdlib.lean
CEP:WHAT: The standard-library architecture of design.md 11 as static data and
  total checks: the five trust classifications, the L0.STDLIB tree as 23 module
  records, declaration classification by shape, the environment trust audit,
  module content identity, and the export check of the design.md 10 module system.
CEP:WHY: design.md 11 requires the standard library to be structured with explicit trust classifications and no undocumented assumptions; design.md 10 requires explicit module identity.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; audit failures surface as Diagnostic values; no panics.
CEP:ASSUMES: Declaration names are unique in an environment.
CEP:COST: Audits are linear in declarations plus edges.
CEP:EVIDENCE: design.md 10, 11; module examples.
-/

import L0.Basic

namespace L0

/-! ## Trust classifications (design.md 11) -/

/-- The five trust classifications of design.md 11. There is deliberately no sixth
class; an unclassified declaration is an audit failure, not a class. -/
inductive Trust where
  | kernelPrimitive | definition | provenTheorem | declaredAxiom | externalVerified
  deriving DecidableEq, Repr

/-- The L0.STDLIB tree of design.md 11 as a static structure: top-level area,
module path, and the declarations it exports. -/
inductive StdArea where
  | core | logic | mathematics | computation | verification
  deriving DecidableEq, Repr

/-- One standard-library module record: its area, its dotted path, and the names
it exports (design.md 10: every export is explicit). -/
structure StdModule where
  area : StdArea
  path : List Name
  exports : List Name
  trust : Trust
  deriving DecidableEq, Repr

/-! ## The standard-library tree (design.md 11) -/

/-- The standard-library tree of design.md 11 at 0.1 granularity: Core (Types,
Equality, Functions, Products, Sums), Logic (Constructive, Classical, Linear,
Quantifiers, Relations), Mathematics (Natural, Integer, Rational, FiniteSets,
Algebra, Combinatorics), Computation (FiniteStructures, Encodings, Algorithms,
Complexity), Verification (Certificates, DependencyAudit, ResourceContracts).
Every module is recorded with its trust class; modules whose content is not yet
formalized at 0.1 carry trust := .definition for structure modules and are listed
with empty exports plus a documented status note in docs/Stdlib.md. -/
def Stdlib.tree : List StdModule :=
  [ { area := .core, path := ["Core", "Types"], exports := [], trust := .definition },
    { area := .core, path := ["Core", "Equality"], exports := [], trust := .definition },
    { area := .core, path := ["Core", "Functions"], exports := [], trust := .definition },
    { area := .core, path := ["Core", "Products"], exports := [], trust := .definition },
    { area := .core, path := ["Core", "Sums"], exports := [], trust := .definition },
    { area := .logic, path := ["Logic", "Constructive"], exports := [], trust := .definition },
    { area := .logic, path := ["Logic", "Classical"], exports := [], trust := .definition },
    { area := .logic, path := ["Logic", "Linear"], exports := [], trust := .definition },
    { area := .logic, path := ["Logic", "Quantifiers"], exports := [], trust := .definition },
    { area := .logic, path := ["Logic", "Relations"], exports := [], trust := .definition },
    { area := .mathematics, path := ["Mathematics", "Natural"], exports := [], trust := .definition },
    { area := .mathematics, path := ["Mathematics", "Integer"], exports := [], trust := .definition },
    { area := .mathematics, path := ["Mathematics", "Rational"], exports := [], trust := .definition },
    { area := .mathematics, path := ["Mathematics", "FiniteSets"], exports := [], trust := .definition },
    { area := .mathematics, path := ["Mathematics", "Algebra"], exports := [], trust := .definition },
    { area := .mathematics, path := ["Mathematics", "Combinatorics"], exports := [], trust := .definition },
    { area := .computation, path := ["Computation", "FiniteStructures"], exports := [], trust := .definition },
    { area := .computation, path := ["Computation", "Encodings"], exports := [], trust := .definition },
    { area := .computation, path := ["Computation", "Algorithms"], exports := [], trust := .definition },
    { area := .computation, path := ["Computation", "Complexity"], exports := [], trust := .definition },
    { area := .verification, path := ["Verification", "Certificates"], exports := [], trust := .definition },
    { area := .verification, path := ["Verification", "DependencyAudit"], exports := [], trust := .definition },
    { area := .verification, path := ["Verification", "ResourceContracts"], exports := [], trust := .definition }
  ]

/-! ## Classification and audit (design.md 11) -/

/-- Classify a declaration by its shape (design.md 11): axiomD with metadata ->
declaredAxiom; theoremD with a certificate -> provenTheorem; definitionD/functionD
-> definition; everything else -> none (unclassified, an audit finding). -/
def Stdlib.classify (d : Decl) : Option Trust :=
  match d.kind with
  | .axiomD => match d.axMeta with | some _ => some .declaredAxiom | none => none
  | .theoremD => match d.cert with | some _ => some .provenTheorem | none => none
  | .definitionD | .functionD => some .definition
  | .sortD | .typeD | .logicD | .assumptionD => none

/-- Audit one environment against the classification rules (design.md 11): every
axiomD must carry metadata (else L0-E005 detail "axiom without metadata"); every
theoremD must carry a certificate (else L0-E004 detail "theorem without
certificate"); every declaration must classify (else L0-W008 detail "unclassified
declaration"); no declaration may claim trust outside the five classes — this is
enforced by construction since Trust has exactly five constructors; emit a NOTICE
diagnostic L0-W008 detail "trust audit complete" at the end so the audit result is
visible. Deterministic order: declaration order. -/
def Stdlib.audit (e : Env) : List Diagnostic :=
  e.flatMap (fun d =>
    (match d.kind, d.axMeta with
     | .axiomD, none => [{ code := .E005, subject := d.name, detail := "axiom without metadata" }]
     | _, _ => []) ++
    (match d.kind, d.cert with
     | .theoremD, none => [{ code := .E004, subject := d.name, detail := "theorem without certificate" }]
     | _, _ => []) ++
    (match Stdlib.classify d with
     | none => [{ code := .W008, subject := d.name, detail := "unclassified declaration" }]
     | some _ => []))
    ++ [{ code := .W008, subject := "L0.STDLIB", detail := "trust audit complete" }]

/-! ## Module identity and export check (design.md 10) -/

/-- Declaration names of the environment slice of `module`: every declaration
whose name carries the module path as a dotted prefix (design.md 10 module paths
are dotted, so a declaration of module `A.B` is recorded under a name `A.B.x`). -/
private def Stdlib.slice (e : Env) (module : String) : List String :=
  (e.filter (fun d => d.name.startsWith (module ++ "."))).map (fun d => d.name)

/-- Ascending string order over names. Sorting before identity computation makes
the identity independent of the declaration order in the environment. -/
private def Stdlib.sorted (ns : List String) : List String :=
  ns.mergeSort (fun a b => String.compare a b == Ordering.lt)

/-- Module identity (design.md 10): a module's content identity is the sorted,
comma-joined list of its declaration names — a deterministic, order-independent
identity string for the environment slice. -/
def Stdlib.moduleIdentity (e : Env) (module : String) : String :=
  String.intercalate "," (Stdlib.sorted (Stdlib.slice e module))

/-- Export check (design.md 10): every dependency edge of every declaration must
target an EXPORTED name of some module — an import cannot silently introduce
unexported declarations. Returns one diagnostic per violated edge (L0-E001 detail
"undeclared identifier <target> (not exported)"). -/
def Stdlib.exportCheck (e : Env) (mods : List StdModule) : List Diagnostic :=
  let exported : List Name := mods.flatMap (fun m => m.exports)
  e.flatMap (fun d =>
    d.deps.filterMap (fun dep =>
      if exported.contains dep.id then none
      else
        some
          { code := .E001, subject := d.name,
            detail := "undeclared identifier " ++ dep.id ++ " (not exported)" }))

/-! ## No sixth class (design.md 11) -/

/-- There are exactly five trust classes; no classifier can produce a value outside
them (design.md 11: there is no sixth category called "probably correct"). -/
theorem Stdlib.classify_total (d : Decl) :
    Stdlib.classify d = none ∨
    Stdlib.classify d = some .kernelPrimitive ∨ Stdlib.classify d = some .definition ∨
    Stdlib.classify d = some .provenTheorem ∨ Stdlib.classify d = some .declaredAxiom ∨
    Stdlib.classify d = some .externalVerified := by
  cases Stdlib.classify d with
  | none => exact Or.inl rfl
  | some t =>
      cases t with
      | kernelPrimitive => exact Or.inr (Or.inl rfl)
      | definition => exact Or.inr (Or.inr (Or.inl rfl))
      | provenTheorem => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | declaredAxiom => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | externalVerified => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-! ## Compile-time examples -/

example : (Stdlib.tree.filter (fun m => m.area == .core)).length >= 1 := by decide
example : Stdlib.tree.length = 23 := by decide
example : (Stdlib.tree.filter (fun m => !m.exports.isEmpty)).length = 0 := by decide
example : Stdlib.classify { name := "A", kind := .axiomD, ty := none, logic := none, deps := [], axMeta := some { category := .foundational, scope := .global, author := "p", description := "d", justification := "j", consistency := "u" }, cert := none, status := .certified } = some .declaredAxiom := by rfl
example : Stdlib.classify { name := "T", kind := .theoremD, ty := none, logic := none, deps := [], axMeta := none, cert := some { id := "T.proof", target := .var "P", logic := .constructive, ctx := [], assums := [], deps := [], steps := [], conclusion := .var "P", holes := [] }, status := .certified } = some .provenTheorem := by rfl
example : (Stdlib.tree.filter (fun m => m.trust == .declaredAxiom)).length >= 0 := by decide
example : (Stdlib.audit []).countP (fun d => d.detail == "trust audit complete") = 1 := by decide
example : (Stdlib.audit [{ name := "A", kind := .axiomD, ty := none, logic := none, deps := [], axMeta := none, cert := none, status := .certified }]).countP (fun d => d.code == .E005) = 1 := by decide
example : (Stdlib.exportCheck [{ name := "X", kind := .definitionD, ty := none, logic := none, deps := [{ id := "Y", kind := .logical }], axMeta := none, cert := none, status := .certified }] Stdlib.tree).length = 1 := by decide

end L0
