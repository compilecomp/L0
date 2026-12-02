/- CEP:FILE: L0/Diag.lean
CEP:WHAT: Diagnostic subsystem of L0: deterministic rendering and canonical ordering of
  diagnostic records, severity aggregation, transitive proof-status propagation,
  build-profile admission, sorry-hole diagnostics, theorem status reports, and a
  minimal display renderer for terms.
CEP:WHY: design.md 7 requires a dedicated diagnostic subsystem that distinguishes established results from results that merely appear complete; this module renders, orders, and applies the acceptance policy of diagnostics, proof statuses, and build profiles.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Functions are total; no panics; rendering is deterministic.
CEP:ASSUMES: Diagnostic details are single-line lowercase phrases supplied by callers.
CEP:COST: sortDiagnostics is O(n log n); propagate is O(|deps|).
CEP:EVIDENCE: design.md 7.1-7.5; module examples.
-/

import L0.Basic

namespace L0

/-- Render a proof status as its design.md 7.4 label. -/
def Diag.statusLabelOf (st : ProofStatus) : String :=
  match st with
  | .certified => "Certified"
  | .incomplete => "Incomplete"
  | .invalid => "Invalid"
  | .blocked => "Blocked"


namespace Diag

/-! ## Rendering (design.md 7.1, 7.2) -/

/-- Render one diagnostic deterministically: `"<code> <subject>: <detail>"` where
code is `DiagCode.code`. -/
def render (d : Diagnostic) : String :=
  d.code.code ++ " " ++ d.subject ++ ": " ++ d.detail

/-! ## Deterministic ordering (design.md 8.5 reproducibility) -/

/-- Lexicographic strict order on character lists by Unicode code point. -/
private def diagLexAux : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
      if x.val.toNat < y.val.toNat then true
      else if y.val.toNat < x.val.toNat then false
      else diagLexAux xs ys

/-- Lexicographic strict order on strings by Unicode code point. -/
private def diagLexLt (a b : String) : Bool :=
  diagLexAux a.toList b.toList

/-- Strict order on diagnostics under the composite key
`(code.code, subject, detail)`. Equal keys compare as `false`, which makes the
merge sort below stable. -/
private def diagLt (a b : Diagnostic) : Bool :=
  if a.code.code != b.code.code then diagLexLt a.code.code b.code.code
  else if a.subject != b.subject then diagLexLt a.subject b.subject
  else diagLexLt a.detail b.detail

/-- Merge step of the stable merge sort. The left element is preferred on equal
keys, so equal-key diagnostics keep their input order. -/
private def diagMergeFuel : Nat → List Diagnostic → List Diagnostic → List Diagnostic
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, _, _ => []  -- fuel exhausted; unreachable through Diag.sortDiagnostics
  | f + 1, x :: xs, y :: ys =>
      if diagLt y x then y :: diagMergeFuel f (x :: xs) ys
      else x :: diagMergeFuel f xs (y :: ys)

/-- Depth-bounded merge sort. The fuel decreases along the recursion and is always
sufficient when supplied by `sortDiagnostics` (`fuel = length`), so the dead fuel
branch never fires for inputs reaching this function through `sortDiagnostics`. -/
private def diagSortFuel : Nat → List Diagnostic → List Diagnostic
  | 0, _ => []
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | f + 1, xs =>
      let n := xs.length / 2
      let l := diagSortFuel f (xs.take n)
      let r := diagSortFuel f (xs.drop n)
      diagMergeFuel (l.length + r.length) l r

/-- Canonical deterministic ordering (design.md 8.5 reproducibility): sort by code
string, then subject, then detail, using String lexicographic order (compared by
Unicode code point); stable with respect to the input order of equal keys. -/
def sortDiagnostics (ds : List Diagnostic) : List Diagnostic :=
  diagSortFuel ds.length ds

/-! ## Severity aggregation (design.md 7.1) -/

/-- Numeric rank for severity comparison (fatal=3, error=2, warning=1, notice=0). -/
def severityRank : Severity → Nat
  | .fatal => 3
  | .error => 2
  | .warning => 1
  | .notice => 0

/-- The highest severity present; none on an empty list.
Order: fatal > error > warning > notice. -/
def maxSeverity (ds : List Diagnostic) : Option Severity :=
  match ds with
  | [] => none
  | d :: rest =>
      match maxSeverity rest with
      | none => some d.code.severity
      | some s =>
          if severityRank d.code.severity > severityRank s then
            some d.code.severity
          else some s

/-! ## Proof-status propagation (design.md 7.4) -/

/-- A dependency with any status other than certified blocks its dependents. -/
private def diagDepBlocks : ProofStatus → Bool
  | .certified => false
  | .incomplete | .invalid | .blocked => true

/-- Whether any status in the list blocks. -/
private def diagAnyBlocks : List ProofStatus → Bool
  | [] => false
  | s :: ss => diagDepBlocks s || diagAnyBlocks ss

/-- Proof-status propagation (design.md 7.4). Given whether this declaration has an
unresolved hole (`ownHole`), whether its own certificate passed kernel verification
(`ownValid`), and the propagated statuses of its dependencies: a dependency that is
incomplete, invalid, or blocked blocks this declaration; an unresolved hole makes it
incomplete; a failed certificate makes it invalid; otherwise certified. The checks
run in that precedence order: blocked first, then invalid, then incomplete; when both
an unresolved hole and a failed certificate are present, the failed certificate wins
(`invalid`), because the certificate verdict is the stronger report. -/
def propagate (ownHole : Bool) (ownValid : Bool) (depStatuses : List ProofStatus) : ProofStatus :=
  if diagAnyBlocks depStatuses then .blocked
  else if !ownValid then .invalid
  else if ownHole then .incomplete
  else .certified

/-! ## Build profiles (design.md 7.5) -/

/-- Profile admission for one declaration status (design.md 7.5): research admits
every status with diagnostics; strict and certified admit only certified. -/
def profileAllows (p : Profile) (st : ProofStatus) : Bool :=
  match p with
  | .research => true
  | .strict | .certified =>
      match st with
      | .certified => true
      | _ => false

/-- Build-level acceptance (design.md 7.5): a build may proceed when every
declaration is admitted. -/
def buildAdmits (p : Profile) (statuses : List ProofStatus) : Bool :=
  match statuses with
  | [] => true
  | st :: sts => profileAllows p st && buildAdmits p sts

/-! ## Sorry mechanism diagnostics (design.md 7.3) -/

/-- Diagnostics for the sorry mechanism (design.md 7.3): for each hole, one
L0-W001 "explicit sorry" when unresolved; one L0-W001 "undocumented proof hole"
when reason or owner is empty. A hole that is both unresolved and undocumented
yields both diagnostics. `subject` is the owner argument (the declaring module or
theorem name). -/
def sorryDiagnostics (subject : String) (holes : List SorryInfo) : List Diagnostic :=
  match holes with
  | [] => []
  | h :: hs =>
      (if h.unresolved then
        [{ code := .W001, subject := subject, detail := "explicit sorry" }]
      else []) ++
      (if h.reason.isEmpty || h.owner.isEmpty then
        [{ code := .W001, subject := subject, detail := "undocumented proof hole" }]
      else []) ++
      sorryDiagnostics subject hs

/-- L0-W005 "Unresolved proof obligation" emission: one diagnostic per unresolved
hole with detail naming the hole id, in hole input order. -/
def obligationDiagnostics (subject : String) (holes : List SorryInfo) : List Diagnostic :=
  match holes with
  | [] => []
  | h :: hs =>
      (if h.unresolved then
        [{ code := .W005, subject := subject,
           detail := "unresolved proof obligation " ++ h.id }]
      else []) ++
      obligationDiagnostics subject hs

/-! ## Minimal term renderer -/

/-- Join a name path with "." separators (design.md 3.2 qualified names). -/
private def diagJoinDot : List String → String
  | [] => ""
  | [n] => n
  | n :: ns => n ++ "." ++ diagJoinDot ns

/-- Render literal values; the `nat` case renders in decimal. -/
private def diagLitRender : Lit → String
  | .nat n => toString n
  | .int z => toString z
  | .rat num den => toString num ++ "/" ++ toString den
  | .bool b => if b then "true" else "false"

mutual
/-- Minimal deterministic term renderer for reports. Specified shapes:
`var x` renders `"x"`; `app f args` renders `"f(a1,a2)"`; `imp P Q` renders
`"(P -> Q)"`; `all x A P` renders `"forall (x : _) . P"` with the binder type
rendered as `"_"`; `lit (nat n)` renders `n` in decimal. Every other constructor
renders with its head shape and filler tokens `"..."` for its subterms:
`qual q` renders the dotted path; `lam x A b` renders `"lambda (x : _) => ..."`;
`ex x A P` renders `"exists (x : _) . ..."`; `eq` renders `"(... = ...)"`;
`and` renders `"(... && ...)"`; `or` renders `"(... || ...)"`; `not` renders
`"(! ...)"`; `lit (int | rat | bool)` renders the literal value. The renderer is
total and deterministic and is display-only: its output is not parsable back to a
`Term` and elides subterms. -/
def termRender : Term → String
  | .var x => x
  | .qual q => diagJoinDot q
  | .app f args => f ++ "(" ++ diagRenderArgs args ++ ")"
  | .lam x _ _ => "lambda (" ++ x ++ " : _) => ..."
  | .all x _ b => "forall (" ++ x ++ " : _) . " ++ termRender b
  | .ex x _ _ => "exists (" ++ x ++ " : _) . ..."
  | .eq _ _ => "(... = ...)"
  | .and _ _ => "(... && ...)"
  | .or _ _ => "(... || ...)"
  | .imp a b => "(" ++ termRender a ++ " -> " ++ termRender b ++ ")"
  | .not _ => "(! ...)"
  | .lit l => diagLitRender l

/-- Render application argument lists as comma-separated renderings
(design.md 3.2 `argument_list`). -/
private def diagRenderArgs : TermList → String
  | .nil => ""
  | .cons t .nil => termRender t
  | .cons t ts => termRender t ++ "," ++ diagRenderArgs ts
end

/-! ## Status reports (design.md 7.3) -/

/-- Display label of a proof status (design.md 7.4):
Certified, Incomplete, Invalid, Blocked. -/
private def diagStatusLabel : ProofStatus → String
  | .certified => "Certified"
  | .incomplete => "Incomplete"
  | .invalid => "Invalid"
  | .blocked => "Blocked"

/-- Whether every hole carries a nonempty reason and owner (design.md 7.3
documentation duty). Vacuously true for an empty hole list. -/
private def diagAllDocumented : List SorryInfo → Bool
  | [] => true
  | h :: hs => (!h.reason.isEmpty && !h.owner.isEmpty) && diagAllDocumented hs

/-- Full diagnostic message block for a theorem with an unresolved hole, mirroring
the design.md 7.3 example output shape, as a list of lines:
line 1: `"<subject>"`;
line 2: `"Proof status: <status>"` (status rendered as Certified/Incomplete/Invalid/Blocked);
line 3: `"Expected proposition: <rendered term>"` (see `termRender`);
line 4: `"Documentation: <Missing|Present>"` (present when every hole has nonempty
reason and owner);
line 5: `"Certificate: <Invalid for certification|Valid>"`;
line 6: `"Action: Supply a valid proof certificate or document the unresolved
obligation."` (only when status is not certified). -/
def statusReport (subject : String) (expected : Term) (st : ProofStatus)
    (holes : List SorryInfo) (valid : Bool) : List String :=
  let base : List String :=
    [subject,
      "Proof status: " ++ diagStatusLabel st,
      "Expected proposition: " ++ termRender expected,
      "Documentation: " ++ (if diagAllDocumented holes then "Present" else "Missing"),
      "Certificate: " ++ (if valid then "Valid" else "Invalid for certification")]
  match st with
  | .certified => base
  | _ =>
      base ++
        ["Action: Supply a valid proof certificate or document the unresolved obligation."]

end Diag

/-! ## Compile-time checks -/

-- Propagation (design.md 7.4).

example : Diag.propagate false true [.certified, .certified] = .certified := by rfl
example : Diag.propagate false true [.certified, .incomplete] = .blocked := by rfl
example : Diag.propagate true true [] = .incomplete := by rfl
example : Diag.propagate false false [] = .invalid := by rfl
example : Diag.propagate false true [.blocked] = .blocked := by rfl
example : Diag.propagate true false [] = .invalid := by rfl

-- Profile admission and build acceptance (design.md 7.5).

example : Diag.profileAllows .research .incomplete = true := by rfl
example : Diag.profileAllows .strict .incomplete = false := by rfl
example : Diag.profileAllows .certified .incomplete = false := by rfl
example : Diag.buildAdmits .research [.certified, .incomplete] = true := by rfl
example : Diag.buildAdmits .strict [.certified, .incomplete] = false := by rfl

-- Rendering and severity aggregation (design.md 7.1, 7.2).

example : Diag.render { code := .E001, subject := "Logic.Foundation.Identity", detail := "undeclared identifier h1" } =
    "L0-E001 Logic.Foundation.Identity: undeclared identifier h1" := by rfl

example : (Diag.maxSeverity [{ code := .W008, subject := "a", detail := "d" }, { code := .E001, subject := "b", detail := "d" }]) = some .error := by decide

example : Diag.maxSeverity ([] : List Diagnostic) = none := by rfl

-- Ordering (design.md 8.5 reproducibility).

example : (Diag.sortDiagnostics [{ code := .E002, subject := "b", detail := "x" }, { code := .E001, subject := "a", detail := "y" }]).map (fun d => d.code) = [.E001, .E002] := by decide

example : Diag.sortDiagnostics ([] : List Diagnostic) = [] := by rfl

-- Sorry mechanism (design.md 7.3).

example : (Diag.sorryDiagnostics "T" [{ id := "h", expected := .var "P", reason := "", owner := "", unresolved := true }]).map (fun d => d.detail) =
    ["explicit sorry", "undocumented proof hole"] := by decide

example : Diag.sorryDiagnostics "T" [{ id := "h", expected := .var "P", reason := "r", owner := "o", unresolved := false }] = [] := by decide

example : Diag.obligationDiagnostics "T" [{ id := "hole.A", expected := .var "Q", reason := "r", owner := "o", unresolved := false }] = [] := by decide

example : (Diag.obligationDiagnostics "T" [{ id := "hole.A", expected := .var "Q", reason := "", owner := "", unresolved := true }]).map (fun d => d.detail) =
    ["unresolved proof obligation hole.A"] := by decide

-- Status report (design.md 7.3 example output shape).

example : Diag.statusReport "Logic.Foundation.Identity" (.imp (.var "P") (.var "P")) .incomplete
    [{ id := "hole.identity.proof", expected := .imp (.var "P") (.var "P"),
       reason := "", owner := "", unresolved := true }] false =
    ["Logic.Foundation.Identity",
     "Proof status: Incomplete",
     "Expected proposition: (P -> P)",
     "Documentation: Missing",
     "Certificate: Invalid for certification",
     "Action: Supply a valid proof certificate or document the unresolved obligation."] := by rfl

example : (Diag.statusReport "T" (.var "P") .certified [] true).length = 5 := by decide

end L0
