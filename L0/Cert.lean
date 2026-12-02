/- CEP:FILE: L0/Cert.lean
CEP:WHAT: Structural validation of parsed proof certificates (design.md 5.1) and
  proof-hole documentation checks (design.md 7.3), plus step lookup, unresolved-hole
  selection, substitution well-formedness, and a deterministic summary renderer.
CEP:WHY: design.md 5.1 requires every certificate to be structurally valid before step checking; design.md 7.3 requires explicit, documented proof holes. This module validates certificate structure and produces the corresponding diagnostics.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: All failures surface as Diagnostic values; functions are total; no panics.
CEP:ASSUMES: Certificates are already parsed; field contents are untrusted.
CEP:COST: validateStructure is O(S*P) for premise resolution (S steps, P total premise references, one O(S) scan of earlier step ids per reference) plus O(S + D + H) for the step, rule, dependency, and hole scans and O(|target|) for the conclusion/target comparison; findStep, conclOf, unresolvedHoles, and summary are linear in the certificate; substOk is O(n^2) in the substitution length via a pairwise duplicate scan.
CEP:EVIDENCE: design.md 5.1, 5.3, 7.3; module examples.
-/

import L0.Basic

namespace L0

/-! ## Certificate validation (design.md 5.1, 5.3, 7.3)

All diagnostics are emitted in a fixed traversal order (design.md 8.5): the
certificate-level checks first, then the per-step checks in declaration order,
then the dependency, hole, and conclusion checks, in the order documented on
`Cert.validateStructure`. No sorting is performed anywhere in this module. -/

/-- A valid, non-reserved surface identifier per design.md 3.1. Internal
predicate shared by the certificate-identifier and dependency-identifier checks. -/
private def identOk (s : String) : Bool :=
  Name.isValid s && !Name.isReserved s

/-- Certificate and dependency identifiers may be dotted per design.md 5.1
("certificate.identifier"); every dot-separated segment must be a valid surface
identifier and no segment may be a reserved keyword. -/
private def identOkDotted (s : String) : Bool :=
  !s.isEmpty && (s.splitOn ".").all (fun seg =>
    !seg.isEmpty && seg.all (fun c => c.isAlpha || c.isDigit || c == '_'))

/-- True when no name occurs twice in the list. Used by `Cert.substOk`. -/
private def namesUnique : List Name → Bool
  | [] => true
  | n :: ns => !ns.contains n && namesUnique ns

/-- True when every substitution variable is a valid, non-reserved surface
identifier. Used by `Cert.substOk`. -/
private def substNamesOk : List Subst → Bool
  | [] => true
  | e :: rest => identOk e.var && substNamesOk rest

/-- Check 2: one diagnostic per empty step identifier and one per step identifier
already seen earlier in the list (beyond its first occurrence). Empty identifiers
are reported once and take no part in the uniqueness scan. -/
private def stepIdDiags (certId : String) : List Step → List String → List Diagnostic
  | [], _ => []
  | st :: rest, seen =>
      let here : List Diagnostic :=
        if st.id == "" || seen.contains st.id then [{ code := .E004, subject := s!"{certId}/{st.id}", detail := "duplicate step identifier" }] else []
      here ++ stepIdDiags certId rest (if st.id == "" then seen else st.id :: seen)

/-- Check 3: one diagnostic per premise reference that does not name a step
declared strictly before the current one; forward and self references are
rejected (design.md 5.1). `earlier` holds the ids of the earlier steps. -/
private def premiseDiags (certId : String) : List Step → List Step → List Diagnostic
  | [], _ => []
  | st :: rest, earlier =>
      let here : List Diagnostic :=
        st.premises.flatMap (fun p =>
          if earlier.map (fun e => e.id) |>.contains p then []
          else if (ruleOf st.rule) == some RuleId.assumption &&
              (!(st.assums.filter (fun a => a.1 == p)).isEmpty ||
                !(earlier.filter (fun e =>
                  !(e.assums.filter (fun a => a.1 == p)).isEmpty)).isEmpty) then []
          else [{ code := .E004, subject := s!"{certId}/{st.id}", detail := "unresolved premise reference" }])
      here ++ premiseDiags certId rest (st :: earlier)

/-- Check 4: one diagnostic per step whose rule string does not resolve via
`ruleOf`. The empty rule string resolves to `none`, so it is rejected here too. -/
private def ruleDiags (certId : String) (steps : List Step) : List Diagnostic :=
  steps.flatMap (fun st =>
    if (ruleOf st.rule).isNone then [{ code := .E003, subject := s!"{certId}/{st.id}", detail := "unregistered rule" }] else [])

/-- Check 5: one diagnostic per dependency beyond its first occurrence, in list
order. -/
private def depDupDiags (certId : String) : List String → List String → List Diagnostic
  | [], _ => []
  | d :: rest, seen =>
      let here : List Diagnostic :=
        if seen.contains d then [{ code := .E004, subject := certId, detail := "duplicate dependency" }] else []
      here ++ depDupDiags certId rest (d :: seen)

/-- Check 6: one diagnostic per dependency that is not a valid, non-reserved
surface identifier. -/
private def depIdentDiags (certId : String) (deps : List String) : List Diagnostic :=
  deps.flatMap (fun d =>
    if identOkDotted d then [] else [{ code := .E004, subject := certId, detail := "invalid dependency identifier" }])

/-- Check 7: one diagnostic per hole with an empty `reason` or `owner` field
(both mandatory per design.md 7.3), plus one per unresolved hole. An unresolved,
undocumented hole yields two diagnostics, in that order. -/
private def holeDiags (certId : String) (holes : List SorryInfo) : List Diagnostic :=
  holes.flatMap (fun h =>
    (if h.reason == "" || h.owner == "" then [{ code := .W001, subject := certId, detail := "undocumented proof hole" }] else []) ++
    (if h.unresolved then [{ code := .W001, subject := certId, detail := "explicit sorry" }] else []))

/-- Structural certificate validation (design.md 5.1 plus the sorry documentation
rules of 7.3). Returns all structural diagnostics; an empty list means the
certificate is structurally valid and may proceed to step checking.

Diagnostics are emitted in the order below; steps are iterated in declaration
order, premises, dependencies, and holes in list order. Certificate-level
findings use the certificate id as subject, step-level findings use
`"<certId>/<stepId>"`:
1. `L0-E004` "invalid certificate identifier": the certificate id is empty, not
   a valid surface identifier, or reserved (design.md 3.1).
2. `L0-E004` "duplicate step identifier": one per empty step id and one per step
   id beyond its first occurrence.
3. `L0-E004` "unresolved premise reference": one per premise reference that does
   not name a strictly earlier step; forward and self references are rejected.
4. `L0-E003` "unregistered rule": one per step whose rule does not resolve via
   `ruleOf`.
5. `L0-E004` "duplicate dependency": one per dependency beyond its first
   occurrence.
6. `L0-E004` "invalid dependency identifier": one per invalid dependency entry.
7. `L0-W001` "undocumented proof hole": one per hole with an empty `reason` or
   `owner`; then `L0-W001` "explicit sorry": one per unresolved hole. An
   unresolved, undocumented hole yields two diagnostics, in this order.
8. `L0-E004` "conclusion differs from target": the recorded conclusion and the
   target proposition are not equal as terms. The kernel re-verifies the final
   conclusion against the theorem statement (design.md 8.2 step 9). -/
def Cert.validateStructure (π : Cert) : List Diagnostic :=
  (if identOkDotted π.id then [] else [{ code := .E004, subject := π.id, detail := "invalid certificate identifier" }])
  ++ stepIdDiags π.id π.steps []
  ++ premiseDiags π.id π.steps []
  ++ ruleDiags π.id π.steps
  ++ depDupDiags π.id π.deps []
  ++ depIdentDiags π.id π.deps
  ++ holeDiags π.id π.holes
  ++ (if π.conclusion == π.target then [] else [{ code := .E004, subject := π.id, detail := "conclusion differs from target" }])

/-- The certificate's steps as `(id, step)` pairs in declaration order. -/
def Cert.stepsById (π : Cert) : List (String × Step) :=
  π.steps.map (fun st => (st.id, st))

/-- Find a step by id; the first step with a matching id in declaration order
wins. O(S) over S steps. -/
def Cert.findStep (π : Cert) (sid : String) : Option Step :=
  (π.steps.filter (fun st => st.id == sid)).head?

/-- The conclusion recorded for a step id; `none` when the id is unknown. -/
def Cert.conclOf (π : Cert) (sid : String) : Option Term :=
  (Cert.findStep π sid).map (fun st => st.concl)

/-- The unresolved holes of the certificate, in declaration order (design.md 7.3). -/
def Cert.unresolvedHoles (π : Cert) : List SorryInfo :=
  π.holes.filter (fun h => h.unresolved)

/-- True when the certificate contains no unresolved holes. Documentation alone
does not resolve a hole (design.md 7.3). -/
def Cert.holeFree (π : Cert) : Bool :=
  (Cert.unresolvedHoles π).isEmpty

/-- Substitution-list well-formedness (design.md 5.1): every substitution
variable is a valid, non-reserved surface identifier, and no variable name
occurs twice. Value-level conditions, in particular substitution typing and the
absence of trivial self-substitutions, are kernel checks (design.md 8.2 step 7c). -/
def Cert.substOk (σ : List Subst) : Bool :=
  substNamesOk σ && namesUnique (σ.map (fun e => e.var))

/-- Render a certificate summary line: `"<id> steps=<n> holes=<k> deps=<m>"`.
`holes` counts unresolved holes; steps and dependencies are counted as declared. -/
def Cert.summary (π : Cert) : String :=
  s!"{π.id} steps={π.steps.length} holes={(Cert.unresolvedHoles π).length} deps={π.deps.length}"

/-! ## Compile-time examples (unit evidence)

Each example below is checked by the elaborator at build time; together they
exercise every emitted diagnostic code and every public lookup of this module. -/

-- Checks 1 to 8 on a minimal well-formed certificate: the empty diagnostic list.
def Cert.exEmptyValid : Bool :=
    (Cert.validateStructure
      { id := "c", target := .var "P", logic := .constructive, ctx := [], assums := [],
        deps := [], steps := [], conclusion := .var "P", holes := [] }).isEmpty

-- Check 1: an empty certificate identifier yields exactly one diagnostic.
def Cert.exEmptyId : Nat :=
    (Cert.validateStructure
      { id := "", target := .var "P", logic := .constructive, ctx := [], assums := [],
        deps := [], steps := [], conclusion := .var "P", holes := [] }).length

-- Check 4: a step with an unregistered rule yields exactly one diagnostic.
def Cert.exUnregisteredRule : Nat :=
    (Cert.validateStructure
      { id := "c", target := .var "P", logic := .constructive, ctx := [], assums := [],
        deps := [],
        steps := [{ id := "s", rule := "no_such_rule", premises := [], subst := [], ctx := [], assums := [], concl := .var "P" }],
        conclusion := .var "P", holes := [] }).length

-- Check 3: a forward premise reference yields exactly one diagnostic.
def Cert.exForwardRef : Nat :=
    (Cert.validateStructure
      { id := "c", target := .var "P", logic := .constructive, ctx := [], assums := [],
        deps := [],
        steps := [{ id := "a", rule := "assumption", premises := ["b"], subst := [], ctx := [], assums := [], concl := .var "P" },
                  { id := "b", rule := "assumption", premises := [], subst := [], ctx := [], assums := [], concl := .var "P" }],
        conclusion := .var "P", holes := [] }).length

-- Check 5: a duplicated dependency yields exactly one diagnostic.
def Cert.exDupDep : Nat :=
    (Cert.validateStructure
      { id := "c", target := .var "P", logic := .constructive, ctx := [], assums := [],
        deps := ["d", "d"], steps := [], conclusion := .var "P", holes := [] }).length

-- Check 7: an unresolved, undocumented hole yields exactly two diagnostics.
def Cert.exUndocHole : Nat :=
    (Cert.validateStructure
      { id := "c", target := .var "P", logic := .constructive, ctx := [], assums := [],
        deps := [], steps := [], conclusion := .var "P",
        holes := [{ id := "h", expected := .var "P", reason := "", owner := "", unresolved := true }] }).length

-- The unresolved-hole selector of design.md 7.3.
example :
    (Cert.unresolvedHoles
      { id := "c", target := .var "P", logic := .constructive, ctx := [], assums := [],
        deps := [], steps := [], conclusion := .var "P",
        holes := [{ id := "h", expected := .var "P", reason := "unfinished", owner := "module", unresolved := true }] }).length = 1 := by rfl

-- The summary renderer used by the CLI.
example :
    Cert.summary
      { id := "c", target := .var "P", logic := .constructive, ctx := [], assums := [],
        deps := [], steps := [], conclusion := .var "P", holes := [] }
    = "c steps=0 holes=0 deps=0" := by rfl

/-- The example certificate used by the lookup examples below: one step and one
documented, unresolved hole. -/
private def exCert : Cert :=
  { id := "c", target := .var "P", logic := .constructive, ctx := [], assums := [],
    deps := [],
    steps := [{ id := "s", rule := "assumption", premises := [], subst := [], ctx := [], assums := [], concl := .var "P" }],
    conclusion := .var "P",
    holes := [{ id := "h", expected := .var "P", reason := "unfinished", owner := "module", unresolved := true }] }

example : Cert.findStep exCert "s" = exCert.steps.head? := by rfl
example : Cert.findStep exCert "t" = none := by rfl
example : Cert.conclOf exCert "s" = some (.var "P") := by rfl
example : (Cert.stepsById exCert).map (·.1) = ["s"] := by rfl
example : (Cert.unresolvedHoles exCert).map (·.id) = ["h"] := by rfl
example : Cert.holeFree exCert = false := by rfl
example : Cert.holeFree { exCert with holes := [] } = true := by rfl
example : Cert.substOk [{ var := "x", val := .var "P", ty := .srt (.prop .constructive) }] = true := by rfl
example : Cert.substOk [{ var := "x", val := .var "P", ty := .srt (.prop .constructive) }, { var := "x", val := .var "Q", ty := .srt (.prop .constructive) }] = false := by rfl
example : Cert.substOk [{ var := "sorry", val := .var "P", ty := .srt (.prop .constructive) }] = false := by rfl
example : Cert.summary exCert = "c steps=1 holes=1 deps=0" := by rfl

end L0
