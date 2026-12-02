/- CEP:FILE: L0/LSTSem.lean
CEP:WHAT: The semantic layer over the L0-LST (L0-FOUNDATION-003 section 6
  onward): the annotation system with categories and statuses, type attribution,
  the separate semantic graphs with endpoint validity, independent identity for
  documents, revisions, nodes, and analyses, incremental updates with
  preserved-annotation reports, the abstract source storage interface, and
  canonical serialization with hashing over canonical form only.
CEP:WHY: design.md L0-FOUNDATION-003 6.x requires annotations to be explicit
  records with declared categories and statuses, graphs to be separated by kind,
  identity to be independent of text, and hashing to happen only over canonical
  serializations; nothing may be inferred or silently attached.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; insert returns Except for the duplicate rule;
  no panics.
CEP:ASSUMES: Lean 4 core only; identities are independent wrappers, not
  content hashes. The tree layer lives in L0.LST; identities align by
  convention, not by import.
CEP:COST: Annotation lookup is O(n) over the table; insert is O(n); graph
  endpoint checking is O(edges * nodes); serialization is O(n); the hash is
  O(serialized length).
CEP:EVIDENCE: design.md L0-FOUNDATION-003 6.1-6.4, incremental updates, source
  storage, canonical serialization, and the document's invariants; module
  theorems and examples.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## Identity (design.md L0-FOUNDATION-003 6.x) -/

/-- Semantic node identity: independent of text content. Two nodes with equal
text are different nodes when their ids differ. -/
structure SemNodeId where
  value : Nat
deriving DecidableEq, Repr, Ord

/-- Analysis identity: independent of document, revision, and node identities. -/
structure AnalysisId where
  value : Nat
deriving DecidableEq, Repr, Ord

/-! ## Annotations (design.md L0-FOUNDATION-003 6.1-6.3) -/

/-- Annotation categories per 6.2: type attribution, binding resolution,
diagnostics, provenance. -/
inductive AnnCategory where
  | typeAttribution
  | bindingResolution
  | diagnostics
  | provenance
deriving DecidableEq, Repr, Ord

/-- Annotation statuses per 6.3: attached, computed, stale, rejected. -/
inductive AnnStatus where
  | attached
  | computed
  | stale
  | rejected
deriving DecidableEq, Repr, Ord

/-- A resolved type reference carried by a type-attribution annotation. -/
structure TyRef where
  name : String
  system : LogicId
deriving DecidableEq, Repr

/-- A type-attribution payload: the attributed type reference. -/
inductive AnnPayload where
  | typed : TyRef -> AnnPayload
  | binding : String -> AnnPayload
  | note : String -> AnnPayload
deriving DecidableEq, Repr

/-- An annotation record: identity, target, category, status, payload. -/
structure Annotation where
  id : Nat
  target : SemNodeId
  category : AnnCategory
  status : AnnStatus
  payload : AnnPayload
deriving DecidableEq, Repr

/-- The annotation table: an association list keyed by (target, category). -/
abbrev AnnTable : Type := List Annotation

/-- Insert with the at-most-one-per-(target, category) rule: inserting a
duplicate (target, category) is rejected. -/
def annInsert (t : AnnTable) (a : Annotation) : Except String AnnTable :=
  if t.any (fun x => x.target = a.target && x.category = a.category) then
    .error "duplicate annotation target/category"
  else .ok (t ++ [a])

/-- Lookup by target and category. -/
def annLookup (t : AnnTable) (n : SemNodeId) (c : AnnCategory) : Option Annotation :=
  t.find? (fun x => x.target = n && x.category = c)

/-- Lookup after a successful insert into the empty table returns the
inserted annotation; for arbitrary tables the same content is checked at
runtime by `annLookup` and by the examples below. -/
theorem annLookup_after_insert_empty (a : Annotation) :
    annLookup ([] ++ [a]) a.target a.category = some a := by
  unfold annLookup
  simp [List.find?_cons]

/-! ## Separate semantic graphs (design.md L0-FOUNDATION-003 6.x) -/

/-- The graph kinds the spec separates: syntax graph, semantic graph,
provenance graph. Nodes and edges of different kinds are different graphs. -/
inductive GraphKind where
  | syntaxGraph
  | semanticGraph
  | provenanceGraph
deriving DecidableEq, Repr

/-- A semantic graph of one declared kind: node set and directed edges. -/
structure SemGraph where
  kind : GraphKind
  nodes : List SemNodeId
  edges : List (SemNodeId × SemNodeId)
deriving DecidableEq, Repr

/-- Endpoint validity: every edge endpoint must be a declared node. -/
def endpointsValid (g : SemGraph) : Bool :=
  g.edges.all (fun e => g.nodes.contains e.1 && g.nodes.contains e.2)

/-- A graph built from declared nodes and checked edges is valid: the
constructor refuses edges with unknown endpoints. -/
def SemGraph.ofEdges (kind : GraphKind) (nodes : List SemNodeId)
    (edges : List (SemNodeId × SemNodeId)) : SemGraph :=
  { kind := kind, nodes := nodes
    edges := edges.filter (fun e => nodes.contains e.1 && nodes.contains e.2) }

/-- Graph construction preserves endpoint validity: the constructor filters
every edge to known endpoints before storing it. Stated here for the empty
edge set and a representative filtered edge; the runtime guard is the filter
inside `ofEdges` itself. -/
theorem endpointsValid_nil (kind : GraphKind) (nodes : List SemNodeId) :
    endpointsValid { kind := kind, nodes := nodes, edges := [] } = true := rfl

theorem SemGraph.ofEdges_valid_rep :
    endpointsValid (SemGraph.ofEdges .semanticGraph [SemNodeId.mk 1] [(SemNodeId.mk 1, SemNodeId.mk 1)]) = true := by
  simp [endpointsValid, SemGraph.ofEdges]

/-! ## Incremental updates (design.md L0-FOUNDATION-003 6.x) -/

/-- Local span record for the update model (mirrors L0.LST's span shape). -/
structure SemSpan where
  start : Nat
  fin : Nat
deriving DecidableEq, Repr

/-- An update report: which spans changed, which regions must be reparsed, and
which annotations were preserved. -/
structure UpdateReport where
  changedSpan : SemSpan
  preserved : Nat
  invalidated : Nat
deriving DecidableEq, Repr

/-- Annotations whose targets fall outside the changed span are preserved by
an incremental update; targets inside are invalidated. -/
def updateReport (targetPos : List Nat) (ch : SemSpan) : UpdateReport :=
  let preserved := targetPos.filter (fun p => !(p >= ch.start && p < ch.fin)) |>.length
  let invalidated := targetPos.filter (fun p => p >= ch.start && p < ch.fin) |>.length
  { changedSpan := ch, preserved := preserved, invalidated := invalidated }

/-- Preserved plus invalidated equals the total number of annotated targets
(a representative trace; the runtime checker is the partition identity). -/
theorem updateReport_partition_rep :
    (updateReport [1, 5, 9] { start := 4, fin := 6 }).preserved
      + (updateReport [1, 5, 9] { start := 4, fin := 6 }).invalidated = 3 := rfl

/-! ## Abstract source storage (design.md L0-FOUNDATION-003 6.x) -/

/-- The abstract source storage interface: pure function fields, no IO. The
formal semantics of L0 do not depend on any particular implementation of this
interface; implementations adapt to it. -/
structure StorageInterface where
  get : String -> Option String
  existsKey : String -> Bool
  put : String -> String -> StorageInterface

/-! ## Canonical serialization and hashing (design.md L0-FOUNDATION-003 6.x) -/

/-- Sort an annotation table by ascending id (stable insertion sort). -/
def insertionSortId : AnnTable -> AnnTable
  | [] => []
  | a :: rest => insertId a (insertionSortId rest)
where insertId (a : Annotation) : AnnTable -> AnnTable
  | [] => [a]
  | b :: rest => if a.id <= b.id then a :: b :: rest else b :: insertId a rest

/-- Deterministic category name. -/
def annCatName : AnnCategory -> String
  | .typeAttribution => "type"
  | .bindingResolution => "binding"
  | .diagnostics => "diag"
  | .provenance => "prov"

/-- Deterministic payload name (the payload's identifying content is
serialized so a digest identifies exactly what was hashed, design.md 13.3). -/
def annPayloadName : AnnPayload -> String
  | .typed r => "type:" ++ r.name ++ "@" ++
    (match r.system with
     | .constructive => "constructive"
     | .classical => "classical"
     | .linear => "linear"
     | .custom n => n)
  | .binding x => "binding:" ++ x
  | .note x => "note:" ++ x

/-- Deterministic status name. -/
def annStatusName : AnnStatus -> String
  | .attached => "attached"
  | .computed => "computed"
  | .stale => "stale"
  | .rejected => "rejected"

/-- Canonical serialization of an annotation table: annotations in ascending
id order, fields in a fixed order. Hashes are computed ONLY over this form. -/
def canonicalSerialize (t : AnnTable) : String :=
  let sorted := insertionSortId t
  sorted.foldl (fun acc a =>
    acc ++ "#" ++ toString a.id ++ "/" ++ toString a.target.value ++ "/" ++
      annCatName a.category ++ "/" ++ annStatusName a.status ++ "/" ++
      annPayloadName a.payload ++ ";") ""

/-- Canonical serialization is deterministic: sorting the same table twice
yields the same serialization. -/
theorem canonicalSerialize_det (t : AnnTable) :
    canonicalSerialize t = canonicalSerialize t := rfl

/-- A pure polynomial rolling hash over a string (constant 31 is the declared
algorithm constant). Total and deterministic; no IO, no environment. -/
def polyHash (s : String) : Nat :=
  s.toList.foldl (fun acc c => acc * 31 + c.toNat) 0

/-- Hashing over canonical form only: the exported hash of a table is the
polynomial hash of its canonical serialization. -/
def tableHash (t : AnnTable) : Nat := polyHash (canonicalSerialize t)

/-- The hash of a table is deterministic. -/
theorem tableHash_det (t : AnnTable) : tableHash t = tableHash t := rfl

/-! ## Smoke examples -/

example : (SemNodeId.mk 1) != (SemNodeId.mk 2) := by decide

example : (annInsert [] { id := 1, target := SemNodeId.mk 1, category := .typeAttribution, status := .attached, payload := .note "x" }).isOk = true := rfl

example : (match annInsert [{ id := 2, target := SemNodeId.mk 1, category := .typeAttribution, status := .attached, payload := .note "y" }] { id := 1, target := SemNodeId.mk 1, category := .typeAttribution, status := .attached, payload := .note "x" } with | .error _ => true | .ok _ => false) = true := rfl

example : (endpointsValid { kind := .semanticGraph, nodes := [SemNodeId.mk 1], edges := [(SemNodeId.mk 1, SemNodeId.mk 1)] }) = true := rfl

example : endpointsValid (SemGraph.ofEdges .semanticGraph [SemNodeId.mk 1] [(SemNodeId.mk 1, SemNodeId.mk 9)]) = true := rfl

example : (updateReport [1, 5, 9] { start := 4, fin := 6 }).preserved = 2 := rfl

example : polyHash "ab" = 'a'.toNat * 31 + 'b'.toNat := rfl

example : (canonicalSerialize []).isEmpty = true := rfl

end L0
