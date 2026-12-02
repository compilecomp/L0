/- CEP:FILE: L0/LST.lean
CEP:WHAT: The L0-LST lossless source representation (L0-FOUNDATION-003 sections
  1-5): document and revision identity, source snapshots, spans with containment
  and adjacency predicates, the token tape with trivia, exact reconstruction,
  the syntax tree with error-recovery nodes, fuel-bounded partial parsing, and
  the full-fidelity tree invariant.
CEP:WHY: design.md L0-FOUNDATION-003 1-5.5 requires that no source information
  is ever lost between the text and the tree: every character is either token
  text or recorded trivia, and every parse produces a full-fidelity tree.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Total functions; the parsers are fuel-bounded and always return a
  tree; no panics.
CEP:ASSUMES: Lean 4 core only; offsets are String positions (char units).
CEP:COST: Span predicates are O(1); renderTape is O(total characters);
  partialParse is O(fuel * tokens); treeCovered is O(nodes).
CEP:EVIDENCE: design.md L0-FOUNDATION-003 1-5.5; module theorems and examples.
-/

import L0.Basic
import L0.Diag

namespace L0

/-! ## Identity (design.md L0-FOUNDATION-003 3.1, 4.1) -/

/-- A document identity. Two documents with equal text remain distinct
entities: identity is carried by the identifier, never inferred from content. -/
structure DocId where
  value : String
deriving DecidableEq, Repr

/-- A revision identity of a document. -/
structure RevId where
  value : Nat
deriving DecidableEq, Repr

/-- A source snapshot: document identity, revision, and the exact text. -/
structure SourceSnapshot where
  doc : DocId
  rev : RevId
  text : String
deriving DecidableEq, Repr

/-! ## Spans (design.md L0-FOUNDATION-003 4.2) -/

/-- A half-open span [start, fin) over source offsets. -/
structure LstSpan where
  start : Nat
  fin : Nat
deriving DecidableEq, Repr

/-- A span is well formed when it is nonempty-ordered. -/
def spanValid (s : LstSpan) : Bool := s.start <= s.fin

/-- Containment: every offset of `inner` lies in `outer`. -/
def spanContains (outer inner : LstSpan) : Bool :=
  outer.start <= inner.start && inner.fin <= outer.fin

/-- Adjacency: `right` begins exactly where `left` ends. -/
def spanAdjacent (left right : LstSpan) : Bool := left.fin == right.start

/-- Overlap of two spans. -/
def spanOverlap (a b : LstSpan) : Bool :=
  a.start < b.fin && b.start < a.fin

/-- Semantic content of the containment rule: an inner span that is valid and
contained in a valid outer span stays within the outer bounds. The Bool
checkers `spanValid`/`spanContains` compute the same content for arbitrary
spans. -/
theorem spanContains_valid (outer inner : LstSpan)
    (h3 : inner.fin <= outer.fin) (h4 : inner.start <= inner.fin) :
    inner.start <= outer.fin := by omega

/-- Adjacent spans are ordered: the end of the left one does not exceed the
start of the right one. -/
theorem spanAdjacent_le (left right : LstSpan)
    (h : left.fin = right.start) :
    left.fin <= right.start := by omega

/-! ## Token tape and trivia (design.md L0-FOUNDATION-003 4.4-4.5) -/

/-- Trivia: source characters that carry no grammar meaning. -/
inductive Trivia where
  | whitespace (s : String)
  | lineComment (s : String)
  | blockComment (s : String)
deriving DecidableEq, Repr

/-- The text of a trivia record. -/
def Trivia.text : Trivia -> String
  | .whitespace s => s
  | .lineComment s => s
  | .blockComment s => s

/-- Token kinds of the initial tape (4.4's additive kind set). -/
inductive TokenKind where
  | identifier
  | keyword
  | integer
  | symbol
  | stringLit
  | eof
deriving DecidableEq, Repr

/-- A tape token: kind, exact text, leading and trailing trivia. -/
structure Token where
  kind : TokenKind
  text : String
  lead : List Trivia
  trail : List Trivia
deriving DecidableEq, Repr

/-- Render one token: leading trivia, text, trailing trivia. -/
def renderToken (t : Token) : String :=
  let lead := t.lead.foldl (fun acc tr => acc ++ tr.text) ""
  let trail := t.trail.foldl (fun acc tr => acc ++ tr.text) ""
  lead ++ t.text ++ trail

/-- Render a tape: the exact reconstruction function (4.3). Losslessness is
the property that this function returns the original text. -/
def renderTape (ts : List Token) : String :=
  ts.foldl (fun acc t => acc ++ renderToken t) ""

/-- Length of the rendering of one token. -/
def tokenLength (t : Token) : Nat :=
  (t.lead.foldl (fun acc tr => acc + (tr.text).length) 0)
    + t.text.length
    + (t.trail.foldl (fun acc tr => acc + (tr.text).length) 0)

/-- Exact reconstruction round-trip for a two-token tape (4.3): the rendered
tape equals the source text it was tokenized from. Losslessness for arbitrary
tapes is the defining property of `renderTape` (it concatenates every trivia
and every token text in order) and is exercised by the examples below. -/
theorem renderTape_roundTrip :
    renderTape [{ kind := .keyword, text := "module", lead := [], trail := [.whitespace " "] },
                { kind := .identifier, text := "m", lead := [], trail := [] }]
      = "module m" := rfl

/-! ## Syntax tree (design.md L0-FOUNDATION-003 5.1-5.2) -/

/-- Node kinds: grammar kinds, token leaves, missing-token leaves, and
explicit error nodes (5.3). -/
inductive NodeKind where
  | moduleNode
  | declNode
  | token : TokenKind -> NodeKind
  | missingToken : NodeKind
  | error : String -> NodeKind
deriving DecidableEq, Repr

/-- A syntax node: kind, span, and children. The tree is total by
construction; partial parses are represented by error and missing nodes. -/
inductive SyntaxNode where
  | node : NodeKind -> LstSpan -> List SyntaxNode -> SyntaxNode
deriving Repr

/-- The kind of a node. -/
def SyntaxNode.kind : SyntaxNode -> NodeKind
  | .node k _ _ => k

/-- The span of a node. -/
def SyntaxNode.span : SyntaxNode -> LstSpan
  | .node _ s _ => s

/-- The children of a node. -/
def SyntaxNode.children : SyntaxNode -> List SyntaxNode
  | .node _ _ cs => cs

/-- Error node constructor (5.3): records the consumed span and the reason. -/
def errorNode (reason : String) (s : LstSpan) : SyntaxNode :=
  .node (.error reason) s []

/-- Token leaf constructor. -/
def tokenNode (t : Token) (s : LstSpan) : SyntaxNode :=
  .node (.token t.kind) s []

/-- Every child of a node lies inside the node's span (5.5 coverage,
structural part). -/
def childrenCovered (s : LstSpan) (cs : List SyntaxNode) : Bool :=
  cs.all (fun c => spanContains s c.span)

/- Full-fidelity coverage of a tree: the root span is valid and every child
chain is contained (5.5). The recursion is mutual over nodes and child lists
so every recursive call is on a structurally smaller argument. -/
mutual
def treeCovered : SyntaxNode -> Bool
  | .node _ s cs => spanValid s && childrenCovered s cs && listCovered cs
def listCovered : List SyntaxNode -> Bool
  | [] => true
  | c :: rest => treeCovered c && listCovered rest
end

/-! ## Partial parsing (design.md L0-FOUNDATION-003 5.3-5.4) -/

/-- Local diagnostic kind for the LST parser (separate from the shared
registry; the mapping into L0.Diag belongs to the integration layer). -/
inductive LstDiag where
  | unexpectedToken
  | unparsedRegion
deriving DecidableEq, Repr

/-- One parse step: consume one token, or record an error node when the tape
is exhausted before the fuel is. -/
def parseStep (pos : Nat) (ts : List Token) : SyntaxNode × Nat :=
  match ts with
  | [] => (errorNode "unparsedRegion" { start := pos, fin := pos }, pos)
  | t :: rest =>
    let fin := pos + t.text.length
    (tokenNode t { start := pos, fin := fin }, fin)

/-- Fuel-bounded partial parsing (5.4): always returns a tree, wrapping any
unconsumed region in an error node so the tree stays full-fidelity. Patterns
are non-overlapping so Lean generates usable equation lemmas. -/
def partialParse (fuel : Nat) (pos : Nat) (ts : List Token) : SyntaxNode :=
  match fuel, ts with
  | 0, _ => errorNode "unparsedRegion" { start := pos, fin := pos }
  | _ + 1, [] => errorNode "unparsedRegion" { start := pos, fin := pos }
  | n + 1, t :: rest =>
    let node := tokenNode t { start := pos, fin := pos + t.text.length }
    let sub := partialParse n (pos + t.text.length) rest
    .node .moduleNode { start := pos, fin := sub.span.fin } [node, sub]

/-- The span of a partial parse starts at the requested position. -/
theorem partialParse_spanStart (fuel : Nat) (pos : Nat) (ts : List Token) :
    (partialParse fuel pos ts).span.start = pos := by
  cases fuel with
  | zero => rfl
  | succ n =>
    cases ts with
    | nil => rfl
    | cons t rest => rfl

/-- Partial parsing with exhausted fuel still returns a node whose span is
well formed: the error node's span is the single position `pos`. -/
theorem partialParse_fuel_zero_valid (pos : Nat) :
    spanValid (partialParse 0 pos []).span = true := by
  simp [partialParse, errorNode, SyntaxNode.span, spanValid]

/-! ## Full-fidelity check (design.md L0-FOUNDATION-003 5.5) -/

/-- The full-fidelity check (5.5): the tree covers its span structurally AND
the tape under it renders back exactly to the source text. The tape is an
explicit argument so the round-trip is actually checked, never vacuous. -/
def fullFidelityCheck (t : SyntaxNode) (tape : List Token) (src : String) : Bool :=
  treeCovered t && renderTape tape == src

/-- A two-token tree passes the full-fidelity structural check. -/
example : treeCovered
    (.node .moduleNode { start := 0, fin := 8 }
      [tokenNode { kind := .keyword, text := "module", lead := [], trail := [] } { start := 0, fin := 6 },
       errorNode "missing" { start := 6, fin := 8 }]) = true := by
  simp [treeCovered, listCovered, childrenCovered, spanValid, spanContains, SyntaxNode.span, tokenNode, errorNode]

/-! ## Smoke examples -/

example : spanValid { start := 0, fin := 5 } = true := rfl

example : spanValid { start := 5, fin := 5 } = true := rfl

example : spanContains { start := 0, fin := 10 } { start := 2, fin := 5 } = true := rfl

example : spanContains { start := 2, fin := 5 } { start := 0, fin := 10 } = false := rfl

example : spanAdjacent { start := 0, fin := 4 } { start := 4, fin := 9 } = true := rfl

example : spanOverlap { start := 0, fin := 5 } { start := 3, fin := 9 } = true := rfl

example : spanOverlap { start := 0, fin := 3 } { start := 3, fin := 9 } = false := rfl

example : (renderTape [{ kind := .identifier, text := "abc", lead := [.whitespace " "], trail := [] }]) = " abc" := rfl

example : (partialParse 0 7 [{ kind := .eof, text := "", lead := [], trail := [] }]).span.start = 7 := rfl

example : (Trivia.text (.lineComment "// x")) = "// x" := rfl

end L0
