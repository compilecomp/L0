/- CEP:FILE: L0/Parser.lean
CEP:WHAT: Surface-syntax tokenizer and recursive-descent parser producing the explicit core representation of L0 programs.
CEP:WHY: design.md 3 fixes the surface grammar; every downstream component consumes the explicit core types, never surface text.
CEP:CLASS: CEP-2
CEP:STATUS: complete
CEP:FAILURE: parse returns a Diagnostic on the first lexical or syntactic error; no panics.
CEP:ASSUMES: Input is UTF-8 text; strings contain no escapes.
CEP:COST: Single-pass tokenizer O(n); recursive descent O(tokens).
CEP:EVIDENCE: design.md 3.1-3.2, 5.2, 6.1, 7.3; module examples.
-/

import L0.Basic

namespace L0

/-! ## Tokens (design.md 3.1) -/

/-- A lexical token (design.md 3.1). `kw` carries a reserved keyword from
`reservedKeywords`; `id` carries an identifier or a qualified name with its dots
(e.g. "Logic.Foundation"); `punct` carries one of the fixed punctuation marks
`( ) : := , . -> => /\ \/ ~ = [ ] { }`. The mark `=>` is not spelled out in
design.md 3.2 but is required by the lambda binder syntax of this grammar. -/
inductive Tok where
  | kw : String → Tok
  | id : String → Tok
  | int : Nat → Tok
  | str : String → Tok
  | punct : String → Tok
deriving DecidableEq, Repr

/-! ## Token and result helpers -/

/-- Surface text of a token. -/
private def tokText : Tok → String
  | .kw s => s
  | .id s => s
  | .int n => toString n
  | .str s => s
  | .punct s => s

/-- Human-readable description of a token for diagnostic details. -/
private def tokDesc : Tok → String
  | .kw s => "keyword '" ++ s ++ "'"
  | .id s => "identifier '" ++ s ++ "'"
  | .int n => "integer '" ++ toString n ++ "'"
  | .str _ => "string literal"
  | .punct s => "'" ++ s ++ "'"

/-- Peek at the next token without consuming it. -/
private def tokPeek : List Tok → Option Tok
  | [] => none
  | t :: _ => some t

/-- Produce a parsed value together with the remaining tokens. -/
private def pureTok {α : Type} (a : α) (ts : List Tok) : Except Diagnostic (α × List Tok) :=
  .ok (a, ts)

/-- Sequence a parse result with a continuation; the first `.error` propagates
unchanged (first-error abort). -/
private def andThen {α β : Type}
    (x : Except Diagnostic (α × List Tok))
    (k : α → List Tok → Except Diagnostic (β × List Tok)) :
    Except Diagnostic (β × List Tok) :=
  match x with
  | .error e => .error e
  | .ok (a, ts) => k a ts

/-- Syntax diagnostic. Code `.E004` is the designated parse-failure code: the 0.1
diagnostic registry of design.md 7.2 has no dedicated syntax code, and E004
"Invalid certificate" is the registry entry under which parse failures are
reported. -/
private def synError {α : Type} (subj detail : String) : Except Diagnostic α :=
  .error { code := .E004, subject := subj, detail := detail }

/-- Lexical diagnostic with the standing subject `"anon"` (the module name is
not yet known at tokenize time). -/
private def lexError {a : Type} (detail : String) : Except Diagnostic a :=
  .error { code := .E004, subject := "anon", detail := detail }

/-- Consume the punctuation `p`. -/
private def expectPunct (subj p : String) (ts : List Tok) : Except Diagnostic (Unit × List Tok) :=
  match ts with
  | Tok.punct q :: ts1 => if p == q then .ok ((), ts1)
      else synError subj ("expected '" ++ p ++ "', found " ++ tokDesc (Tok.punct q))
  | t :: _ => synError subj ("expected '" ++ p ++ "', found " ++ tokDesc t)
  | [] => synError subj ("expected '" ++ p ++ "', found end of input")

/-- Consume the reserved keyword `k`. -/
private def expectKw (subj k : String) (ts : List Tok) : Except Diagnostic (Unit × List Tok) :=
  match ts with
  | Tok.kw q :: ts1 => if k == q then .ok ((), ts1)
      else synError subj ("expected '" ++ k ++ "', found " ++ tokDesc (Tok.kw q))
  | t :: _ => synError subj ("expected '" ++ k ++ "', found " ++ tokDesc t)
  | [] => synError subj ("expected '" ++ k ++ "', found end of input")

/-- Consume any token (identifier or keyword) with text `w`. Used for
context-sensitive structural words that are not reserved keywords (`step`,
`conclude`, `metadata`). -/
private def expectWord (subj w : String) (ts : List Tok) : Except Diagnostic (Unit × List Tok) :=
  match ts with
  | t :: ts1 => if tokText t == w then .ok ((), ts1)
      else synError subj ("expected '" ++ w ++ "', found " ++ tokDesc t)
  | [] => synError subj ("expected '" ++ w ++ "', found end of input")

/-- Consume an identifier token and return its text, dots included. Keyword
tokens are rejected: reserved keywords cannot serve as identifiers (design.md 3.1). -/
private def expectIdent (subj : String) (ts : List Tok) : Except Diagnostic (String × List Tok) :=
  match ts with
  | Tok.id s :: ts1 => .ok (s, ts1)
  | t :: _ => synError subj ("expected identifier, found " ++ tokDesc t)
  | [] => synError subj "expected identifier, found end of input"

/-- Consume an identifier or keyword token and return its text. Used where a bare
word is accepted (metadata and sorry values, the `metadata` and `Type` heads). -/
private def expectWordTok (subj : String) (ts : List Tok) : Except Diagnostic (String × List Tok) :=
  match ts with
  | Tok.id s :: ts1 => .ok (s, ts1)
  | Tok.kw s :: ts1 => .ok (s, ts1)
  | t :: _ => synError subj ("expected identifier, found " ++ tokDesc t)
  | [] => synError subj "expected identifier, found end of input"

/-- Consume a string-literal token. -/
private def expectStr (subj : String) (ts : List Tok) : Except Diagnostic (String × List Tok) :=
  match ts with
  | Tok.str s :: ts1 => .ok (s, ts1)
  | t :: _ => synError subj ("expected string literal, found " ++ tokDesc t)
  | [] => synError subj "expected string literal, found end of input"

/-- Consume a string literal or a bare word and return its text. Used where the
registry accepts either form (`consistency` metadata; design.md 6.1 writes the
bare word `unverified`). -/
private def expectText (subj : String) (ts : List Tok) : Except Diagnostic (String × List Tok) :=
  match ts with
  | Tok.str s :: ts1 => .ok (s, ts1)
  | Tok.id s :: ts1 => .ok (s, ts1)
  | Tok.kw s :: ts1 => .ok (s, ts1)
  | t :: _ => synError subj ("expected string or word, found " ++ tokDesc t)
  | [] => synError subj "expected string or word, found end of input"

/-! ## Tokenizer (design.md 3.1) -/

/-- Whitespace characters skipped by the tokenizer. -/
private def isSpaceChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Identifier continuation characters: letters, digits, underscore. -/
private def isIdentChar (c : Char) : Bool :=
  c.isAlpha || c.isDigit || c == '_'

/-- True when `c` begins the line-comment marker `--`. -/
private def isCommentStart (c : Char) (cs : List Char) : Bool :=
  match c, cs with
  | '-', '-' :: _ => true
  | _, _ => false

/-- Single-character punctuation. A bare `-` is not punctuation: it is either a
comment marker or a stray character. -/
private def oneCharPunct (c : Char) : Option String :=
  match c with
  | '(' | ')' | ':' | ',' | '.' | '~' | '=' | '[' | ']' | '{' | '}' => some (String.singleton c)
  | _ => none

/-- Classify a scanned word: reserved keywords become keyword tokens, everything
else an identifier token. -/
private def tokenizeWord (s : String) : Tok :=
  if Name.isReserved s then Tok.kw s else Tok.id s

mutual
private def tokenizeGo : Nat → Nat → List Char → List Tok → Except Diagnostic (List Tok)
  | 0, _, _, _ => lexError "lexer fuel exceeded"
  | _ + 1, _, [], ts => .ok ts.reverse
  | fuel + 1, i, c :: cs, ts =>
      if isSpaceChar c then tokenizeGo fuel (i + 1) cs ts
      else if isCommentStart c cs then tokenizeGo fuel (i + 2) (skipCommentPure cs) ts
      else if c.isAlpha then
        let p := scanIdentPure cs (String.singleton c)
        tokenizeGo fuel (i + 1) p.2 (tokenizeWord p.1 :: ts)
      else if c.isDigit then
        let p := scanIntPure cs (c.toNat - 48)
        tokenizeGo fuel (i + 1) p.2 (Tok.int p.1 :: ts)
      else if c == '"' then
        match scanStrPure (i + 1) cs "" with
        | .error e => .error e
        | .ok (sv, cs2) => tokenizeGo fuel (i + 1) cs2 (Tok.str sv :: ts)
      else
        match c, cs with
        | ':', '=' :: cs2 => tokenizeGo fuel (i + 2) cs2 (Tok.punct ":=" :: ts)
        | '-', '>' :: cs2 => tokenizeGo fuel (i + 2) cs2 (Tok.punct "->" :: ts)
        | '/', '\\' :: cs2 => tokenizeGo fuel (i + 2) cs2 (Tok.punct "/\\" :: ts)
        | '\\', '/' :: cs2 => tokenizeGo fuel (i + 2) cs2 (Tok.punct "\\/" :: ts)
        | '=', '>' :: cs2 => tokenizeGo fuel (i + 2) cs2 (Tok.punct "=>" :: ts)
        | '<', '-' :: cs2 => tokenizeGo fuel (i + 2) cs2 (Tok.punct "<-" :: ts)
        | _, _ =>
          match oneCharPunct c with
          | some p => tokenizeGo fuel (i + 1) cs (Tok.punct p :: ts)
          | none =>
            lexError ("stray character '" ++ String.singleton c ++ "' at offset " ++ toString i)

private def skipCommentPure : List Char → List Char
  | [] => []
  | '\n' :: cs => cs
  | _ :: cs => skipCommentPure cs

private def scanIdentPure : List Char → String → String × List Char
  | [], s => (s, [])
  | c :: cs, s =>
      if isIdentChar c then scanIdentPure cs (s ++ String.singleton c)
      else if c == '.' &&
          (match cs with
           | d :: _ => d.isAlpha
           | [] => false) then
        scanIdentPure cs (s ++ ".")
      else (s, c :: cs)

private def scanIntPure : List Char → Nat → Nat × List Char
  | [], n => (n, [])
  | c :: cs, n =>
      if c.isDigit then scanIntPure cs (n * 10 + (c.toNat - 48))
      else (n, c :: cs)

private def scanStrPure : Nat → List Char → String → Except Diagnostic (String × List Char)
  | start, [], _ => lexError ("unterminated string starting at offset " ++ toString (start - 1))
  | _, '"' :: cs, s => .ok (s, cs)
  | start, c :: cs, s => scanStrPure (start + 1) cs (s ++ String.singleton c)
end

/-- Tokenize surface text into a token list (design.md 3.1).

Line comments start with `--` and run to the end of the line. Qualified names
tokenize as single identifier tokens containing dots (e.g. "Logic.Foundation");
identifiers are `letter { letter | digit | "_" }` over ASCII letters. Strings are
double-quoted with no escape sequences. Integers are digit sequences.

Lexical errors (unterminated string, stray character) return `Except.error` with
`DiagCode.E004`: the 0.1 diagnostic registry has no dedicated syntax code, and
E004 "Invalid certificate" is the designated parse-failure code. At tokenize time
the module name is not yet known, so the subject is `"anon"`; details carry
0-based offsets, e.g. `stray character '$' at offset 12`. -/
def Parser.tokenize (src : String) : Except Diagnostic (List Tok) :=
  tokenizeGo (4 * src.length + 8) 0 src.toList []

/-! ## Sort table and identifier mapping -/

/-- Sort table for type positions (design.md 3.3, 0.1 subset). `Set(A)` and
`Fin(n)` are not supported in 0.1; `Prop` requires an explicit system suffix. -/
private def sortOf (s : String) : Option Srt :=
  match s with
  | "Bool" => some .bool
  | "Nat" => some .nat
  | "Int" => some .int
  | "Rat" => some .rat
  | "Prop.classical" => some (.prop .classical)
  | "Prop.constructive" => some (.prop .constructive)
  | "Prop.linear" => some (.prop .linear)
  | _ => none

/-- Logical-system table for `logic` declarations; unknown systems become
`LogicId.custom`. -/
private def logicOf (s : String) : LogicId :=
  match s with
  | "constructive" => .constructive
  | "classical" => .classical
  | "linear" => .linear
  | _ => .custom s

private def splitDotsGo (seg : List Char) (segs : List String) : List Char → List String
  | [] => (String.ofList seg.reverse :: segs).reverse
  | '.' :: cs => splitDotsGo [] (String.ofList seg.reverse :: segs) cs
  | c :: cs => splitDotsGo (c :: seg) segs cs

/-- Split a dotted identifier into its segments on `.`. -/
private def splitDots (s : String) : List String := splitDotsGo [] [] s.toList

/-- Map a surface identifier to a term: a single segment becomes `Term.var`, a
dotted name becomes `Term.qual` with its segments. -/
private def nameTerm (s : String) : Term :=
  match splitDots s with
  | [x] => Term.var x
  | qs => Term.qual qs

/-! ## Term and type grammar (design.md 3.2, ASCII rendering of 4.1) -/

/- Surface operator mapping, loosest to tightest binding: `->` (right) to
`Term.imp`, `\/` (right) to `Term.or`, `/\` (right) to `Term.and`, `=`
(non-associative, unary operands) to `Term.eq`, prefix `~` to `Term.not`, then
atoms. Recursion is structural on an explicit fuel parameter so that the parser
stays fully kernel-evaluable; the fuel bound `8 * |tokens| + 16`
exceeds the worst-case descent depth, so exhaustion is unreachable. -/
mutual
private def parseTerm (subj : String) : Nat → List Tok → Except Diagnostic (Term × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts => parseImp subj f ts

private def parseImp (subj : String) : Nat → List Tok → Except Diagnostic (Term × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    andThen (parseOr subj f ts) fun a ts1 =>
    match tokPeek ts1 with
    | some (.punct "->") =>
      andThen (expectPunct subj "->" ts1) fun _ ts2 =>
      andThen (parseImp subj f ts2) fun b ts3 =>
      pureTok (Term.imp a b) ts3
    | _ => pureTok a ts1

private def parseOr (subj : String) : Nat → List Tok → Except Diagnostic (Term × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    andThen (parseAnd subj f ts) fun a ts1 =>
    match tokPeek ts1 with
    | some (.punct "\\/") =>
      andThen (expectPunct subj "\\/" ts1) fun _ ts2 =>
      andThen (parseOr subj f ts2) fun b ts3 =>
      pureTok (Term.or a b) ts3
    | _ => pureTok a ts1

private def parseAnd (subj : String) : Nat → List Tok → Except Diagnostic (Term × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    andThen (parseEq subj f ts) fun a ts1 =>
    match tokPeek ts1 with
    | some (.punct "/\\") =>
      andThen (expectPunct subj "/\\" ts1) fun _ ts2 =>
      andThen (parseAnd subj f ts2) fun b ts3 =>
      pureTok (Term.and a b) ts3
    | _ => pureTok a ts1

private def parseEq (subj : String) : Nat → List Tok → Except Diagnostic (Term × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    andThen (parseUnary subj f ts) fun a ts1 =>
    match tokPeek ts1 with
    | some (.punct "=") =>
      andThen (expectPunct subj "=" ts1) fun _ ts2 =>
      andThen (parseUnary subj f ts2) fun b ts3 =>
      pureTok (Term.eq a b) ts3
    | _ => pureTok a ts1

private def parseUnary (subj : String) : Nat → List Tok → Except Diagnostic (Term × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    match tokPeek ts with
    | some (.punct "~") =>
      andThen (expectPunct subj "~" ts) fun _ ts1 =>
      andThen (parseUnary subj f ts1) fun a ts2 =>
      pureTok (Term.not a) ts2
    | _ => parseAtom subj f ts

private def parseAtom (subj : String) : Nat → List Tok → Except Diagnostic (Term × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    match ts with
    | Tok.kw "forall" :: ts1 => parseQuantifier Term.all subj f ts1
    | Tok.kw "exists" :: ts1 => parseQuantifier Term.ex subj f ts1
    | Tok.kw "lambda" :: ts1 => parseLambda subj f ts1
    | Tok.kw "true" :: ts1 => pureTok (Term.lit (Lit.bool true)) ts1
    | Tok.kw "false" :: ts1 => pureTok (Term.lit (Lit.bool false)) ts1
    | Tok.id s :: ts1 =>
      match tokPeek ts1 with
      | some (.punct "(") =>
        andThen (expectPunct subj "(" ts1) fun _ ts2 =>
        andThen (parseAppArgs subj s [] f ts2) fun tm ts3 => pureTok tm ts3
      | _ => pureTok (nameTerm s) ts1
    | Tok.int n :: ts1 => pureTok (Term.lit (Lit.nat n)) ts1
    | Tok.punct "(" :: ts1 =>
      andThen (parseTerm subj f ts1) fun a ts2 =>
      andThen (expectPunct subj ")" ts2) fun _ ts3 =>
      pureTok a ts3
    | t :: _ => synError subj ("expected term, found " ++ tokDesc t)
    | [] => synError subj "expected term, found end of input"

/-- Application arguments: `term { "," term }`, at least one argument
(design.md 3.2 argument_list). The head keeps its full text (dots included). -/
private def parseAppArgs (subj : String) (head : String) (acc : List Term) :
    Nat → List Tok → Except Diagnostic (Term × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    andThen (parseTerm subj f ts) fun a ts1 =>
    match tokPeek ts1 with
    | some (.punct ",") =>
      andThen (expectPunct subj "," ts1) fun _ ts2 =>
      parseAppArgs subj head (a :: acc) f ts2
    | _ =>
      andThen (expectPunct subj ")" ts1) fun _ ts2 =>
      pureTok (Term.app head (TermList.ofList (a :: acc).reverse)) ts2

/-- Quantifier body after `forall`/`exists (x : T)`: `.` then a full term. -/
private def parseQuantifier (mk : Name → Ty → Term → Term) (subj : String) :
    Nat → List Tok → Except Diagnostic (Term × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    andThen (expectPunct subj "(" ts) fun _ ts0 =>
    andThen (expectIdent subj ts0) fun x ts1 =>
    andThen (expectPunct subj ":" ts1) fun _ ts2 =>
    andThen (parseType subj f ts2) fun A ts3 =>
    andThen (expectPunct subj ")" ts3) fun _ ts4 =>
    andThen (expectPunct subj "." ts4) fun _ ts5 =>
    andThen (parseTerm subj f ts5) fun b ts6 =>
    pureTok (mk x A b) ts6

/-- Lambda binder after `lambda (x : T)`: `=>` then a full term. -/
private def parseLambda (subj : String) : Nat → List Tok → Except Diagnostic (Term × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    andThen (expectPunct subj "(" ts) fun _ ts0 =>
    andThen (expectIdent subj ts0) fun x ts1 =>
    andThen (expectPunct subj ":" ts1) fun _ ts2 =>
    andThen (parseType subj f ts2) fun A ts3 =>
    andThen (expectPunct subj ")" ts3) fun _ ts4 =>
    andThen (expectPunct subj "=>" ts4) fun _ ts5 =>
    andThen (parseTerm subj f ts5) fun b ts6 =>
    pureTok (Term.lam x A b) ts6

/-- Type expression for binder and substitution types: `type := sortId [ "->" type ]`
with right-associative `Ty.arrow`. Unknown sorts are parse errors. -/
private def parseType (subj : String) : Nat → List Tok → Except Diagnostic (Ty × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    andThen (expectIdent subj ts) fun s ts1 =>
    match sortOf s with
    | none => synError subj ("unknown sort '" ++ s ++ "'")
    | some sr =>
      match tokPeek ts1 with
      | some (.punct "->") =>
        andThen (expectPunct subj "->" ts1) fun _ ts2 =>
        andThen (parseType subj f ts2) fun B ts3 =>
        pureTok (Ty.arrow (Ty.srt sr) B) ts3
      | _ => pureTok (Ty.srt sr) ts1
end

/-- Interpret a surface term as a type expression for `type`, `definition`, and
`function` declarations: sort identifiers map through the sort table, `a -> b`
becomes `Ty.arrow`, and anything else maps to `none` (the declaration is then
registered with `ty = none`; documented 0.1 limitation). -/
private def termAsTy? : Term → Option Ty
  | .var s => (sortOf s).map Ty.srt
  | .qual qs =>
    match qs with
    | [seg] => (sortOf seg).map Ty.srt
    | ["Prop", "classical"] => some (Ty.srt (.prop .classical))
    | ["Prop", "constructive"] => some (Ty.srt (.prop .constructive))
    | ["Prop", "linear"] => some (Ty.srt (.prop .linear))
    | _ => none
  | .imp a b =>
    match termAsTy? a, termAsTy? b with
    | some x, some y => some (Ty.arrow x y)
    | _, _ => none
  | _ => none

/-! ## Certificates assembled from surface syntax -/

/-- Surface proof body: steps in source order, holes in source order, and the
step id named by the `conclude` clause. -/
private structure ParsedProof where
  steps : List Step
  holes : List SorryInfo
  conclude : String

/-- The minimal certificate attached to axiom and assumption declarations: the
declared proposition is both target and conclusion, the logical system defaults
to constructive, and contexts, steps, dependencies, and holes are empty. -/
private def mkPremiseCert (cid : String) (p : Term) : Cert :=
  { id := cid, target := p, logic := .constructive, ctx := [], assums := [],
    deps := [], steps := [], conclusion := p, holes := [] }

/-- The theorem certificate: target is the declared proposition, dependencies are
the `depends_on` identifiers, steps and holes come from the proof body, and the
conclusion is the conclusion of the step named by the `conclude` clause when
that step exists, else the target. The logical system defaults to constructive:
the 0.1 surface syntax carries no system annotation for theorems. -/
private def mkTheoremCert (nm : String) (target : Term) (deps : List String) (pp : ParsedProof) : Cert :=
  let concl := (pp.steps.filter (fun s => s.id == pp.conclude)).head?.map (fun s => s.concl)
  { id := nm ++ ".proof", target := target, logic := .constructive, ctx := [], assums := [],
    deps := deps, steps := pp.steps, conclusion := concl.getD target, holes := pp.holes }

/-- A declaration with no auxiliary data (sort declarations). -/
private def mkSimpleDecl (nm : String) (k : DeclKind) : Decl :=
  { name := nm, kind := k, ty := none, logic := none, deps := [], axMeta := none,
    cert := none, status := .certified }

/-! ## Axiom metadata (design.md 6.1) -/

/-- Axiom category values accepted on the surface. -/
private def categoryOf (subj s : String) : Except Diagnostic AxiomCategory :=
  match s with
  | "foundational" => .ok .foundational
  | "structural" => .ok .structural
  | "local" => .ok .local
  | "experimental" => .ok .experimental
  | _ => synError subj ("unknown category '" ++ s ++ "'")

/-- Axiom scope values accepted on the surface; `proof` maps to `proofBound`. -/
private def scopeOf (subj s : String) : Except Diagnostic AxiomScope :=
  match s with
  | "global" => .ok .global
  | "module" => .ok .module
  | "proof" => .ok .proofBound
  | "isolated" => .ok .isolated
  | _ => synError subj ("unknown scope '" ++ s ++ "'")

/-- Accumulated metadata fields while parsing keys. -/
private structure MetaAcc where
  category : Option AxiomCategory := none
  scope : Option AxiomScope := none
  author : Option String := none
  description : Option String := none
  justification : Option String := none
  consistency : Option String := none

private def metaAcc0 : MetaAcc :=
  { category := none, scope := none, author := none, description := none,
    justification := none, consistency := none }

/-- Parse the keys of a metadata block. Keys may appear in any order, each
exactly once; all six registry keys are required so that a complete `AxiomMeta`
can be produced. -/
private def parseMetaKeys (subj : String) (acc : MetaAcc) :
    Nat → List Tok → Except Diagnostic (MetaAcc × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    match tokPeek ts with
    | some (.punct "}") => pureTok acc ts
    | some _ =>
      andThen (expectIdent subj ts) fun key ts1 =>
      andThen (expectPunct subj ":" ts1) fun _ ts2 =>
      if key == "category" then
        if acc.category.isSome then synError subj "duplicate metadata key 'category'"
        else
          andThen (expectWordTok subj ts2) fun w ts3 =>
          match categoryOf subj w with
          | .error e => .error e
          | .ok cat => parseMetaKeys subj { acc with category := some cat } f ts3
      else if key == "scope" then
        if acc.scope.isSome then synError subj "duplicate metadata key 'scope'"
        else
          andThen (expectWordTok subj ts2) fun w ts3 =>
          match scopeOf subj w with
          | .error e => .error e
          | .ok sc => parseMetaKeys subj { acc with scope := some sc } f ts3
      else if key == "author" then
        if acc.author.isSome then synError subj "duplicate metadata key 'author'"
        else
          andThen (expectStr subj ts2) fun s ts3 =>
          parseMetaKeys subj { acc with author := some s } f ts3
      else if key == "description" then
        if acc.description.isSome then synError subj "duplicate metadata key 'description'"
        else
          andThen (expectStr subj ts2) fun s ts3 =>
          parseMetaKeys subj { acc with description := some s } f ts3
      else if key == "justification" then
        if acc.justification.isSome then synError subj "duplicate metadata key 'justification'"
        else
          andThen (expectStr subj ts2) fun s ts3 =>
          parseMetaKeys subj { acc with justification := some s } f ts3
      else if key == "consistency" then
        if acc.consistency.isSome then synError subj "duplicate metadata key 'consistency'"
        else
          andThen (expectText subj ts2) fun s ts3 =>
          parseMetaKeys subj { acc with consistency := some s } f ts3
      else synError subj ("unknown metadata key '" ++ key ++ "'")
    | none => synError subj "expected metadata key, found end of input"

/-- Parse an axiom metadata block: `metadata { key : value }`. -/
private def parseMetadata (subj : String) : Nat → List Tok → Except Diagnostic (AxiomMeta × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    andThen (expectWordTok subj ts) fun hd ts1 =>
    if hd != "metadata" then synError subj "expected 'metadata'"
    else
      andThen (expectPunct subj "{" ts1) fun _ ts2 =>
      andThen (parseMetaKeys subj metaAcc0 f ts2) fun acc ts3 =>
      andThen (expectPunct subj "}" ts3) fun _ ts4 =>
      match acc.category, acc.scope, acc.author, acc.description, acc.justification, acc.consistency with
      | some cat, some sc, some au, some de, some ju, some co =>
        pureTok { category := cat, scope := sc, author := au, description := de, justification := ju, consistency := co } ts4
      | none, _, _, _, _, _ => synError subj "missing metadata key 'category'"
      | _, none, _, _, _, _ => synError subj "missing metadata key 'scope'"
      | _, _, none, _, _, _ => synError subj "missing metadata key 'author'"
      | _, _, _, none, _, _ => synError subj "missing metadata key 'description'"
      | _, _, _, _, none, _ => synError subj "missing metadata key 'justification'"
      | _, _, _, _, _, none => synError subj "missing metadata key 'consistency'"

/-! ## Proof steps and sorry blocks (design.md 5.1, 7.3) -/

/-- Parse the clause sequence of one proof step. `premise`, `reference`,
`variable`, `assumption`, and `substitution` clauses accumulate; `rule` and
`conclusion` clauses overwrite, last occurrence wins. The clause sequence ends
at `step`, `sorry`, `conclude`, or `}`. -/
private def parseStepClauses (subj : String) (target : Term) (st : Step) :
    Nat → List Tok → Except Diagnostic (Step × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    match tokPeek ts with
    | none => .ok (st, [])
    | some t =>
      let w := tokText t
      if w == "rule" then
        andThen (expectWord subj "rule" ts) fun _ ts1 =>
        andThen (expectWordTok subj ts1) fun r ts2 =>
        parseStepClauses subj target { st with rule := r } f ts2
      else if w == "premise" then
        andThen (expectWord subj "premise" ts) fun _ ts1 =>
        andThen (expectIdent subj ts1) fun p ts2 =>
        parseStepClauses subj target { st with premises := st.premises ++ [p] } f ts2
      else if w == "variable" then
        andThen (expectWord subj "variable" ts) fun _ ts1 =>
        andThen (expectIdent subj ts1) fun x ts2 =>
        andThen (expectPunct subj ":" ts2) fun _ ts3 =>
        andThen (parseType subj f ts3) fun A ts4 =>
        parseStepClauses subj target { st with ctx := st.ctx ++ [(x, A)] } f ts4
      else if w == "assumption" then
        andThen (expectWord subj "assumption" ts) fun _ ts1 =>
        andThen (expectIdent subj ts1) fun h ts2 =>
        andThen (expectPunct subj ":" ts2) fun _ ts3 =>
        andThen (parseTerm subj f ts3) fun P ts4 =>
        parseStepClauses subj target { st with assums := st.assums ++ [(h, P)] } f ts4
      else if w == "reference" then
        andThen (expectWord subj "reference" ts) fun _ ts1 =>
        andThen (expectIdent subj ts1) fun p ts2 =>
        parseStepClauses subj target { st with premises := st.premises ++ [p] } f ts2
      else if w == "substitution" then
        andThen (expectWord subj "substitution" ts) fun _ ts1 =>
        andThen (expectIdent subj ts1) fun x ts2 =>
        andThen (expectPunct subj "<-" ts2) fun _ ts3 =>
        andThen (parseTerm subj f ts3) fun v ts4 =>
        andThen (expectPunct subj ":" ts4) fun _ ts5 =>
        andThen (parseType subj f ts5) fun A ts6 =>
        parseStepClauses subj target
          { st with subst := st.subst ++ [{ var := x, val := v, ty := A }] } f ts6
      else if w == "conclusion" then
        andThen (expectWord subj "conclusion" ts) fun _ ts1 =>
        andThen (parseTerm subj f ts1) fun P ts2 =>
        parseStepClauses subj target { st with concl := P } f ts2
      else if w == "step" || w == "sorry" || w == "conclude" || w == "}" then
        .ok (st, ts)
      else synError subj ("expected step clause, found " ++ tokDesc t)

/-- Parse one proof step: `step` identifier `:` clauses. A step without a
`conclusion` clause receives the theorem's target proposition as its conclusion
(documented rule). -/
private def parseStep (subj : String) (target : Term) :
    Nat → List Tok → Except Diagnostic (Step × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    andThen (expectWord subj "step" ts) fun _ ts1 =>
    andThen (expectIdent subj ts1) fun sid ts2 =>
    andThen (expectPunct subj ":" ts2) fun _ ts3 =>
    parseStepClauses subj target
      { id := sid, rule := "", premises := [], subst := [], ctx := [], assums := [],
        concl := target } f ts3

/-- Accumulated sorry-block fields while parsing keys. -/
private structure SorryAcc where
  id : Option String := none
  expected : Option Term := none
  reason : Option String := none
  owner : Option String := none
  unresolved : Option Bool := none

private def sorryAcc0 : SorryAcc :=
  { id := none, expected := none, reason := none, owner := none, unresolved := none }

/-- Parse the keys of a sorry block (design.md 7.3). `id`, `expected`, `reason`,
and `owner` are required and must occur once; `status` is optional and defaults
to unresolved. Keys may appear in any order. -/
private def parseSorryKeys (subj : String) (acc : SorryAcc) :
    Nat → List Tok → Except Diagnostic (SorryAcc × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    match tokPeek ts with
    | some (.punct "}") => pureTok acc ts
    | some _ =>
      andThen (expectIdent subj ts) fun key ts1 =>
      andThen (expectPunct subj ":" ts1) fun _ ts2 =>
      if key == "id" then
        if acc.id.isSome then synError subj "duplicate sorry key 'id'"
        else
          andThen (expectStr subj ts2) fun s ts3 =>
          parseSorryKeys subj { acc with id := some s } f ts3
      else if key == "expected" then
        if acc.expected.isSome then synError subj "duplicate sorry key 'expected'"
        else
          andThen (parseTerm subj f ts2) fun e ts3 =>
          parseSorryKeys subj { acc with expected := some e } f ts3
      else if key == "reason" then
        if acc.reason.isSome then synError subj "duplicate sorry key 'reason'"
        else
          andThen (expectStr subj ts2) fun s ts3 =>
          parseSorryKeys subj { acc with reason := some s } f ts3
      else if key == "owner" then
        if acc.owner.isSome then synError subj "duplicate sorry key 'owner'"
        else
          andThen (expectStr subj ts2) fun s ts3 =>
          parseSorryKeys subj { acc with owner := some s } f ts3
      else if key == "status" then
        if acc.unresolved.isSome then synError subj "duplicate sorry key 'status'"
        else
          andThen (expectWordTok subj ts2) fun w ts3 =>
          if w == "unresolved" then parseSorryKeys subj { acc with unresolved := some true } f ts3
          else if w == "resolved" then parseSorryKeys subj { acc with unresolved := some false } f ts3
          else synError subj "expected 'unresolved' or 'resolved'"
      else synError subj ("unknown sorry key '" ++ key ++ "'")
    | none => synError subj "expected sorry key, found end of input"

/-- Parse a sorry block: `sorry { keys }`. -/
private def parseSorry (subj : String) : Nat → List Tok → Except Diagnostic (SorryInfo × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    andThen (expectKw subj "sorry" ts) fun _ ts1 =>
    andThen (expectPunct subj "{" ts1) fun _ ts2 =>
    andThen (parseSorryKeys subj sorryAcc0 f ts2) fun acc ts3 =>
    andThen (expectPunct subj "}" ts3) fun _ ts4 =>
    match acc.id, acc.expected, acc.reason, acc.owner with
    | some sid, some exp, some rs, some ow =>
      pureTok { id := sid, expected := exp, reason := rs, owner := ow, unresolved := acc.unresolved.getD true } ts4
    | none, _, _, _ => synError subj "missing sorry key 'id'"
    | _, none, _, _ => synError subj "missing sorry key 'expected'"
    | _, _, none, _ => synError subj "missing sorry key 'reason'"
    | _, _, _, none => synError subj "missing sorry key 'owner'"

/-- Parse the body of a proof block: a sequence of steps and sorry blocks
terminated by `conclude` identifier `}`. -/
private def parseProofBody (subj : String) (target : Term) (acc : ParsedProof) :
    Nat → List Tok → Except Diagnostic (ParsedProof × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    match tokPeek ts with
    | none => synError subj "expected 'conclude', found end of input"
    | some t =>
      let w := tokText t
      if w == "step" then
        andThen (parseStep subj target f ts) fun st ts1 =>
        parseProofBody subj target { acc with steps := acc.steps ++ [st] } f ts1
      else if w == "sorry" then
        andThen (parseSorry subj f ts) fun h ts1 =>
        parseProofBody subj target { acc with holes := acc.holes ++ [h] } f ts1
      else if w == "conclude" then
        andThen (expectWord subj "conclude" ts) fun _ ts1 =>
        andThen (expectIdent subj ts1) fun cid ts2 =>
        andThen (expectPunct subj "}" ts2) fun _ ts3 =>
        pureTok { steps := acc.steps, holes := acc.holes, conclude := cid } ts3
      else
        synError subj ("expected 'step', 'sorry', or 'conclude', found " ++ tokDesc t)

/-- Parse a proof block: `proof { steps and holes, conclude id }`. -/
private def parseProofBlock (subj : String) (target : Term) :
    Nat → List Tok → Except Diagnostic (ParsedProof × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    andThen (expectKw subj "proof" ts) fun _ ts1 =>
    andThen (expectPunct subj "{" ts1) fun _ ts2 =>
    parseProofBody subj target { steps := [], holes := [], conclude := "" } f ts2

/-! ## Dependencies and declarations (design.md 3.2, 10) -/

/-- Parse the identifier list of a `depends_on` clause. -/
private def parseDepIds (subj : String) (acc : List String) :
    Nat → List Tok → Except Diagnostic (List String × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    andThen (expectIdent subj ts) fun s ts1 =>
    match tokPeek ts1 with
    | some (.punct ",") =>
      andThen (expectPunct subj "," ts1) fun _ ts2 =>
      parseDepIds subj (s :: acc) f ts2
    | _ => pureTok (s :: acc) ts1

/-- Parse the optional `depends_on [ id { , id } ]` clause of a theorem. -/
private def parseDepsOpt (subj : String) :
    Nat → List Tok → Except Diagnostic (List String × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    match tokPeek ts with
    | some (.kw "depends_on") =>
      andThen (expectKw subj "depends_on" ts) fun _ ts1 =>
      andThen (expectPunct subj "[" ts1) fun _ ts2 =>
      andThen (parseDepIds subj [] f ts2) fun ids ts3 =>
      andThen (expectPunct subj "]" ts3) fun _ ts4 =>
      pureTok ids.reverse ts4
    | _ => pureTok [] ts

/-- Parse one declaration (design.md 3.2). Sort declarations are registered as
`.sortD` with `ty = none`: user sorts are recorded by name but are not usable as
`Ty` constructors in 0.1. Assumptions carry a minimal certificate and surface
status `.certified`; documentation auditing (W002) happens downstream. The value
term of a definition is parsed for syntax but not retained: `Decl` has no field
for it in 0.1. -/
private def parseDecl (subj : String) : Nat → List Tok → Except Diagnostic (Decl × List Tok)
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    match ts with
    | Tok.kw "sort" :: ts1 =>
      andThen (expectIdent subj ts1) fun nm ts2 =>
      andThen (expectPunct subj ":" ts2) fun _ ts3 =>
      andThen (expectIdent subj ts3) fun tyw ts4 =>
      if tyw == "Type" then pureTok (mkSimpleDecl nm .sortD) ts4
      else synError subj "expected 'Type'"
    | Tok.kw "type" :: ts1 =>
      andThen (expectIdent subj ts1) fun nm ts2 =>
      andThen (expectPunct subj ":" ts2) fun _ ts3 =>
      andThen (parseTerm subj f ts3) fun t ts4 =>
      pureTok { name := nm, kind := .typeD, ty := termAsTy? t, logic := none, deps := [], axMeta := none, cert := none, status := .certified } ts4
    | Tok.kw "logic" :: ts1 =>
      andThen (expectIdent subj ts1) fun nm ts2 =>
      andThen (expectIdent subj ts2) fun k ts3 =>
      pureTok { name := nm, kind := .logicD, ty := none, logic := some (logicOf k), deps := [], axMeta := none, cert := none, status := .certified } ts3
    | Tok.kw "definition" :: ts1 =>
      andThen (expectIdent subj ts1) fun nm ts2 =>
      andThen (expectPunct subj ":" ts2) fun _ ts3 =>
      andThen (parseTerm subj f ts3) fun t ts4 =>
      andThen (expectPunct subj ":=" ts4) fun _ ts5 =>
      andThen (parseTerm subj f ts5) fun _ ts6 =>
      pureTok { name := nm, kind := .definitionD, ty := termAsTy? t, logic := none, deps := [], axMeta := none, cert := none, status := .certified } ts6
    | Tok.kw "function" :: ts1 =>
      andThen (expectIdent subj ts1) fun nm ts2 =>
      andThen (expectPunct subj ":" ts2) fun _ ts3 =>
      andThen (parseTerm subj f ts3) fun t ts4 =>
      pureTok { name := nm, kind := .functionD, ty := termAsTy? t, logic := none, deps := [], axMeta := none, cert := none, status := .certified } ts4
    | Tok.kw "axiom" :: ts1 =>
      andThen (expectIdent subj ts1) fun nm ts2 =>
      andThen (expectPunct subj ":" ts2) fun _ ts3 =>
      andThen (parseTerm subj f ts3) fun p ts4 =>
      andThen (parseMetadata subj f ts4) fun m ts5 =>
      pureTok { name := nm, kind := .axiomD, ty := none, logic := none, deps := [], axMeta := some m, cert := some (mkPremiseCert (nm ++ ".axiom") p), status := .certified } ts5
    | Tok.kw "assumption" :: ts1 =>
      andThen (expectIdent subj ts1) fun nm ts2 =>
      andThen (expectPunct subj ":" ts2) fun _ ts3 =>
      andThen (parseTerm subj f ts3) fun p ts4 =>
      pureTok { name := nm, kind := .assumptionD, ty := none, logic := none, deps := [], axMeta := none, cert := some (mkPremiseCert (nm ++ ".assumption") p), status := .certified } ts4
    | Tok.kw "theorem" :: ts1 =>
      andThen (expectIdent subj ts1) fun nm ts2 =>
      andThen (expectPunct subj ":" ts2) fun _ ts3 =>
      andThen (parseTerm subj f ts3) fun p ts4 =>
      andThen (parseDepsOpt subj f ts4) fun ds ts5 =>
      andThen (parseProofBlock subj p f ts5) fun pp ts6 =>
      let cert := mkTheoremCert nm p ds pp
      let status : ProofStatus :=
        if (pp.holes.filter (fun h => h.unresolved)).isEmpty then .certified else .incomplete
      pureTok { name := nm, kind := .theoremD, ty := none, logic := none, deps := ds.map (fun s => ({ id := s, kind := .logical } : Dep)), axMeta := none, cert := some cert, status := status } ts6
    | t :: _ => synError subj ("expected declaration, found " ++ tokDesc t)
    | [] => synError subj "expected declaration, found end of input"

/-! ## Program (design.md 3.2) -/

/-- A parsed program: the module name, its imports and exports in source order,
and its declarations in source order. -/
structure Parser.Program where
  module : String
  imports : List String
  exports : List String
  decls : List Decl
  deriving DecidableEq

/-- Parse the `module` header. The subject is `"anon"` here because the module
name is only known once the header has been read. -/
private def parseModuleHeader (ts : List Tok) : Except Diagnostic (String × List Tok) :=
  andThen (expectKw "anon" "module" ts) fun _ ts1 =>
  expectIdent "anon" ts1

/-- Parse the program body: imports, exports, and declarations in any order,
until the end of the token list. -/
private def parseProgramGo (subj : String) (imports exports : List String) (decls : List Decl) :
    Nat → List Tok → Except Diagnostic Parser.Program
  | _, [] => .ok { module := subj, imports := imports.reverse, exports := exports.reverse, decls := decls.reverse }
  | 0, _ => synError subj "parse depth bound exceeded"
  | f + 1, ts =>
    match tokPeek ts with
    | none => .ok { module := subj, imports := imports.reverse, exports := exports.reverse, decls := decls.reverse }
    | some (.kw "import") =>
      match expectKw subj "import" ts with
      | .error e => .error e
      | .ok (_, ts1) =>
        match expectIdent subj ts1 with
        | .error e => .error e
        | .ok (nm, ts2) => parseProgramGo subj (nm :: imports) exports decls f ts2
    | some (.kw "export") =>
      match expectKw subj "export" ts with
      | .error e => .error e
      | .ok (_, ts1) =>
        match expectIdent subj ts1 with
        | .error e => .error e
        | .ok (nm, ts2) => parseProgramGo subj imports (nm :: exports) decls f ts2
    | some (.kw _) =>
      match parseDecl subj f ts with
      | .error e => .error e
      | .ok (d, ts1) => parseProgramGo subj imports exports (d :: decls) f ts1
    | some t => synError subj ("expected declaration, found " ++ tokDesc t)

/-- Parse a whole program (design.md 3.2): a `module` header, then any sequence
of `import`, `export`, and declaration clauses to the end of input.

The term grammar renders the design.md 4.1 vocabulary in ASCII with precedence,
loosest to tightest: `->` (to `Term.imp`, right-associative), `\/` (`Term.or`),
`/\` (`Term.and`), `=` (`Term.eq`, non-associative, unary operands), prefix `~`
(`Term.not`), then atoms. Applications are `identifier ( term { , term } )` with
at least one argument; quantifiers are `forall`/`exists (x : T) . body`; lambdas
are `lambda (x : T) => body`. Binder types are type expressions mapped through
the sort table (`Bool`, `Nat`, `Int`, `Rat`, `Prop.<system>`), with `->` building
`Ty.arrow`.

The first lexical or syntactic error aborts parsing and is returned as a
`Diagnostic` with code `.E004` (the registry's designated parse-failure code;
0.1 has no dedicated syntax code), subject equal to the module name once read
(else `"anon"`), and a short lowercase detail. Parsing is deterministic: the
same input always yields the same result. -/
def Parser.parse (src : String) : Except Diagnostic Parser.Program :=
  match Parser.tokenize src with
  | .error e => .error e
  | .ok toks =>
    let fuel := 8 * toks.length + 16
    match parseModuleHeader toks with
    | .error e => .error e
    | .ok (nm, ts) => parseProgramGo nm [] [] [] fuel ts

/-- Convenience: parse and return the declaration list only. -/
def Parser.parseDecls (src : String) : Except Diagnostic (List Decl) :=
  match Parser.parse src with
  | .error e => .error e
  | .ok p => .ok p.decls

/-! ## Examples -/

/-- The design.md 5.2 Identity example, as surface text. -/
def Parser.identityExample : String :=
"-- design.md 5.2 example
module Examples.Identity

theorem Identity
    : forall (P : Prop.classical). P -> P

proof {
    step s1:
        rule forall_intro
        variable P : Prop.classical

    step s2:
        rule implication_intro
        assumption h1 : P

    step s3:
        rule assumption
        reference h1

    step s4:
        rule implication_intro
        conclusion P -> P

    step s5:
        rule forall_intro
        conclusion forall (P : Prop.classical). P -> P

    conclude s5
}"

/-- Design.md 6.1 axiom example, as surface text. The forall separator is `.`
(the design.md 3.2 grammar) rather than the `,` shown illustratively in 6.1, and
the application `P(0)` is parenthesized because application arguments are full
terms; `(P(0)) -> ...` keeps the arrow at the implication level. The proposition,
its structure, and the metadata keys are those of design.md 6.1. -/
def Parser.inductionExample : String :=
"-- design.md 6.1 example
module Arithmetic.Natural

axiom Natural.Induction
    : forall (P : Nat -> Prop.constructive).
        (P(0)) ->
        (forall (n : Nat).
            P(n) -> P(successor(n))) ->
        forall (n : Nat). P(n)

metadata {
    category: foundational
    author: \"project\"
    description: \"Induction principle for natural numbers.\"
    scope: global
    consistency: unverified
    justification: \"Foundational commitment.\"
}"

/-- A theorem with an explicit proof hole (design.md 7.3). -/
def Parser.sorryExample : String :=
"-- design.md 7.3 example
module Examples.Hole

theorem Hole
    : P -> P

proof {
    step s1:
        conclusion P -> P

    sorry {
        id: \"hole.s2\"
        expected: P -> P
        reason: \"Proof construction incomplete.\"
        owner: \"Logic.Foundation\"
        status: unresolved
    }

    conclude s1
}"

-- The 5.2 certificate parses into exactly one theorem declaration.
example : (match Parser.parse Parser.identityExample with | .ok p => p.decls.length | .error _ => 0) = 1 := by native_decide
example : (match Parser.parse Parser.identityExample with
  | .ok p =>
    match p.decls with
    | d :: _ => d.kind
    | [] => DeclKind.sortD
  | .error _ => DeclKind.sortD) = .theoremD := by native_decide
example : (match Parser.parse Parser.inductionExample with
  | .ok p =>
    match p.decls with
    | d :: _ => d.axMeta.isSome
    | [] => false
  | .error _ => false) = true := by native_decide
-- the Identity theorem's certificate has five steps and concludes the identity proposition
example : (match Parser.parse Parser.identityExample with
  | .ok p => match p.decls with
    | d :: _ => match d.cert with
      | some c => c.steps.length = 5 && c.conclusion == Term.all "P" (Ty.srt (Srt.prop .classical)) (Term.imp (.var "P") (.var "P"))
      | none => false
    | [] => false
  | .error _ => false) = true := by native_decide

-- Module header, line comments, and lexical/syntax diagnostics behave deterministically.
example : (match Parser.parse Parser.identityExample with | .ok p => p.module = "Examples.Identity" | .error _ => false) = true := by native_decide
example : (match Parser.tokenize "module M -- trailing comment" with | .ok _ => true | .error _ => false) = true := by native_decide
example : (match Parser.tokenize "module $M" with | .ok _ => false | .error _ => true) = true := by native_decide
example : (match Parser.parse "module M\ntheorem forall : P" with | .ok _ => false | .error _ => true) = true := by native_decide

-- An unresolved hole makes the theorem surface status incomplete (design.md 7.3).
example : (match Parser.parse Parser.sorryExample with
  | .ok p => match p.decls with
    | d :: _ => match d.cert with
      | some c => c.holes.length = 1 && d.status = ProofStatus.incomplete
      | none => false
    | [] => false
  | .error _ => false) = true := by native_decide


end L0
