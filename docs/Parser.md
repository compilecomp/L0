# Parser

## Abstract

`L0/Parser.lean` turns the surface text of the design.md 3 grammar into the explicit core representation defined in `L0.Basic`. Inputs are UTF-8 source text: one `module` header followed by `import`, `export`, and declaration clauses. Outputs are either a `Parser.Program` value holding the module name, its imports and exports, and its declarations as `Decl` records with attached `Cert` values, or exactly one `Diagnostic` describing the first lexical or syntactic error. The tokenizer and the recursive-descent parser are deterministic and total: the same input always yields the same result, and no input raises an exception.

## Formal Definitions

Signatures as defined in `L0/Parser.lean`. All items live in `namespace L0`.

Tokens (design.md 3.1):

```lean
inductive Tok where
  | kw : String → Tok
  | id : String → Tok
  | int : Nat → Tok
  | str : String → Tok
  | punct : String → Tok
deriving DecidableEq, Repr
```

- `kw` carries a reserved keyword from `reservedKeywords`; `id` carries an identifier or a qualified name with its dots; `int` carries a digit-sequence value; `str` carries a double-quoted string without escape processing; `punct` carries one of the punctuation marks `( ) : := , . -> => /\ \/ ~ = [ ] { }`. The mark `=>` is not spelled out in design.md 3.2 but is required by the lambda binder syntax of this grammar.

Tokenizer and program:

```lean
def Parser.tokenize (src : String) : Except Diagnostic (List Tok)

structure Parser.Program where
  module : String
  imports : List String
  exports : List String
  decls : List Decl
  deriving DecidableEq

def Parser.parse (src : String) : Except Diagnostic Parser.Program
def Parser.parseDecls (src : String) : Except Diagnostic (List Decl)
```

- `Parser.tokenize`. Domain: source text. Range: `Except Diagnostic (List Tok)`; the token list in source order, or one lexical diagnostic. Lexical errors use code `E004` with subject `"anon"`, because the module name is not yet known at tokenize time.
- `Parser.Program`. Domain: one parsed module. `module` is the qualified header name; `imports` and `exports` are the identifier lists in source order; `decls` is the declaration list in source order.
- `Parser.parse`. Domain: source text. Range: `Except Diagnostic Parser.Program`; the parsed program or one diagnostic for the first error.
- `Parser.parseDecls`. Domain: source text. Range: the declaration list of `Parser.parse` on success, or the same diagnostic.

Public fixtures:

```lean
def Parser.identityExample  : String
def Parser.inductionExample : String
def Parser.sorryExample     : String
```

`identityExample` is the design.md 5.2 certificate as surface text; `inductionExample` is the design.md 6.1 axiom with metadata; `sorryExample` is a theorem with one explicit proof hole per design.md 7.3.

ASCII operator mapping for the term grammar (design.md 4.1 vocabulary rendered in ASCII):

| Surface form | Core representation | Binding |
| --- | --- | --- |
| `a -> b` | `Term.imp a b` | right-associative, loosest |
| `a \/ b` | `Term.or a b` | right-associative |
| `a /\ b` | `Term.and a b` | right-associative |
| `a = b` | `Term.eq a b` | non-associative, unary operands |
| `~ a` | `Term.not a` | prefix |
| `forall (x : T) . b` | `Term.all x T b` | binder, parentheses mandatory |
| `exists (x : T) . b` | `Term.ex x T b` | binder, parentheses mandatory |
| `lambda (x : T) => b` | `Term.lam x T b` | binder, parentheses mandatory |
| `true`, `false` | `Term.lit (Lit.bool true)` and `Term.lit (Lit.bool false)` | literal |
| digit sequences | `Term.lit (Lit.nat n)` | literal |
| `f(t1, ..., tn)` | `Term.app f (TermList.ofList [t1, ..., tn])` | application, at least one argument |

Sort table for type positions (design.md 3.3, 0.1 subset):

| Surface sort | Core sort |
| --- | --- |
| `Bool` | `Srt.bool` |
| `Nat` | `Srt.nat` |
| `Int` | `Srt.int` |
| `Rat` | `Srt.rat` |
| `Prop.classical` | `Srt.prop .classical` |
| `Prop.constructive` | `Srt.prop .constructive` |
| `Prop.linear` | `Srt.prop .linear` |

`Set(A)` and `Fin(n)` are not accepted in type positions at 0.1; `Prop` requires an explicit system suffix. Binder and substitution types are parsed as `sortId [ "->" type ]`, and `->` builds `Ty.arrow`. Unknown sorts abort with `E004`.

## Algorithm

1. Tokenizer. `Parser.tokenize` allocates fuel `4 * src.length + 8` and runs a single pass. Each iteration consumes one fuel unit: whitespace is skipped; `--` starts a line comment that runs to the end of the line; a letter starts an identifier scan that keeps dots followed by a letter as part of the name and classifies the result through `Name.isReserved` into a keyword or an identifier token; a digit starts an integer scan; a double quote starts a string scan with no escape sequences, and an unterminated string is a lexical error; two-character punctuation is matched greedily before single-character punctuation (`:=`, `->`, `/\`, `\/`, `=>`); the single-character punctuation set is `( ) : , . ~ = [ ] { }`; any other character is a stray-character error with a 0-based offset in the detail. Each iteration processes at least one character, so the fuel cannot run out for an input of the given length. Cost `O(|src|)` over characters.
2. Program structure. `Parser.parse` tokenizes, reads the `module` header (the subject is `"anon"` until the name is read), and then walks the remaining tokens with fuel `8 * tokens.length + 16`: `import` and `export` clauses and declarations appear in any order until the end of input. Declarations dispatch on the leading keyword: `sort`, `type`, `logic`, `definition`, `function`, `axiom`, `assumption`, `theorem`. Cost `O(tokens)`.
3. Term grammar. The recursive descent follows the precedence chain, loosest to tightest: implication, disjunction, conjunction, equality, prefix negation, atoms. Each level attempts the next tighter level first and then consumes its own operator while it is present. The three binary connectives recurse to their own level on the right operand, which makes them right-associative; `=` does not recurse and parses unary operands on both sides. Atoms are the two quantifier binders, the lambda binder, the boolean literals, identifiers and qualified names, applications with at least one comma-separated argument, integer literals, and parenthesized terms. Every grammar level is bounded by the same fuel parameter, and the module states that `8 * tokens.length + 16` exceeds the worst-case descent depth, so the depth-bound error is unreachable.
4. Proof block. `proof { ... }` contains `step` clauses and `sorry` blocks in any order and terminates with `conclude identifier }`. One step accepts the clauses `rule` (a bare word, identifier or keyword, last occurrence wins), `premise` and `reference` (both append to the premise list), `variable` (appends `(x, A)` to the step context), `assumption` (appends `(h, P)` to the step assumption context), `substitution` (appends a `Subst` record), and `conclusion` (overwrites the step conclusion). The clause sequence ends at the next `step`, `sorry`, `conclude`, or `}`. A step without a conclusion clause keeps the theorem's target proposition as its conclusion.
5. Sorry blocks and axiom metadata. A `sorry` block requires the keys `id`, `expected`, `reason`, and `owner`, each exactly once; `status` is optional with values `unresolved` (default) and `resolved`. An axiom `metadata` block requires the six keys `category`, `scope`, `author`, `description`, `justification`, and `consistency`, each exactly once in any order; `category` accepts `foundational`, `structural`, `local`, `experimental`; `scope` accepts `global`, `module`, `proof`, `isolated` with `proof` mapping to `proofBound`; `consistency` accepts a string or a bare word, so the bare word `unverified` of design.md 6.1 parses. Duplicate keys and unknown keys abort with `E004`.
6. Declaration assembly. Axioms and assumptions receive a minimal certificate: the declared proposition is both target and conclusion, the logical system defaults to constructive, and contexts, steps, dependencies, and holes are empty. Theorems receive the certificate identifier `name.proof`, the optional `depends_on [id {, id}]` clause mapped to logical dependency edges, the parsed steps and holes, and the conclusion of the step named by `conclude` when that step exists, otherwise the target. The surface status is `certified` when no hole is unresolved and `incomplete` otherwise (design.md 7.3).
7. First-error abort. Every parse function returns `Except Diagnostic`; the first `.error` propagates unchanged to the caller with code `E004`, subject equal to the module name once read (otherwise `"anon"`), and a short lowercase detail. Parsing is deterministic: the same input always yields the same result.

Complexity. The tokenizer is `O(|src|)`. The descent consumes each token a bounded number of times, so the program parse is `O(tokens)`. Certificate assembly is a linear pass over the parsed steps and holes.

## Invariants

1. `Parser.parse` is a pure function of `src`: no global state, no environment reads, and identical inputs produce identical outputs.
2. Reserved keywords cannot be identifiers: identifier positions reject keyword tokens. The exception is the bare-word grammar, where rule names and metadata values accept keyword tokens, so a registry name such as `assumption` parses after `rule`.
3. Quantifier and lambda binders always consume their parentheses: `forall (x : T) . b`, `exists (x : T) . b`, and `lambda (x : T) => b` require the opening and closing parentheses, the colon, and the type, and abort without them.
4. A step without a `conclusion` clause receives the theorem's target proposition as its conclusion.
5. Unresolved holes set the theorem's surface status to `incomplete`; a theorem whose holes are all absent or resolved is registered as `certified` (design.md 7.3).
6. The first lexical or syntactic error aborts parsing and is reported as a `Diagnostic` with code `E004`; no error recovery follows the first failure.
7. Metadata and sorry keys are single-occurrence: a repeated key aborts, and a missing required key aborts.
8. The fuel bounds are computed from the input (`4 * src.length + 8` for the tokenizer, `8 * tokens.length + 16` for the descent) and exceed the worst-case step counts, so fuel exhaustion cannot occur on any input.

## Integration Points

Depends on: `L0.Basic`. Exact items used: `Term`, `TermList`, `Ty`, `Srt`, `Lit`, `LogicId`, `Cert`, `Step`, `SorryInfo`, `Subst`, `Decl`, `Dep`, `DepKind`, `DeclKind`, `AxiomMeta`, `ProofStatus`, `Diagnostic`, and `Name.isReserved` (token classification). The `Diagnostic` values are constructed with `DiagCode.E004`.

Depended on by:

- `L0.lean`: the root module imports `L0.Parser` as part of the tree; `Main.lean` imports the root. At 0.1 `Main.main` prints the root marker and reads no input; the intended CLI pipeline `parse`, then `Env.build`, then the kernel check, is not wired into the executable yet.
- `L0.Tests` (designated consumer; no module file exists at 0.1): the fixtures are exercised by the compile-checked `example` proofs at the end of `L0/Parser.lean`, which assert the parse results of all three fixtures.

Cross-module signatures:

```lean
Parser.tokenize   (src : String) : Except Diagnostic (List Tok)
Parser.parse      (src : String) : Except Diagnostic Parser.Program
Parser.parseDecls (src : String) : Except Diagnostic (List Decl)
```

## Known Limitations

- Strings have no escape sequences: a string literal runs from one double quote to the next, and there is no way to embed a quote inside a string value.
- `Set(A)` and `Fin(n)` are not accepted as binder or declaration types at 0.1; the sort table is the fixed seven-entry table above.
- User-declared sorts parse and register as `sortD` declarations with `ty = none`, but they map to no `Ty` constructor: using a declared sort in a type position afterwards fails with an unknown-sort error.
- The logical system of a theorem defaults to constructive: the 0.1 surface syntax carries no system annotation for theorems, so both the certificate `logic` field and the classical example of design.md 5.2 surface syntax depend on that default; the parsed `Decl.logic` field is `none`.
- Definitions parse their `:=` body for syntax but do not store it: `Decl` has no field for definition bodies at 0.1, so the parsed value term is discarded.
- The parser accepts the design.md examples through the three fixtures above: `identityExample` reproduces the proof block of design.md 5.2 verbatim, with a module header and a leading comment added; `inductionExample` reproduces design.md 6.1 with two documented deviations, the forall separator `.` (the design.md 3.2 grammar) instead of the illustrative comma, and the parenthesized antecedent `(P(0))` that keeps the arrow at the implication level; `sorryExample` is a theorem with one proof hole carrying the mandatory key set of design.md 7.3 (`id`, `expected`, `reason`, `owner`, plus the optional `status: unresolved`), with sample values that differ from the 7.3 illustration.
- `reference` clauses map to the step's premise list. The kernel resolves those references against the step's assumption context for the `assumption` rule (through `Kernel.effectiveSubst`) and against earlier validated steps for every other rule.
- The `substitution` clause grammar expects the punctuation `<-`, but the tokenizer has no rule that produces a `<-` token: a bare `<` is a stray character. A substitution clause therefore cannot be lexed from surface text at 0.1, and the clause is currently unreachable; explicit substitutions must enter certificates through the core representation instead.
- Parse failures report under `E004` "Invalid certificate" because the 0.1 diagnostic registry of design.md 7.2 has no dedicated syntax code.
- The surface grammar carries no module-version or content-identity syntax; the module header is a name only, and import resolution is not performed by the parser.
