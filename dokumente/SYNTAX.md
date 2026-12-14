# Gabbro — the syntax

**The source for the surface and for the proof.**
[`LANGUAGE.md`](LANGUAGE.md) says which mechanisms there are and why (and does not repeat this
file); here stands how one writes them down — **and what every spelling
has to carry so that it may be written at all.** What does not stand here is not writable.

**Every production carries its attributes** — the range at a number, the
bound at an index, the held witness at a guarded place, the write right at an assignment, the
consumed mark at a call, the rank at a `locks`, the stage at a phase mark, the class at a
register access, the pairing at a publication. A sentence of this grammar is a derivation whose
attributes are satisfied.

> **What every rule of this grammar has to achieve:** discharge one **plumbing** obligation by
> construction — index, overflow, alias, frame, lock, race, refinement. If one of them stays
> hanging on the programmer, that is **a refutation** at that point, not a blemish.
> **Logic** the programmer writes anyway, in every language.

The model in `core/` is the definition of the language; `PERFECT-MODEL.md` is the sole
definition of the goal. The attributed grammar is a typed inductive family there,
its meaning a **total** function, and the outcome type of that function has
exactly two error constructors — `logik` (a clause the writer wrote does not hold) and
`hardware` (an assumption about the machine does not hold). §16 below lists what the theorem does **not** say.

> **Marks in this file.** «SG-n» numbers are stable identifiers for productions, attributes
> and words. `SUGAR` is a spelling that rewrites to the attributed form. Every
> production names the Lean constructor that carries it (`Lean:`), or says that it is
> declaration-level (`Deklaration`) or sugar.

---

## State

Every EBNF rule used in this file is defined in this file, and every production
carries an attribute reading: it names its constructor or its sugar. The vocabulary
in §Vocabulary is closed; words reserved solely for removal refusals (`asm`, `prim`,
`raw`, `entrust`, `extern`) are not vocabulary words. The guardian
(`instrumente/pruefe-lean.py`) holds closure of the rules, reachability from
`program`, terminals covered by the vocabulary, and the reserved-word table. A number
in this file that a guardian contradicted is wrong here, not there.

---

## Six decisions that fix everything else

| | Decision | Reason |
|---|---|---|
| **E1** | **English keywords, German running text, free identifiers** | Caprock's own practice. The vocabulary is a **closed table**; a swap costs the lexer |
| **E2** | **Statement-oriented, assignment is NOT an expression** | `if (x = y)` is not writable; the evaluation order stays visible |
| **E3** | **Nothing is implicit** — no conversion, no copy of a linear value, exhaustive matching, no default value | each of the four classes has a paid-for trap. The single exception is the widening of a range («SG-1»), and it is written as an attribute, not as a conversion |
| **E4** | **Contracts stand BEFORE the body, in a fixed order** | a tool that has to sort cannot say "`effects` is missing here" |
| **E5** | **Every declaration is complete at exactly one place** | no preprocessor, no forward declaration |
| **E6** | **Every attribute is part of the production** — «SG-0» | a rule that a pass checks after the fact can be forgotten by the pass; a rule that is the shape of the derivation cannot. An obligation carried only by a later pass can vanish on a rename; under E6 it has no place to vanish from |

> **`obligation` is NOT a source word.** It stands in the **obligation manifest**, i.e. in the
> **artefact**. The vocabulary here is that of the **source**.

> **Writing rule for these files:** `Backticks` denote **today's Gabbro syntax**. An
> abolished name stands *in italics in quotation marks* — it **is** no longer syntax.

---

## Vocabulary — closed, 247 words

```
  Struktur   module pub use type opaque linear ghost tagged const static fn
             spec impl divergent section arch when
  Vertraege  requires ensures maintains refines breaking effects costs where in
              exhaustive old narrow to induction order advances retires deadline
  Wirkungen  reads writes locks masks allocs consumes borrows moves mints publishes diverges pure
  Ablauf     if else match traverse over by touches retry forever while for until
             bounded progress on_exceeded per_pass return let mut
             unvisited consuming leave leaves next ops result
             exchange update returns insert remove relabel
  Zeiger     ptr normal mmio dma code boot r w rw x own
  Bibliothek format table slot invariant reason state transition device reg
             class fields bank at stride count backed mirrors from depends owner
             assume falsifier unfalsifiable axiom lock protects rank group concurrent rcu observes reclaims
             check checks claim measures gates can_fail floor counterprobe expects
             endian little big reserved
             library payload translator for
             profile rounding fp_contract memory_model interrupt_routing
             arena capacity alloc reset grow pb blw free
             offset_into index into option chain wrapping
             atomic acquire release seq relaxed nothing accumulates merge decreases
             max min add or and held protects rank shared
             embeds scale walk levels node down leaf mappings
             entry vector regs out preserves clobbers stack dispatch
             per cpu ist nested masked awaits port step via
  Fremdkoerper syscall abi number errors kernel target
  Domaenen   slots of chain descendants ancestors queue elems fields threads
             reaches via tree parent child sibling observed occupied
  Typen      u8 u16 u32 u64 i8 i16 i32 i64 f32 f64 rounded finite bool never w1c rc
  Eingebaut  sizeof lenof aligned forall exists true false Self Some None
  Sonderform O @version Held TESTBUILD    (NOT vocabulary words -- see footnote G6)
```

Spellings reserved for refusal: `asm`, `prim`, `raw`, `entrust`, `extern fn` (see §14).

**Everything else is an identifier.** A new word is a language change and needs an entry here.
**`owner`** («SG-9», §9) names the linear mark
that guards a table. The alternative — `protects` with a mark instead of a lock — would make
one word mean two things.

### And a word of the table is a keyword only where the grammar EXPECTS one

At every position where the grammar
writes `ident`, every word of this table is a name. Three positions admit both a keyword
production and a name, and each is decided by the grammar and not by a list:

1. **the head of a `stmt`** — a word followed by `=` `+=` `-=` `&=` `|=` `.` `->` `[` `::` is a
   **place**, because no keyword statement may continue that way;
2. **`old` and `result`** — words inside a contract clause, names everywhere else;
3. **a named `typeexpr` and a named `space`** — the keyword arms stand above the name arm.

**Sixteen of the 247 are still not names.**
Every one of the sixteen names below the position that forces it -- a use-site occurrence
always parses as the keyword form, so a variable of that name could be bound and never
read back:

```
  word       forcing position (keyword arm above the name path, in the Lean parser)
  sizeof     primary `sizeof(place)`                                          :2087
  lenof      primary `lenof(place)`                                           :2087
  aligned    primary `aligned(place, n)`                                      :2103
  forall     quantifier `forall(x in ...)`                                    :2712
  exists     quantifier `exists(x in ...)`                                    :2712
  true       boolean literal                                                  :2052
  false      boolean literal                                                  :2059
  Self       Self-path primary, `Self.slots[s]` place                        :1126 :2125
  Some       option constructor primary and pattern                          :1958 :3929
  None       option nil primary and pattern                                  :1958 :3929
  const      item head `const N : T = ...`, one word before `const fn`       :710 :713
  static     item head `static ...`                                           :714
  if         statement head and if-expression                                :3532
  else       else-branch after `}`                                            :3663
  return     statement head `return expr ;`                                   :3594
  bool       type keyword arm above the named-type arm                       :1102
```

Ten head an expression or a predicate unconditionally; six (`const` `static` `if`
`else` `return` `bool`) cannot be ordinary locals either, because a keyword arm stands
above the name arm at their positions.

Contextual words include `syscall` `abi` `number` `errors` `kernel`, `target` (§12.3),
`arena` `capacity` `alloc` `reset`, `grow` (§9.1), `pb` + `blw` (unbounded heap with
sampling, §9.1), `free` (slot release, §9.1), `profile` `rounding` `fp_contract`
`memory_model` `interrupt_routing`, `translator` `for`, `payload`, `depends`. A word
of the table is a keyword only where the grammar expects one; freeing one of the
sixteen would break a read at the forcing position.

---

## Lexis

```ebnf
ident      = ( letter | "_" ) { letter | digit | "_" } ;
letter     = "a" … "z" | "A" … "Z" | "ä" | "ö" | "ü" | "Ä" | "Ö" | "Ü" | "ß" ;
digit      = "0" … "9" ;
hexdigit   = digit | "a" … "f" | "A" … "F" ;
int        = dec | hex | bin | charlit ;
charlit    = "'" ( ? printable ASCII byte except apostrophe and backslash ? | "\\n" | "\\t" | "\\r" | "\\0" | "\\\\" | "\\'" ) "'" ;
dec        = digit { digit | "_" } ;
hex        = "0x" hexdigit { hexdigit | "_" } ;
bin        = "0b" ( "0" | "1" ) { "0" | "1" | "_" } ;
float      = dec "." dec [ "e" [ "+" | "-" ] dec ] ;           (* «F» *)
(* Maximal munch: `..` eats first, so `1..5` is a range and `1.5` a float. `1.` is refused.
   Only lower-case `e` in the exponent; `0X`/`0B` are refused (`L004`) -- one spelling. *)
string     = quote { char } quote { quote { char } quote } ;   (* «B22» *)
char       = ? any character except quote, backslash and newline ?
           | "\\n" | "\\t" | "\\r" | "\\0" | "\\\\" | "\\\"" ;
quote      = ? the character U+0022 ? ;
newline    = ? end of line ? ;
comment    = linecomment | doccomment | blockcomment ;           (* comments vanish in the lexer *)
linecomment  = "//" { any } newline ;                            (* not exactly `///`; `////` and more are ordinary *)
doccomment   = "///" { any } newline ;                           (* exactly three slashes: kept as trivia *)
blockcomment = "/*" { any | blockcomment } "*/" ;                (* NESTS: `/* a /* b */ still comment */` *)
any        = ? any character ? ;
(* Comment markers inside a string are text, not comments. A `/*` with no closing `*/` before the
   end of the file is refused (`L008`); a stray `*/` is no comment end (it lexes as `*` and `/`).
   A doc comment (`///`) is a distinct trivia kind (`Token.doku` in `lexDoku`, `Art::Doku` in
   `zerlege_mit_doku`) that tools may attach to the following item; the stream the parser reads
   has none, so it never changes what a program means. *)
path       = pathseg { "::" pathseg } ;                        (* G5 *)
pathseg    = ident | "u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64"
           | uint | int | opname ;
(* `u64::max` -- both segments are vocabulary words. `opname` as a segment is the call form
   of a generated table operation (`T::insert`). *)
identlist  = ident { "," ident } ;
regbind    = ident ":" ident ;                                 (* G4 *)
```

Character literals are integer sugar: `'a'` produces the same number token as `97`,
with no new type. A literal holds one printable ASCII byte (32–126) except `'` and `\`,
or one escape: `'\n'` (10), `'\t'` (9), `'\r'` (13), `'\0'` (0), `'\\'` (92), `'\''` (39).
Empty, multi-character, non-ASCII, unknown-escape and unterminated literals are lexer errors.

String literals decode `\n` (10), `\t` (9), `\r` (13), `\0` (0), `\\` (92) and `\"` (34).
Unknown or incomplete escapes and raw newlines are lexer errors. String bounds count the decoded
UTF-8 bytes, including embedded zero bytes; the canonical printer escapes these six characters.

**One comma rule for all lists:** separating comma between the entries, trailing comma
optional. **The `Sonderform` line (G6):** `O` (in `costexpr`), `@version` (in `format`), `Held`
(in `heldpred`) and `TESTBUILD` (in `buildgate`) are terminals of the grammar but not words of
the vocabulary — identifiers in a fixed position, counted and named by the guardian.

**The `Fremdkoerper` row (G6b):** `syscall`, `abi`, `number`, `errors`, `kernel` and `target` are
words of the vocabulary AND terminals the lexer knows («SS-1»); the EBNF
side carries them through `syscalldecl`, and a `syscall` item is checked
against its own shape (`N063`–`N068`, `A005`/`A006`). `entry syscall …` keeps parsing: the
entry name is an identifier, and `syscall` as a `ctx` word stays one there.

**The surface of Gabbro is English**: keywords, refusal messages, the
reports, the vocabulary table. German stays in the working documents of the folder, in source
comments and in every identifier a *user* chooses.

Strings only in `claim`, `reason`, `assume`, `retires … unfalsifiable` and `section`.

*Lean:* the lexis has no constructor. A Lean term is a **tree**, and a tree has no tokens; the
map from the token stream to the tree is the parser. Nothing in the theorem depends on it.

---

## 1. Program, modules, constants

```ebnf
program    = { item } ;
item       = [ buildgate ]
             ( moduledecl | usedecl | typedecl | constdecl | staticdecl | fndecl
             | format | table | arena | reason | state | device | assume | axiom | check
             | atomicdecl | lockdecl | rcudecl | groupDecl | concurrentdecl | accdecl | walkdecl | entrydecl
             | bootdecl | syscalldecl | targetdecl | translatordecl | profiledecl | requiresprofile ) ;
buildgate  = "when" "TESTBUILD" ;                              (* «TB» *)
(* The build gate: `gabbro build --testbuild` opens it, its absence is the shipping build, and a
   gated item then produces NO line of C. `G001` holds the one direction that breaks (ungated
   code calling a gated function), `G002` refuses any other condition, `G003` refuses the name
   as a declaration. `TESTBUILD` is a G6 identifier in fixed position. *)
bootdecl   = "boot" ident "arch" ident "{"
               { bootstep }
               "dispatch" path ";"
             "}" ;
bootstep   = "step" ( call | ident "=" constexpr ) ";" ;
entrydecl  = "entry" ident [ "vector" constexpr ] [ "via" ident ] "arch" ident "{"
               "regs" "in"  "{" [ regbind { "," regbind } [ "," ] ] "}"
               "regs" "out" "{" [ regbind { "," regbind } [ "," ] ] "}"   (* G4 *)
               "preserves" "{" [ identlist ] "}"
               "clobbers"  "{" [ identlist ] "}"                (* G7: empty allowed *)
               entryextra
               "dispatch" path ";"
             "}" ;
entryextra = "stack" ident [ "per" "cpu" ] [ "ist" constexpr ]
             [ "nested" ( "never" | "masked" | "bounded" constexpr ) ] ;
(* The user side of a system call («SS-1», §12.1). The checker holds the
   declaration against its own shape (`N063`-`N068`, `A005`/`A006`). *)
syscalldecl = "syscall" ident
              ( ";"                                               (* a variable *)
              | "(" [ params ] ")" [ "->" typeexpr ] [ "or" ident ]
                ( "abi" ident "arch" ident sysbind syscontract syspair
                | "via" ident syscontract ";" ) ) ;
sysbind     = "number" constexpr
              "regs" "in"  "{" [ regbind { "," regbind } [ "," ] ] "}"
              "regs" "out" "{" [ regbind { "," regbind } [ "," ] ] "}"
              { "stack" ident }
              "clobbers" "{" [ identlist ] "}"
              "errors"   "{" [ errmap { "," errmap } [ "," ] ] "}" ;
syscontract = [ "requires" predlist ]
              [ "ensures"  predlist ]
              "effects" "{" efflist "}"
              [ "costs" "<=" expr "ops" ] ;
syspair     = "assume" ident ( "falsifier" ident | "unfalsifiable" string ) ";"
            | "kernel" path ";" ;
targetdecl  = "target" ident
              ( ";"                                               (* the selection *)
              | "abi" ident "arch" ident "{" { targetbind } "}" ) ;
targetbind  = ident "=" sysbind syspair ;
(* A system call as a NAMED VARIABLE (§12.3): `syscall V;`
   declares it; a gate written `via V` carries its contract, effects and costs and NO
   kernel; each `target T abi A arch X { V = sysbind syspair }` binds the variable for one
   kernel ABI, and `target T;` selects the active one (or `--target T`). The literal form
   (`abi … sysbind … syspair` at the gate) stays for units without targets (`N567`). *)
(* `{ "stack" ident }` between `regs out` and `clobbers` names
   the handed-stack register AS a stack -- the one clause that may claim stack-ness, at
   most once (`N447`). It names a register bound in `regs in`, kept and answered (`N446`).
   No new word: `stack` is the `entryextra` word (§1). *)
errmap     = ident [ "=" constexpr ] "=>" ident ;
(* `EBADF = 9 => BadFd` -- the errno number the kernel of THIS
   binding sends; without it, the reason case's declared value. *)
accdecl    = "accumulates" ident ":" typeexpr
             "merge" ( "max" | "min" | "add" | "or" | "and" )
             [ "per" "cpu" constexpr ] [ "assume" ident ] ";" ;
(* `per cpu N` is the CELL COUNT, optional in the grammar and compulsory for lowering. The
   current core is a machine question, a foreign body (`gabbro_kern()`), not an expression.
   `assume a` names the hardware assumption witnessing the generated query:
   without it the unit elaborates but no query list admits it. *)
moduledecl = [ "pub" ] "module" path [ "[" gparams "]" ] "{" { item } "}" ;
usedecl    = [ "pub" ] "use" ( path | ident "=" path "::" "[" garglist "]" ) ";" ;
(* Name spaces of linked projects: a project writes paths from its OWN root. A path whose first segment is the local name of a
   declared dependency (`use store::stock::Shelf;`) goes into the copy of that dependency the
   build assigned; versions are never written (a project declares a dependency once, so its local
   name is unambiguous, and two versions in one program are two copies, `store@1`/`store@2`, of
   which each project sees the one it declared). A path resolves to its first candidate -- inside
   the using module and every enclosing one, innermost first, then the `use` lines of these
   modules ending in its last segment -- that names something VISIBLE: the project's own names
   and the public names of its declared dependencies. Nothing of an undeclared project and no
   private name of a dependency is visible. A path means the same in a library checked alone and
   linked under any program (`aufloeseK_platz`). *)
constdecl  = [ "pub" ] "const" ident ":" typeexpr "=" constValue ";" ;
constexpr  = expr ;                    (* evaluable at translation time; no call of a function
                                          with effects, no place on `mut` *)
constValue = constexpr | arraylit ;
(* A const-table literal. It stands ONLY as a `const`
   initializer of array type (`const T : [u32; N] = […]`); the general
   expression reader never reads `[`, so anywhere else it is `P011` by
   grammar shape. The checker holds it element-wise (`K190`-`K194`).
   Rows may nest (`const T : [[u32; 2]; 2] = [[1, 2], [3, 4]]`). An `expr`
   never reads `[`, so a leading `[` is unambiguously a row; the checker
   holds each row against its dimension (`N285`/`N286`). *)
arraylit   = "[" [ ( arraylit | expr ) { "," ( arraylit | expr ) } [ "," ] ] "]" ;
staticdecl = [ "pub" ] "static" [ "mut" ] ident ":" typeexpr "=" expr
             [ "aligned" expr ] [ "section" string ] [ "shared" ] ";"
                                              (* «SG-21»; `aligned`: M-ALLTAG C, N570 *) ;
```

**Attributes and Lean.** Everything in this section is **declaration-level**: it fixes the
world before the first body and has no run-time meaning of its own.

**Parametric modules (Lean frontend, check model A).** Module parameters and application arguments
use the same `gparams` and `garglist` readers as generic functions (§6):

```gabbro
module stack[T, N: const u32 in 1 .. 65536] {
    table Items count N { slot { v: T, } }
    static mut top: u32 in 0 .. N = 0;
    // Ordinary push/pop function definitions belong here; their bodies and contracts use T and N.
}
use Jobs = stack::[index into Tasks, 64];
use Other = stack::[index into Tasks, 64];
```

Each written `use` creates its own tables, statics and functions. Equal arguments do not share an
instance: `Jobs::Items` and `Other::Items` are disjoint carriers. `Alias::item` resolves to the item's
deterministic instance name. Generated names are checked against all ordinary declarations and
other generated names. Internal references bind in the template's definition scope before parameter
substitution; function parameters, local binders and inner generic parameters retain their scopes.
A private `use` keeps the instance local to the unit; `pub use` exposes its public members subject to
the existing export-hull check.

The actual `elabU` preparation order is parametric modules, generic functions, specification contracts,
then function literals as named ordinary functions. Static callback requirements from module arguments
reach the same `SigPasst` gate as function arguments. The resulting bodies, storage and contracts pass
the existing G exporter and checker; module instantiation changes no G rule or goal premise.
Recursive module application is refused as `parametric-module-recursion`, even with identical
arguments. Expansion-budget exhaustion is `parametric-module-limit`; duplicate aliases and generated
name collisions are `parametric-module-alias-collision` and `parametric-module-name-collision`.
An item without a module substitution rule is refused as `parametric-module-item`.

| production | reading | Lean |
|---|---|---|
| `program`, `moduledecl`, `usedecl` | names are static; a module is a namespace, not a construct | `Deklaration` — one per translation unit |
| `constdecl` | a `const` is a **literal** at every use | `Expr.lit n : Expr Γ Λ (.int n n)` |
| `constdecl` of array type (`arraylit`) | a const table is its **folded elements** at every use; the count is the declared one, each element lies in the element type (`K191`/`K194`) | no constructor; the model certificate is the `List.all` predicate `konstZert` |
| `staticdecl` | a `static` is a **global carrier** with its guards (§11) | `D.Glob`, `D.gtyp`, `D.gbraucht` |
| `bootdecl`, `entrydecl` | a foreign body with a contract: what enters, what leaves, what it clobbers | `D.Ax` — an axiom with `aparams`, `aerg`, `aschreibt` («SG-18») |
| `syscalldecl` (§12.1) | the user side of a system call: ABI binding, generated errno decoding, ghost OS state, assumption or kernel pairing; **`stack` + `child`** — the checked clone handoff (`N446`–`N452`, `N456`/`N457`) | `D.Ax` with `sysabi` — number, register map, clobbers; the answer type is the `ok value | reason r` sum, `einpassen` holds the raw answer against it; the child is a spawned thread |
| `targetdecl`, `syscall V;`, `via V` (§12.3) | **a gate's kernel is a binding, not its text**: the parser fills every `via` gate from the active target's binding before any pass runs, and the checker holds every binding (`N562`-`N567`, inactive targets included) | none of its own — the filled gate is the `syscalldecl` row above; the target's named assumption is the gate's `D.Ax` assumption |
| `accdecl` | a global plus a **generated** assignment `A = merge(A, v)` | `D.Glob` + `Stmt.assignGlob` (SUGAR) |
| `buildgate` | a filter on the item list; the theorem is about the items that are there | none |

> **What `entry … dispatch` does NOT carry — named in §16.** The contract says what a foreign
> body may write; it does not say **when** it runs. A handler that interrupts a body holding a
> lock is a statement about two bodies at once, and the meaning in `Semantik.lean` is of one
> body at a time. `H013`/`H102` remain passes over the declaration, not attributes.

---

## 2. Types — M1, D1, D2

```ebnf
typedecl   = [ "pub" ] [ "opaque" ] [ "linear" [ "ghost" ] ] [ "tagged" ]
             "type" ident [ "(" typelist ")" ] [ markorder ] [ "=" typeexpr ]
             [ "by" ident ] ";" ;
(* `by S` requires a tagged variants declaration; it selects closed dispatch. *)
markorder  = "order" "{" identlist "}" ;
(* «B37»: the stages of a linear mark, in ONE declaration. `order` stands before the `=`
   because it is not a body: an order says which steps are admissible on the value. *)
typeexpr   = intty | floatty | boolty | nevertype | path | array | ptrty | structty | fnptr | variants
             | indexty | stringty
             | tupletype | classifiedtype ;
classifiedtype = "@" ( "public" | "secret" ) "(" typeexpr ")" ;
tupletype  = "(" typeexpr "," typeexpr { "," typeexpr } ")" ;
stringty   = stringHead "max" int ;
stringHead = ident ;
(* The word `string` -- contextual, NOT reserved: only `string`
   directly followed by `max` takes this arm; anything else -- including a user
   type named `string` -- falls through to the name arm. A bounded
   string with declared maximum `max`; the checker rules are `N453`, `N455`,
   `N465`, `N486`. Its storage is one length word plus N bytes, no NUL terminator. *)
(* NO general `option T` («SG-26», §18): over `index into T` it is the
   carrier's index option («SG-4»); over any other `T` the writer spells the
   two-case `tagged` sum themselves — `match` over it is exhaustive by shape,
   so nothing is lost and no constructor is added for what a declaration
   already says. *)
indexty    = [ "option" ] "index" "into" ident ;
(* The GENERATED index type of a table: `0 ..< count`. It stands as a `typeexpr` because it
   must be nameable in a signature -- otherwise the bound would again be a hand-written type
   beside the table. *)
nevertype  = "never" ;                             (* result type of non-returning functions *)
intty      = ( "u8"|"u16"|"u32"|"u64"|"i8"|"i16"|"i32"|"i64" | uint | int ) [ "in" range ] ;
uint       = "u" nonzero ;                             (* 1 .. 64, storage is the next standard width *)
int        = "i" nonzero ;                             (* 1 .. 64, storage is the next standard width *)
nonzero    = "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9" |
             "1" digit | "2" digit | "3" digit | "4" digit | "5" digit | "6" digit ;
(* «SG-1»: in the core EVERY integer type carries its range. `u32` without `in` is
   SUGAR for `u32 in 0 .. u32::max`, `i32` for `i32 in i32::min .. i32::max`; a `wrapping`
   field (§9) is the one place where the width and not the range is the type.
   `uN`/`iN` (LANGUAGE.md §3.4): SUGAR for the next standard storage width plus the exact
   range — `u13` is `u16 in 0 .. 8191`, `i37` is `i64 in -2^36 .. 2^36 - 1`;
   `u0`, `u65`, `i0` and wider are refused (`P008`). The eight standard words keep
   their full-width meaning exactly. Storage uses the storage width; a packed
   table field of type `u13` occupies exactly 13 bits. *)
floatty    = ( "f32" | "f64" ) [ "in" frange ] ;                    (* «F» *)
frange     = fexpr ( ".." | "..=" | "..<" ) fexpr ;
fexpr      = float [ "rounded" ] | ident | int ;
(* «F» -- f32 and f64. `rounded` is COMPULSORY at a literal that is not exactly representable,
   and the only form there. `finite` stands only behind `narrow … to` and establishes
   not-NaN-ness. «SG-17»: in the core a float type ALWAYS carries a range, and every
   value of it is finite and inside -- `f64` without `in` is SUGAR for the widest finite range
   of the width. *)
boolty     = "bool" ;
range      = expr ".." expr | expr "..<" expr ;
array      = "[" typeexpr ";" constexpr "]" ;
(* NO variable-length tail («SG-27», §18): a runtime length is a value the
   declaration does not know, and a bound the declaration does not know is a
   hand-threaded check at every access — manual plumbing. What is writable is
   `backed k` plus `narrow i to 0 ..< k` before the access (§9): one entry
   check, then every access carries the bound as an attribute. *)
structty   = "{" { field } "}" ;
field      = ident ":" fieldty [ "@" bitpos ] [ "offset_into" ( ident | "Self" ) ]
             [ "where" pred ] [ "reserved" ] "," ;
fieldty    = typeexpr
           | typeexpr "embeds" "[" int ":" int "]" [ "scale" constexpr ] ;
bitpos     = int | "[" int ":" int "]" ;
variants   = "{" ident [ "(" typeexpr ")" ] { "," ident [ "(" typeexpr ")" ] } "}" ;
fnptr      = "fn" "(" [ fnptrparams ] ")" [ "->" typeexpr ] fncontract ;
(* «B8»: a function pointer type is a SIGNATURE of its own, because at an indirect call there is
   no name to resolve -- what is known about the callee is what the type says. *)
(* Pointer types are structural. A function `f`
   may be the value of the type when it CONFORMS (`Deklaration.passt`, `SigPasst`): equal
   parameter types, result and reason channel; `f`'s writes among the type's; `f` holds no lock
   by signature and takes none (no lock crosses an indirect call: `N036`, the type's floor stands
   above every rank). A call through the pointer is checked against the TYPE (`RufPasst`), a
   direct call against the callee's own signature. The model's signatures carry no contract, so
   a `requires` (`Held(..)` included) or an `ensures` at a pointer type is refused (`N589`);
   `costs` travels nowhere, as at a function. *)
fncontract = [ "requires" predlist ] [ "ensures" predlist ]
             "effects" "{" efflist "}" "costs" "<=" expr "ops" ;
(* There is no `entry fn` type. In-image bindings are ordinary Gabbro
   functions; foreign code runs only outside the address space through a channel to a
   pinned catalogue row, and no Gabbro type carries a foreign signature. *)
typelist   = typeexpr { "," typeexpr } ;
params     = ident ":" typeexpr { "," ident ":" typeexpr } ;
(* Parameter lists carry no variadic `...`. *)
fnptrparams = fnptrparam { "," fnptrparam } ;
fnptrparam  = [ ident ":" ] typeexpr ;
(* The name in a pointer type is optional: all 11 pointer-type sites in Caprock write none. *)
```

```gabbro
opaque type Pa   = u64;
opaque type Iova = u64;
type SlotIdx  = u32 in 0 ..< NSLOTS;
type Refcount = u32 in 0 .. 0xFFFF_FFFF;
type Cycles   = u64 in 1 .. u64::max;

tagged type ObjectKind = { Untyped(Region), Endpoint(EpId), Frame(Pa), Cnode(SlotIdx) };

linear type Parked;
linear type Uninstalled(ObjectId);
linear ghost type Held(Lock);
linear ghost type BootPhase order { roh, mmu, geraete };
linear ghost type MayWrite(ThreadId, Pa);
linear ghost type Duty(farbtest);   // the parameter is the NAME of a `check` declaration
```

A named string constant retains its annotation at use:
`const Q : string max 8 = "hi!";` can be indexed as `Q[0]`. Locals and parameters hide constants
of the same name. The literal must fit the declared maximum, and each index must be in range;
literal decoding is specified once in Lexis above.

**Closed dispatch: `tagged … by S`.** The Lean frontend uses the canonical spec/impl groups
of §6.1, including their effect arguments and full conformance check:

```gabbro
spec Shape[T] {
    fn area(s: T) -> bool effects {} costs <= 50 ops;
    fn copy(s: T) -> T effects {} costs <= 50 ops;
}
impl Shape[u8] {
    fn area(s: u8) -> bool effects {} costs <= 20 ops { return true; }
    fn copy(s: u8) -> u8 effects {} costs <= 20 ops { return s; }
}
impl Shape[bool] {
    fn area(s: bool) -> bool effects {} costs <= 20 ops { return s; }
    fn copy(s: bool) -> bool effects {} costs <= 20 ops { return s; }
}
tagged type AnyShape = { Circle(u8), Rect(bool) } by Shape;
impl fn area_of(s: AnyShape) -> bool effects {} {
    let answer = Shape::area(s);
    return answer;
}
```

The group's type parameter (`T`, internally `Self`) occurs as exactly one whole parameter
of a dispatchable function, nowhere in its other parameter types or result. A member returning
`Self`, such as `copy`, is static: it generates no dispatcher. Every implementation still
provides it, as required by §6.1. Static calls resolve through the canonical spec resolver;
there is no implementation for the sum itself unless explicitly declared. `Held` in a group contract is refused.

For every dispatchable member, every variant must have exactly one implementation with the
Self-substituted parameter types, result type and reason channel. Parameter names may differ.
Missing, ambiguous, duplicate and incompatible implementations are refused by name, including
`tagged-dispatch-missing-implementation` and `tagged-dispatch-signature-mismatch`.
The generated ordinary function matches the receiver and directly calls one implementation in
each arm, preserving argument order. Its effects are the union of the case effects; written
contracts remain obligations of the ordinary elaboration and proof path. No runtime dispatch
table, heap allocation or new machine construct is introduced.

The actual `elabU` declaration pass runs this check and expansion before library expansion.
Overload selection uses the receiver type from function parameters, globals, explicit local
annotations, inferred constructor/call results and match payloads. An unresolved or ambiguous
receiver is refused. A `by` declaration requires a spec with one type parameter; effect
parameters use the canonical §6.1 representation. Ordinary typing, metadata, contract, cost
and lowering refusals continue to apply to the expanded functions.

**Link-time dispatch: `dyn S`.** A dynamic value uses the same checked tagged-sum
expansion after all linked implementations of the canonical spec group are known:

```ebnf
typeexpr += "dyn" ident [ "effects" "{" efflist "}" ] ;
primary  += "dyn" ident "(" expr ")" ;
```

```gabbro
table Scene count 256 {
    slot { s: dyn Shape effects { reads Circles, reads Rects }, }
}
Scene[i].s = dyn Shape(c);       // c: index into Circles
let a = Shape::area(Scene[j].s);
```

`dyn Shape effects B` closes over exactly the linked implementations whose concrete
effects are a subset of B, with one case carrying that implementation's type. Each
selected payload must be a scalar value of at most eight bytes: an index, integer,
opaque scalar, reason, bool, float or option index. Larger payloads are refused as
`dyn.payload-too-large`; unsupported payload shapes as `dyn.payload-type`. Effect
filtering precedes the payload check. No implementation, unknown specs and unresolved
types are named refusals rather than an empty or guessed representation.

An effect bound is mandatory in a written `dyn S` type when S has effect parameters
(`dyn.effects.required`). Equal effect sets share one generated type regardless of list
order. A producer uses its assignment, parameter, result or let annotation to select
the bound; an unannotated producer uses the unique matching bound in the program.
With no written bound for that spec, its inferred bound is the union of the linked
implementation effects. Multiple matching bounds need contextual type information
(`dyn.producer-bound-required`); there is no implicit conversion between distinct bounds.

Calls use the same match expansion as `tagged … by S`, with the bound B as their effects
and the spec's costs plus one branch. Only dispatchable members can receive a dyn value
(`dyn.non-dispatchable-call`). Dyn values may be stored in tables and passed or returned
as ordinary values. A written match on a dyn value is refused as
`dyn.implementation-test`; narrowing to a concrete type as `dyn.downcast`; equality and
inequality as `dyn.equality`, including equality through arrays of dyn values.
There is no downcast or reflection operation. Dyn occurrences in uninterpreted raw type
or loop headers are refused by name until those headers have structured expansion.

The declaration pipeline checks spec conformance and resolves known static calls,
closes dyn types, expands producers and tagged dispatch, resolves remaining spec calls,
checks the ordinary output forms, then expands libraries. `Dyn.checkedOutput_ordinary`
is the generic output-form gate.
This is a front-end expansion into existing sums and matches: no `Ty.dyn`, machine G
change, address table or allocation is introduced.

**Attributes and Lean.**

| production | attribute | Lean |
|---|---|---|
| `intty` with `in lo .. hi` | a value **is** a number with its two bound proofs; a value outside its range is not constructible | `Ty.int lo hi`, `Wert D (.int lo hi) = Zahl lo hi` |
| `indexty` | `0 ..< count` of the named table; `option` adds `None` | `Ty.index n := .int 0 (n-1)`, `Ty.opt n`, value `Option (Zahl 0 (n-1))` («SG-4») |
| `floatty` with `in` | a value is a machine float **with proofs** that it is finite and inside the range | `Ty.fl lo hi`, `Gleit lo hi` («SG-17») |
| `boolty` | | `Ty.bool` |
| `nevertype` | the type without a value: a body `-> never` can derive **no** `return` | `Ty.never`, `Wert D .never = Empty` («SG-18») |
| `variants` (`tagged`) | a case index **and** its payload, no other shape | `Ty.sum cases`, value `Σ i, Nutzlast (cases.get i)` |
| `reason` values (§9) | one of `n` declared grounds; a parameter, a result, an argument, a bound call value | `Ty.why n`, value `Fin n` |
| `fnptr` | the value is a function that **conforms to this signature** — the proof travels with the value | `Ty.fnptr sig`, value `{f // D.passt f sig = true}` («SG-8», `SigPasst`) |
| `ptrty` (§3) | a capability naming a declared carrier and a right | `Ty.ptr tab rw` |
| `linear type m [order]` | a resource in the context Λ, with a stage | `D.Marke`, `D.stufen`, `Res.marke m stufe` («SG-14») |
| `structty`, `array`, `path` to a type | Named records retain a nominal identity and ordered field types; arrays retain element type and count. Carrier access separately uses the declared table schema (§9). | `Ty.prodOf`, `Ty.arr`; `URecord.ty` in `Parser/Elab/Uebersetze/Records/Schema.lean` |
| a record as a **value** (`-> P`, `p : P`, `let x : P`, `P(a: …)`) | Construction supplies each declared field once with its declared type; parameters, results and projections preserve the record identity. One-field records use the same rule. `bool` fields remain truth values through construction, inference, projection, calls and returns (`if r.ok`, `!r.ok`); numeric fields are not predicates. Missing/duplicate/unknown fields and unsupported placement/where/resource metadata refuse. | `URecord` |
| `opaque` | no operation but equality and passing — a range `n .. n`-free `int` with no arithmetic derivable *(by absence of a constructor, not by a rule)* | `Ty.int` without `add`/… at the use site; the pass `M1` today, the derivation tomorrow |
| `field … @ bitpos`, `embeds`, `offset_into`, `reserved`, `where` | layout is the EMITTER's; the value read is of the field's type and `where` is a check at the read (§9, `Block.check`) | layout: none («SG-16», §16 (4)) |

### Tuples

`(T1, T2, ...)` and `(e1, e2, ...)` denote tuple types and values with at least two
elements. Access is zero-based (`t.0`, `t.1`). `let (a, b) = e;` evaluates `e` once;
`let (a, _) = e;` discards the second field binding. Nested tuple types and expressions
work; nested patterns are refused with `tuple pattern: nested patterns are unsupported`.
Use successive flat bindings to destructure nested values. Wrong pattern arity and an
out-of-range position produce `tuple pattern: arity mismatch` and
`tuple field: index out of range`. Mutable patterns and duplicate bound names are refused.

`(e)` remains grouping. `()` and singleton tuple types are refused; there is no unit
value syntax and no trailing comma. Tuple annotations and function signatures provide
element types; unannotated values use inferred element types. An element whose type
cannot be inferred requires a tuple annotation.

Each structural element-type list generates one record per unit, retaining integer
storage widths and sharing transparent aliases. Internal `#tuple:` type names and
`#tuple-local:` temporaries cannot be source identifiers. Construction, projection and
destructuring use the existing checked record export and product lowering.

### Flat record embedding

A record body may contain `..Name`, for example
`type Body = { ..Pos, mass: f64, };`. Embedded fields precede the record's
own fields, preserving embedding order and each embedded record's field order.
Their types and field metadata are retained. Literals and field access use the
resulting flat field names; embedding introduces no conversion or subtyping.
Duplicate field names, non-record targets and recursive embeddings are refused
with named `record embedding` errors. Existing restrictions on field metadata
remain enforced by the record exporter after expansion.

---

## 3. Pointers and address spaces — M3

```ebnf
ptrty  = "ptr" "<" space "," rights ">" typeexpr ;
space  = "normal" | "mmio" | "dma" | "code" | "boot" | "port" | ident ;
rights = right { "+" right } ;
right  = "r" | "w" | "rw" | "x" | "own" [ "@" ident ] ;
```

**«SG-8»: a pointer is the capability to name a declared carrier, and nothing else.**
Alias questions are answered at the type instead of at an alias analysis: a write through
one name must be visible through every other name for the same carrier, and a value copied
out of a carrier is a copy, not a view.

| | rule | Lean |
|---|---|---|
| **what a pointer points at** | a `ptr<space, right> T` is a value of type *"the carrier `T`, number `n`, with right `rw`"*. Its only producer is the name of a **declared** carrier (`&T`, §4); there is no address of an expression and no arithmetic on a pointer | `Ty.ptr n rw`; `Expr.ptrOf t n (ht : D.tabNr n = some t) rw` |
| **an access through a pointer** | `p->f`, `p[i].f` is **the same access as `T.slots[i].f`**, with the same guards: `Held(L)` for a `protects`-guarded carrier, the ownership mark for an `owner`-guarded one (§9), and the index of the carrier's index type. A pointer is not a way past the guards | `Expr.thru p t ht f i hL` with `hL : darf D t Λ`; theorem `zeiger_hat_waechter` |
| **a write through a pointer** | needs the type `ptr<…, rw>` **and** the write right of the enclosing contract on `T` (`R002`/`R003` as shape) | `Stmt.assignThru (p : Expr … (.ptr n true)) … (hw : V.schreibt t = true)`; theorem `zeiger_schreibt_mit_recht` |
| **two pointers to one carrier** | are two names for the same slots, and that is **harmless**: there is one world, an access reads the world, a write writes it — the stale-answer case of `udp-echo.gab` is a *value* stored in a variable, not a *view*. **A value copied out of a carrier is a copy**; the grammar has no reference to a value. **At a CALL it is not harmless:** two pointer arguments of one root, one of the two parameters writable or `own`, are refused (`R014`; an untraceable pointer is unknown and equals every root), and an exported function that assumes two pointer parameters distinct says so (`R015`, a hint) | no alias question arises in `World D`: theorem `exec_rahmen` holds for every alias; at the call boundary `ParamGetrennt` / `ObjGetrennt` and `r014_objGetrennt` |
| **`own`** | the ownership **mark** of §9 (`table … owner m`): a parameter `ptr<…, own@m> T` is SUGAR for *"`T` is `owner m` and the callee `borrows m`"* — the mark is loaned for the call (`OwnerFlow.loans`) and comes back on normal return (`nachSig` erases and re-appends it; ordinary `produziert` still never mints an ownership mark). Two `own` parameters of one carrier are then not derivable (`R004`): the mark is one («SG-9») | `D.eigner`, `eigner_nie_erzeugt`, `Expr.thruOwn`, `Stmt.assignThruOwn` |
| **`space`** | the barrier follows from the space; the space of a carrier is a declaration fact and the lowering's concern | none — a declaration attribute; `retires … from space` (§6) names it |
| **`x`** | code space; a pointer with `x` is a `fnptr` (§2) for executable code | `Ty.fnptr` |

> **Bytes («SG-16»).** A byte carrier is a table
> whose field is `u8 in 0 .. 255`; `n` bytes from index `i` are ONE number in `0 .. 256ⁿ−1`
> (`Expr.getBytes`, `Stmt.putBytes`), and the attribute at the read is the bound of the
> whole run: `hi(i) + n ≤ count`. A `format` over a byte carrier is a **view**: `offset_into`,
> `@bitpos`, `embeds … scale` are reads of this form (`Zucker.lean` §4, `bitfeld`, `embeds`),
> and **two views on the same bytes read the same world**: a view is not a copy, so a write
> through one is visible through the other at the next read. A stale *value* is a
> variable, and a variable is a copy by the grammar: a value read before a write is a copy;
> whoever reads it after the write reads the world.

### User memory — the seventh side and the validated copy

Section 3 closes the space alphabet at six sides and maps the whole concept
out of the grammar: the space of a carrier is a declaration fact and the
barrier follows from it. That reading holds for kernel carriers, whose bytes
no other party rewrites. It does not hold for bytes that live on the far side
of a user/kernel boundary, where a check of a range and the copy from that
range are two reads and the far side may rewrite the bytes between them. The
hazard to prevent: two reads of the same user bytes with a check between them
must not be able to validate one value and copy another.

#### The two sides

Every boundary-crossing copy names which side each end lives on, and there
are exactly two sides: kernel memory and user memory. The side is a property
of the copy datum, not of the pointer type: a pointer names a declared
carrier, while a copy names a user address, a kernel address, a byte count,
and the direction the bytes move. A kernel step is then either pure,
carrying no copy, or it carries exactly one copy; a loop copying a range
piece by piece is one such step per piece, each checked.

#### The user region, declared

A user-memory region is declared by name and consists of a base address and
a length in bytes, both fixed at the declaration. A validated copy is then
a region, a copy, and a proof of the proposition that the whole accessed
interval lies inside it — inseparable by shape, because the check and the
copy name the same region, the same address, and the same length. Read back
off the shape, the checked pair of address and length is what is copied,
by construction.

#### The validated-copy rule

A validated copy runs as one copy through the checked handle: the checked
reading takes the copy's user address at check time, the copied reading
takes the same address at copy time. The rule states that the checked value
is the copied value — one snapshot, read once. The address part holds by
the handle alone; the value part holds under the single-copy-atomicity
premise (both snapshots agree at the checked address), named explicitly
and satisfiable, never vacuous. Without the premise the goal is unwritable:
a run whose snapshots differ exhibits the hazard. The model forms are
`Seite`, `UserRegion`, `Kopie`, `GepruefteKopie`, `PruefDannKopie`,
`ohneToctou`, `EinSnapshot`.

#### What stays future work

The region check still stands beside the run: the world is one flat mapping
with no side partition, and no statement transition discharges it. Missing
are a range check inside the run and a user partition in the world —
booked in §16.2 item 12.

---

## 4. Expressions — `expr`

```ebnf
expr       = orexpr ;
orexpr     = andexpr { "||" andexpr } ;
andexpr    = cmpexpr { "&&" cmpexpr } ;
cmpexpr    = bitexpr [ ( "==" | "!=" | "<" | "<=" | ">" | ">=" ) bitexpr ] ;
bitexpr    = addexpr { ( "&" | "|" | "^" | "<<" | ">>" | "<<%" ) addexpr } ;
addexpr    = mulexpr { ( "+" | "-" | "+%" | "-%" | "+|" ) mulexpr } ;
mulexpr    = unary { ( "*" | "/" | "%" | "*%" ) unary } ;
(* LANGUAGE.md section 3.4: `+%`, `-%`, `*%`, `<<%` wrap and `+|` saturates;
   each rides at the precedence of its base operator. *)
unary      = [ "!" | "-" | "~" ] primary | fnvalue ;
(* `-` directly before a numeral is a negative LITERAL (`-3` is `Expr.lit (-3)`); `-` before a parenthesised
   operand is the NEGATION (`-(3)` is `Expr.neg (Expr.lit 3)`, `-(a + b)` is `Expr.neg (Expr.add a b)`),
   and so is `-x` over any other operand. One spelling for each model form. *)
(* `~a` is `a ^ <all bits of the declared width>` (`M137`); the operand is unsigned and
   carries a width. *)
fnvalue    = "&" path ;
(* «B8»: the PRODUCER of a function pointer. `&` expects a `path`, not an expression: there is
   no address of an expression in Gabbro. «SG-8»: `&T` for a declared carrier `T` is
   also the producer of a `ptr` -- the one address there is. *)
primary    = int | "true" | "false" | stringlit | place | call | paren | tupleexpr | builtin | optionexpr
             | oldexpr | "result" | reasonval | countexpr ;   (* «SG-24» *)
stringlit  = string ;
(* A bounded-string literal. The value is the UTF-8 bytes of the text
   without the quotes, and the length the checker holds is the byte count
   (`N455` refuses an over-long literal at its slot). Exactly ONE
   text is one value: adjacent texts are joined only for `claim` prose («B22»);
   here concatenation is `+`. *)
countexpr  = "count" ident "in" domain ":" pred ;
(* The number of entries of one table satisfying `pred` — over ONE table only
   (SUGAR «SG-24», §18: a call to the generated count function of the table,
   like `ops insert/remove` in §9 — `Block.bindCall` with its `requires`).
   A cross-table count is a `group` invariant («SG-10»), not a wider domain:
   whoever hand-maintains a count instead of stating it leaks manual plumbing. *)
reasonval  = ident "::" ident ;
(* The producer of a `reason` value: in a function with the channel `or R`, `return R::F;` IS the error
   return (`M122`); a reason is also a value type (`-> R`, `p : R`, `f(R::F)`, `let x = g();`), and in a
   function of result type `R` (whose channel, if any, names another reason) `return R::F;` returns the
   value. A ground compares only against a ground of the same declaration (`M124`). *)
optionexpr = "Some" "(" expr ")" | "None" ;
paren      = "(" expr ")" ;
tupleexpr  = "(" expr "," expr { "," expr } ")" ;
call       = ( path | place ) "(" [ arglist ] ")" ;
(* «B8»: a call over a PLACE is an indirect call; the callee is not known at translation
   time, and what is known about it stands at the type of the place (`fnptr`). A call over a
   place whose last suffix is `.is_some`, with no argument, is the option test `x.is_some()`
   (`Expr.istSome`), not a call. *)
arglist    = arg { "," arg } ;
arg        = [ ident ":" ] expr ;
(* «B7»: a labelled call is the record constructor -- `P(a: 1, b: true)`. There is NO braced
   record literal (`P037`), so a `{` never directly follows an expression. G9: a
   `call` whose `path` names a type IS the conversion.
   A `call` whose single-segment `path` names a case of a `tagged` type IS the
   case construction -- `Variant(payload)`, `Variant()` -- and a bare `place` naming a
   nullary case IS the nullary construction (`Variant`). No new keyword and no new
   production: the parser cannot tell a case from a function, so the resolution stands
   in the checker (`Umgebung::variante`), where a function of the same name wins. *)
builtin    = ( "sizeof" | "lenof" ) "(" ( typeexpr | place ) ")"
           | "aligned" "(" expr "," constexpr ")" ;
oldexpr    = "old" "(" place ")" ;                 (* EXPRESSION, not predicate; only in ensures *)
place      = ident { placesuffix } ;
placesuffix= "." ident | "." int | "[" expr "]" | "->" ident ;
placelist  = place { "," place } ;
```

A slice `value[first .. last]` selects the half-open range from `first`
through the element before `last`. Slices support compile-time endpoints
over fixed arrays and strings whose exact bytes are known to the typed
lowerer. Both endpoints must lie in the actual domain. For a constant
string they count UTF-8 bytes, including an endpoint equal to the byte
length. An empty slice is valid at any checked endpoint. Array slices
produce an ordinary array value of length `last - first`. Bind a memory
read to a local before materialising a slice with zero or multiple elements.
Direct indexing as in `array[first .. last][i]` checks the relative index
and reads the original array without an intermediate slice.
The full slice `local[0 .. lenof(local)]` preserves the array or string
local, including a string whose byte length is known only at runtime.
An array local also supports `array[start .. start + N]` for an integer
local `start` and a compile-time count `N`. The complete interval of
`start` must be nonnegative and fit with `N` inside the array length.
The result is a value of array type with length `N`.
Its length and element observations also lower directly. The length is
`N`, and indexing reads the original array at `start + index`.
Slices also support `lenof(array[first .. last])` and
`array[first .. last][index]` for a local array. Each integer operand can
be a local with a resolved interval or a static expression.
The endpoint ranges must imply `0 <= first <= last <= lenof(array)`.
The index range must imply `0 <= index < last - first`. The numeric locals
must have resolved intervals. These forms compute the length or read the
original array directly.
Successive slices of the same local array can be observed together. In
`lenof(a[i .. j][k .. l])` and `a[i .. j][k .. l][n]`, the inner endpoint
ranges must fit within the minimum length of the outer slice. The resulting
length is `l - k`. The element is read once at `i + k + n` in the original
array.
The same runtime observations work on a string literal. They use its
exact UTF-8 byte count as the bound and read the original literal for
indexed access. Both endpoints can vary within their checked ranges.

### Finite folds and boolean existence

```ebnf
primary    += foldexpr | existsexpr ;
foldexpr    = ( "add" | "min" | "max" ) ident "in" domain
              [ "where" pred ] ":" expr [ "else" expr ] ;
existsexpr  = "exists" ident "in" domain ":" pred ;
```

```gabbro
let open_sum = add k in slots of Orders where Orders[k].open : Orders[k].amount;
let best = min k in slots of Jobs : Jobs[k].latency else 0;
let worst = max k in slots of Jobs : Jobs[k].latency else 0;
let failed = true && (exists k in slots of Jobs : Jobs.slots[k].failed);
```

A fold traverses one finite table domain using an internal accumulator. The
existing slot, tree and fixed-array domain exporters determine its iteration
order and membership. The binder is in scope in the filter and element
expression; the `else` expression uses the surrounding scope. Generated local
names cannot collide with source identifiers. An element is evaluated once per
selected slot, after its filter succeeds. Access guards and ordinary expression
checks apply throughout; reading another table in the filter or element is
refused.

`add` starts at zero and forbids `else`. Its integer interval is capacity times
the element interval, including zero when fewer slots can be selected. A result
outside the result type is refused with `fold: result range does not fit its
integer type; narrow the operand first`. A fold never wraps. `min` and `max`
require `else`; the first selected element initializes the result, subsequent
elements update the extremum, and the fallback is evaluated only if no element
was selected. The fallback does not participate in a nonempty reduction.

Float `add` uses an IEEE accumulator initialized to **+0.0**, adding each
selected element in slot order, exactly as the generated `traverse` visits
it. Slot order is part of the meaning: reassociation, tree reductions and
parallel reductions that change the addition order are not allowed.
Float `min` and `max` use the model's ordered strict comparison, retaining
the first selected value on equality (including signed zeros). The kernel
IEEE comparison returns false if either operand is NaN; canonical G float
values are finite, so the existing introduction checks reject NaN and
infinity before they can enter a fold. These checks remain in place for
each generated IEEE operation. Decimal operands use the exact rational
literal and the model's rounding operation. As elsewhere in the canonical
model, `Ty.fl` interprets both f32 and f64 source types in binary64.

An OPEN table has no finite fold capacity and is refused. Missing extrema
fallbacks, an `else` on `add`, unsupported domains and second-table reads are
named refusals. Float folds expand to the existing G IEEE literal and
operation forms. Continuing blocks have a connected exporter. A float
introduction at function top level or in an ending branch remains refused
as `float: IEEE introduction requires a continuing G block; no canonical
Endblock form`: the canonical `Endblock` has no IEEE introductions.

`exists` is an ordinary boolean expression, including in a binding, condition,
boolean operator or return. It elaborates through the existing predicate
exporter to the canonical `Expr.existsSlots`, equivalent to leaving a traversal
on the first matching slot. It introduces no source interpreter or new G form.
Fold costs use the existing traversal and statement cost computation: capacity
times the per-slot work, including filter and update, plus loop and binding
overhead. These syntax extensions do not change the model's guarantees.

**Attributes — every operator names the range of its result** («SG-2», «SG-3»):

| spelling | attribute on the operands | range of the result | Lean |
|---|---|---|---|
| `a + b` | `a : lo₁..hi₁`, `b : lo₂..hi₂` | `lo₁+lo₂ .. hi₁+hi₂` | `Expr.add` |
| `a - b` | | `lo₁−hi₂ .. hi₁−lo₂` | `Expr.sub` |
| `-a` | | `−hi .. −lo` | `Expr.neg` |
| `a * b` | | the min and max of the four corners | `Expr.mul` |
| `a / b`, `a % b` over `0 ..` | **`a : 0 ..`, `b : 1 ..`**: over non-negative operands truncating division and integer division coincide, and `0 ≤ a/b ≤ hi₁`, `0 ≤ a%b ≤ hi₂−1` are theorems | `0 .. hi₁`, `0 .. hi₂−1` | `Expr.div h0 h1`, `Expr.rem` |
| `a / b`, `a % b` signed | **`b : 1 ..` or `b : .. −1`** — the divisor's range excludes zero (`M102` exactly); the quotient is truncating `tdiv`, and `\|a/b\| ≤ \|a\|`, `\|a%b\| < \|b\|` are theorems («SG-3») | `−M .. M` with `M = max \|lo₁\| \|hi₁\|`; `−(N−1) .. N−1` with `N = max \|lo₂\| \|hi₂\|` | `Expr.sdiv hb`, `Expr.srem hb`; theorem `sdivision_ohne_null` |
| `a & b` | both `0 ..` | `0 .. hi₁` | `Expr.band` |
| `a \| b`, `a ^ b`, `~a` | both `0 ..`, and the declared width `w` with `hi₁, hi₂ < 2^w` (`M137`) | `0 .. 2^w − 1` | `Expr.bor w`, `Expr.bxor w` |
| `a << b`, `a >> b` | both `0 ..` | `0 .. hi₁·2^hi₂`, `0 .. hi₁` | `Expr.shl`, `Expr.shr` |
| `a +% b`, `a -% b`, `a *% b` | both exactly `0 .. 2^N − 1`, unsigned, same width (`M153` otherwise, naming `+\|`); a literal operand takes the other's range when its value lies in it | `0 .. 2^N − 1` | `Zahl.addW/subW/mulW` |
| `a <<% b` | `a` exactly `0 .. 2^N − 1` unsigned, `b : 0 .. N − 1` | `0 .. 2^N − 1` | `Zahl.shlW` |
| `a +\| b` | one shared integer range `lo .. hi` (`M154` otherwise); a literal operand takes the other's range | `lo .. hi`, the sum clamped to it | `Zahl.addS` |
| `< <= == != > >=` on integers | | `bool` | `Expr.lt le eq` (the rest by `nicht`, swapped operands) |
| `< <=` on floats | both operands finite by type — the comparison is **total**, the NaN quadrant of «F» does not exist («SG-17») | `bool` | `Expr.fllt`, `Expr.flle` |
| `&& \|\| !` | | `bool` | `Expr.and oder nicht` |
| a narrower range at a wider place | `lo' ≤ lo ∧ hi ≤ hi'` — the ONE implicit widening («SG-1», E3) | `lo' .. hi'` | `Expr.widen h1 h2` |
| `int` literal `n` | | `n .. n` | `Expr.lit n` |
| `true`, `false` | | `bool` | `Expr.tru`, `Expr.fls` |
| `place` = a local | | its type | `Expr.var x` |
| `place` = a `static`/`atomic` | **the guards of the global are in Λ** (`H007`, §11) | its type | `Expr.glob g (hL : gdarf D g Λ)` |
| `place` = `T.slots[i].f`, `r[i].f` | **`i : index into T`** («SG-4»: no other type reaches an index — a wider number reaches it through `narrow`, §7; an index into a table of the same `count` is one, `Ty.index` being the count) **and the guards of `T` are in Λ** («SG-6a») | the field's type | `Expr.slot t f i hL` |
| `n` bytes at `i` of a byte carrier | `i : lo .. hi` with `0 ≤ lo` and `hi + n ≤ count`; guards of the carrier in Λ («SG-16») | `0 .. 256ⁿ − 1` | `Expr.getBytes`; theorem `bytes_in_tabelle` |
| `place` = `p->f`, `p[i].f` | the same, through a pointer (§3) | | `Expr.thru` |
| `Some(e)`, `None` | `e : index into T` | `option index into T` | `Expr.some`, `Expr.none` |
| `x.is_some()` / match on `option` | `x` an `option index into T` at a place (`N593` otherwise): a call through a place whose last suffix is `.is_some`, with no argument, IS the test | `bool` | `Expr.istSome` |
| `Variant(e)` (a `tagged` case) | the payload has the case's type; the case index is in range by shape | the sum type | `Expr.case cs i nutz` |
| `Variant()` / bare `Variant` (a nullary `tagged` case) | nothing to carry — the case index alone says which case it is | the sum type | `Expr.case cs i` with the empty payload |
| `Variant(e)` refused | an unknown or ambiguous case, a missing payload, a payload on a nullary case, a bare name over a payload case, labels at a case (`N280`-`N284`); the payload RANGE stays `M101`'s, its SHAPE `M140`'s | — | — |
| `R::F` | | `reason R` | `Expr.why n r` |
| `&f` | `f` conforms to the `fnptr` at the place (a `let p : fn(…) = &f;`, an argument for a parameter of that type; without a written type, `f`'s own signature) | `fn(…)` | `Expr.fnref f n (h : D.passt f n = true)` |
| `&T` | `T` is the declared carrier number `n` | `ptr<…> T` | `Expr.ptrOf` |
| `old(place)` | only in `ensures`: the value at entry — **under the guards of the place**, like the place | the place's type | `Expr.oldG hL`, `Expr.oldS hL` |
| `result` | only in `ensures`: the answer (a number in a comparison, a truth value as a predicate) | the return type | the head variable of the `ensures` context (`ErgCtx`) |
| `sizeof`, `lenof`, `aligned` | translation-time numbers | `n .. n` | `Expr.lit` (SUGAR) |
| `[e₀, …]` as const initializer | each element folds; the count is the declared one; each element lies in the element type (`K190`/`K191`/`K194`) | the element type, per element | no constructor; the model certificate is `konstZert` |
| a call in expression position | SUGAR for `let t = call; … t …` (§7) | | `Block.bindCall` |
| `x += e` etc. (§7) | SUGAR for `x = x + e` under the rules above | | `Expr.add` |

For a direct condition `if a == b` or `if a != b` on tagged local names of the same declared
type, tag equality expands to exhaustive matches and compares payloads only for equal
cases. Distinct tagged
types refuse; payload equality keeps the ordinary reader's type restrictions. This does not
provide equality for arbitrary aggregates or arbitrary effectful tagged expressions.

**M1 acts here and nowhere else:** every operation must stay within the range of its result
type — and now that is the **shape** of the derivation: `a + b` with `a, b : u32 in 0..1000`
*is* a `u32 in 0..2000`, and at a place of a narrower type there is no constructor to put it.
Guard-derived ranges are available under the local rules of §7. Otherwise the explicit
`narrow x to 1..u32::max else { … }` remains the statement with a named exit.

*Lean:* `Expr : Ctx → List (Res D) → Ty → Type` (`Syntax.lean` §3); theorem `wert_total` (every
expression has a value of its type), `im_bereich` (a number is in its range), `gleit_endlich`
(a float is finite and in its range), `fnptr_passt` (a function pointer conforms to its type),
`division_hat_nenner` (a division had a positive denominator).

---

## 5. Predicates — `pred`. **Here lies the line**

```ebnf
pred       = orpred ;
orpred     = andpred { "||" andpred } ;
andpred    = notpred { "&&" notpred } ;
notpred    = [ "!" ] atompred [ "=>" pred ] ;
atompred   = cmpexpr | quant | member | reach | heldpred | "(" pred ")" ;
heldpred   = "Held" "(" ident [ "," "shared" ] ")" ;
quant      = ( "forall" | "exists" ) ident "in" domain ":" pred ;
domain     = "slots" "of" place                  (* the slots of a table *)
           | "chain" "(" ident "," ident ")" "in" place
           | "descendants" "of" place             (* runs on the `tree` edge of the table, «B41b» *)
           | "ancestors" "of" place               (* «B41»: the same edge, other direction *)
           | "queue" place
           | "fields" "of" path
           | "elems" "of" place                   (* «B12»: binds an INDEX into the array *)
           | "threads"
           | "mappings" "of" place ;              (* generated from a walk declaration *)
member     = expr "in" domain ;
reach      = place "reaches" place "via" ident ;
predlist   = pred { "," pred } ;
```

**A domain binds the ADDRESS of an entry**: `slots of`, `elems of`,
`descendants of`, `ancestors of` and `queue` bind an index; the element is then `p[i]`. The
single exception is `mappings of`, which binds the record the `walk` declaration generates.

**Eight domains, closed. Nesting at most two.** `old(place)` is permitted in `ensures` and
nowhere else. There are **no user-defined quantifier domains, no recursion in `spec fn`, no
hand-written lemmas**. Whoever needs more needs Verus or F\*. The one exception, and it is
NOT a lemma: `by induction over <domain>` **names** the scheme the compiler generated from
the `table` declaration.

**Attributes and Lean.** A predicate is an expression of type `bool` — the line between `pred`
and `expr` is a line of the **surface** (what may stand in a contract), not of the meaning:

| spelling | reading | Lean |
|---|---|---|
| `forall k in slots of T : p`, `elems of` | the binder has type `index into T`; the body runs over `0 ..< count`; **the guards of `T` are in Λ** — a quantifier reads the table | `Expr.forallSlots t body hL` |
| `exists k in slots of T : p` | | `Expr.existsSlots t body hL` |

`exists` and `forall` are boolean expressions in bodies as well as predicates in contracts:
they can initialize an inferred or explicit `bool` binding, be returned, passed to a boolean
parameter, stored in a boolean destination, or combined with boolean operators and guards.
For example, `let b = exists k in slots of T : T.slots[k].v > 10;` uses the same
quantifier elaboration and `Expr.existsSlots` lowering as a contract predicate. Table lookup,
index binding and held-guard requirements remain identical. Unsupported domains are refused.
| `a reaches b via f` | `f` is an `option index into Self` field of `T` (`T001`–`T003`); the chain is followed for at most `count` steps — more steps than slots repeat one | `Expr.reaches t f hf a b hL` |
| `descendants of s`, `ancestors of s`, `chain(a, b) in T` | SUGAR: `forall k in slots of T : (s reaches k via child) => …` and the mirror with `parent`; `chain` names its field at the site | `forallSlots` + `reaches` |
| `queue T`, `fields of T` | SUGAR over `slots of` and over the record's fields | `forallSlots` |
| `threads` | the domain of the scheduler table | `forallSlots` over the declared `Threads` table |
| `mappings of root` | the leaves of a `walk` (§9): a nested `traverse` per level, which is a nested `forallSlots` | `forallSlots` per level (SUGAR, «SG-16») |
| `Held(L)`, `Held(L, shared)` | **`Res.held L ∈ Λ`** — not a value, a fact about the derivation; `shared` is a second witness kind of the same lock (a `locks shared` block adds it) | the index `Λ` of every `Expr`/`Stmt`; theorem `slot_hat_waechter` |
| `p => q` | `!p \|\| q` | `Expr.or (Expr.not p) q` |
| `e in domain` | `exists k in domain : k == e` | SUGAR |

> **The price is unquantified and probably the largest of the whole design:** there is no
> emergency exit. If a kernel property falls outside the eight domains, it is **not
> formulable** — not "expensive" but **not at all**. It is not a gap of the theorem: a property that cannot be written is not a clause, and
> the theorem is about clauses.

---

## 6. Functions and contracts — E4

```ebnf
fndecl   = [ "pub" ] [ "library" ] [ "spec" | "const" | "impl" | "divergent" ]
           "fn" ident [ "[" gparams "]" ] "(" [ params ] ")" [ "->" typeexpr ] [ "or" ident ]
           (* «C3a»: `or <reason>` -- the error channel, and it stands in the SIGNATURE. *)
           [ "payload" path ]
           (* «E2» (§7.1): only on a `library fn` (`P043` without it) -- the payload
              type, a table (a tree table is a table), held against the declared
              tables (`N060`). It stands behind the signature because it extends
              the call shape, not the contract. *)
           [ "refines"   path ]
           (* «P6a»: only at an `impl fn`; the path names a declared `spec fn` (`M130`/`M131`). *)
           [ "requires"  predlist ]
           [ "ensures"   predlist ]
           (* `requires`/`ensures` are accepted only where the checker proves
              them; a condition it cannot prove is a run-time check, `checks` below or
              `checkstmt` (§7). *)
           [ "maintains" identlist ]
           (* «SG-10»: SUGAR. The obligation is DERIVED from `effects`: a function
              that writes a carrier of `invariant I` owes `I` at every `return`, whether it
              names it or not. `maintains I` documents; it can neither add nor lose an
              obligation. *)
           [ "advances"  ident "->" ident ]
           (* «B37»: which step this function takes on a mark with `order`. «SG-14»:
              the mark is in Λ at stage `a`, the body leaves it at stage `b = a + 1`. *)
           [ "retires"   ident "from" space
             ( "falsifier" ident | "unfalsifiable" string ) ]    (* S3 *)
           (* ONE clause with three parts: the mark (the same that `effects` consumes, `O011`),
              the space, and the class of the assumption. «SG-14»: the mark leaves Λ
              and the assumption is NAMED in the term. *)
            [ "effects"   "{" efflist "}" ]
            [ "costs"     "<=" expr "ops" ]
            [ "deadline"  "<=" expr "ops" "arch" ident
              ( "falsifier" ident | "unfalsifiable" string ) ]   (* «SG-22» *)
            [ "decreases" expr ]                                 (* «K5.4» *)
           [ "by"        inductlist ]
           [ "section" string ] [ "arch" ident ] [ buildgate ]
           { "checks" pred "else" path }
           (* A run-time checked precondition, the last clauses before the body:
              `if !pred { return path; }` at the start of the body; the caller owes nothing. *)
           ( endblock | "=" pred ";" | ";" ) ;
           (* «SG-5»: the body of a `fn` is an `endblock` -- a block that does NOT fall
              off. A function with a return type ends in `return e;`, one without in `return;`
              or falls to the closing `}` which is SUGAR for `return;`. `"=" pred` only for
              `spec fn`. «E2» (§7.1): a `library fn` takes the `endblock` and nothing else
              (`P044`) -- it IS safe Gabbro, not a foreign promise. *)
gparams  = gparam { "," gparam } ;
gparam   = ident [ ":" ident { "+" ident } ]
         | ident ":" "const" typeexpr
         | ident ":" intword                         (* shorthand, e.g. `N: u64` *)
         | ident ":" fnptr ;
gcall    = path "::" "[" garglist "]" "(" [ arglist ] ")" ;
garglist = garg { "," garg } ;
garg     = typeexpr | constexpr | path | fnlit ;
fnlit    = "fn" "(" [ params ] ")" [ "->" typeexpr ] fncontract endblock ;
inductlist = induct { "," induct } ;
induct     = "induction" "over" domain ;      (* names the SCHEME -- no lemma, no proof step *)
efflist  = eff { "," eff } ;
eff      = "reads" place | "writes" place | "locks" [ "shared" ] place | "masks" ident
         | "allocs" ident | "consumes" place | "publishes" place | "diverges"
         | "pure" ;
(* «SG-6» «SG-8»: `writes T` is the WRITE RIGHT on `T` in the body -- an assignment to
   a carrier not named here is not derivable; `consumes m` puts `m` into Λ at the head of the
   body, `allocs m` demands `m` in Λ at every `return`, and `return` demands multiset EQUALITY
   between Λ and the `allocs` list: linear, not affine. *)
```

Effect places may name a table in another module as `reads b::T.slots` or
`writes b::T.slots`, with any number of `::` path segments before `.slots`.
The path resolves in the function's module to the same table carrier as an
unqualified `T.slots` inside the table's module. A caller of a writer must claim
that table in its own `effects`; qualification grants no write right by itself.
A write claim naming an unknown table path is refused. A `pub` function naming a table
in its head still requires that table to be `pub` (the closed export hull, N038).

Duplicate resolved function names are refused (`function declared twice: NAME`),
as is a function name equal to a tagged case (`function and case share a name: NAME`). There is
one meaning for a call name; constructor expansion cannot hide a function declaration.

An entry that needs a fact about initialized storage declares it in `requires`.
The checker checks the declared precondition of the entry and of every configured
start against the initial storage and the arguments it puts in the image.
Function bodies are checked under their declared preconditions.

**Generic functions (Lean frontend, check model A).** For example:

```gabbro
fn identity[T](x: T) -> T { let copy: T = x; return copy; }
fn byte_use(x: u8) -> u8 {
    let value = identity::[u8](x);
    return value;
}
fn limit[N: u64]() -> u64 { return N; }
fn apply_all[g: fn(u32 in 0 .. 1000) -> u32 effects {} costs <= 8 ops]() {
    let doubled = g(7);
}
fn use_callback() {
    apply_all::[fn(x: u32 in 0 .. 1000) -> u32 effects {} costs <= 3 ops {
        return x * 2;
    }]();
}
```

Calls supply all translation-time arguments explicitly; generic functions do not infer them from
ordinary call arguments. Constants also accept `N: const u64` and declared integer ranges. Each constant
argument passes the existing bounded evaluator. Parameter types, result types, local annotations,
contracts, effects and complete bodies are substituted before the library expansion in `elabU`.
The resulting functions and direct calls use only the ordinary G export and lowering rules. Every
instance retains its own declared contracts; no contract is derived or bypassed.

Instances are collected transitively, repeated keys are shared, templates are removed, and generated
names are deterministic with a declaration-collision check. A structural source budget refuses an
expanding instance set rather than truncating it. Changing arguments along a recursive cycle is refused;
recursion at the same instance does not create another copy.

Static function arguments are ordinary global function paths or function literals. A literal has its
own parameter and local scopes and captures nothing from the enclosing function. A free name that is
not a global item is refused as `function-literal-capture: <name>`. State must be passed explicitly.
Identical literal syntax shares a deterministic, collision-checked top-level function. After parametric
module instantiation and name resolution, generic functions are instantiated and their calls rewritten.
The shared declaration pass expands spec calls in ordinary functions and pending literal bodies;
literals become ordinary named functions only after that pass.
Generic calls inside literal bodies participate in the same finite instance closure.

Inside an instance, `g(...)` becomes a direct call to its concrete argument. The generated function
takes no runtime callback parameter. Before export succeeds, each argument passes the canonical
`SigPasst` decision against the declared `fnptr` type, including parameter/result types, reason channels,
write permissions and locks. A mismatch is refused as `static-function-signature-mismatch: <name>`.
The actual function's contracts still govern every direct call. The Lean frontend also checks
nontrivial interface contracts with C06's shared conjunct-inclusion gate: the interface precondition
includes the actual function's precondition, and the actual postcondition includes the interface
postcondition. A failed inclusion uses the same mismatch refusal; specialization cannot bypass it.

Generic prototypes, generic predicate/assembly bodies and generic translators are
refused. Successful expansion still requires the ordinary export and lowering checks.

**Spec bounds (Lean frontend, check model A).** `fn use[T: Shape + Other](x: T)` requires
one implementation of each named unary spec for the concrete type argument. Bounds use the linked
spec registry and its alias normalization. An unknown group is refused as
`generic.bound.unknown: <spec>`, a non-unary group as `generic.bound.arity: <spec>`, and an absent
implementation as `generic.bound.implementation.missing: <spec>`. Unused bounds are checked too;
conformance remains the unified spec rule in §6.1.

Before instantiation, type-parameter values may be passed, bound, returned and supplied to their
written bounds' functions. Inferred lets, array elements and spec/generic call results retain their
abstract type. Arithmetic, comparison, field access, concrete coercion and reflection are refused
by name (`generic.parametricity.arithmetic`, `.comparison`, `.field`, `.binding`, etc.). A call
through an unwritten bound, including a bound required by a forwarded generic call, is refused as
`generic.parametricity.bound: <spec>`. This check also covers unreachable templates; choosing a
numeric type argument does not enable arithmetic on `T`.

```gabbro
fn area_of[T: Shape](x: T) -> u64
    effects { Shape[T] } costs <= 60 ops
{ let copy = x; return Shape::area(copy); }

let a = area_of::[index into Circles](c);
```

After substitution, `Shape::area(copy)` resolves to the ordinary direct call of the selected impl;
`effects { Shape[T] }` resolves through the same instance-effect expansion as other spec uses.
The concrete implementation's actual signature and contracts still govern ordinary G admission.
Explicit `Shape::area::[T](copy)` uses the same application representation and resolution path.
The exact source form is
`return add i in 0 ..< N : Shape::area(xs[i]);`. Before generic instantiation, the front end
expands this return into a mutable integer accumulator and an existing
`traverse i over elems of xs by unvisited` whose body binds the `area` call result and adds it.
The range must start at zero, its upper bound must equal the indexed array's declared length,
and the function must declare an integer result. Symbolic constant parameters are supported:
`[T; N]` and `0 ..< N` agree before substitution. Other range folds are refused by name;
table-domain folds retain their existing rules. The ordinary overflow, call-contract, effect
and cost obligations still apply to the generated statements.


A named effect group is a module item, written
`effects Update { reads Current, writes Current.slots };`. A signature can
then use `effects { Update }` or `effects { cache::Update }` from another
module. The group may list reads and writes of declared carriers. Its
members resolve in the declaring module and replace each occurrence in order
before ordinary effect checking. A parameter that would hide a group carrier
is refused. Exporting the group uses the ordinary `pub` visibility rules for
each named carrier.

**`effects` is NOT fail-open.** A function **without** `effects` over a body
derives it (the derived hull is checked exactly like a written
line); whoever touches nothing derives `effects { pure }`. Where the derivation
settles nothing, the omission is
a compile error with the reason (`E001`, `N305`).

**`decreases <expr>` — the descent measure of the RECURSION** («K5.4»): `costs` at a
recursive function is the promise of **one** pass, and the depth stands in the measure.
`K008`/`K009` check the necessary condition; **THAT it falls stays the prover's** — in the core
that is the outcome `logik (abstieg f)`: the meaning of a call at depth `n` is given `n` levels,
and a recursion that has not bottomed out at depth `n` for any `n` is exactly a measure that did
not fall.

**Attributes and Lean.**

| clause | reading | Lean |
|---|---|---|
| `fn f(params) -> T or R` | the **signature** `S`: parameter types, return type, `n` grounds, write rights, consumed and produced marks (with stages) | `Signatur`, `D.sigNr`, `D.sig f`, `vertragVon D f` |
| `requires p` | at every call of `f`, `p` holds — or the outcome is **`logik (vorbedingung f)`** | `Programm.requires f`; `rufAt` |
| `ensures p` | at every `return` of `f`, `p` holds over `result`, `old(…)` and the parameters — or **`logik (nachbedingung f)`** | `Programm.ensures f` in `ErgCtx`, `eval σ₀` with the entry world for `old` |
| `refines g` | `ensures` of `g` ⊆ `ensures` of `f` — a conjunction, not a second channel; a violation is `nachbedingung` | `Programm.ensures` (SUGAR) |
| `maintains I` | SUGAR (see the production) — the owed invariants are `schuldet f i` | `schuldet`, `rufAt` → `logik (invariante i)` |
| `advances a -> b` | the body's Λ starts with `marke m a` and the `advances` statement moves it (§7) | `Stmt.advances`, `Res.marke` |
| `retires m from s …` | the body consumes `m`; the assumption is named | `Stmt.retires m s h a` |
| `effects { writes T, consumes m, allocs m' }` | the contract `V` of the body | `Vertrag`, `RufPasst`, `Λ` |
| `costs <= n ops` | a **budget in the logic**: statically computed ops held against the declaration — §18 («SG-22») | `Budget.lean` `runOps_within` / `per_pass_respected` (no axioms); `held <=` and `bounded` are the same budget under the lock and loop names (`held_respected`, `bounded_respected`); the deadline mapping is `fristAlsAnnahme` |
| `deadline <= n ops arch X falsifier p` | **by when in cycles on `X`** — a hardware outcome, not a second budget | `Hardware.fortschritt a` (the named `progress`-class assumption with its probe); §18 («SG-22») |
| `decreases e` | the recursion depth is a parameter of the meaning | `rufAt (fuel)` → `logik (abstieg f)` |
| `by induction over d` | names the scheme; no term | none |
| `spec fn … = pred` | a typed predicate helper, checked before substitution (below) | SUGAR |
| `const fn` | a translation-time number: a literal at every use | `Expr.lit` (SUGAR) |
| `extern fn` | no form: same-address-space foreign code does not exist; in-image bindings are ordinary Gabbro functions; foreign code runs only outside the address space through a channel to a pinned catalogue row (see §14); the spelling is refused | `D.Ax` with `aparams`/`aerg`/`aschreibt`; `Stmt.axiomCall`, `Block.bindAxiom` («SG-18») |
| `-> never`, `divergent fn` | no `return` derivable; the only exits are `leave`/`next` of an enclosing loop or a `return R::F` | `Ty.never`, theorem `never_leer` |
| `requires Held(L), …` | **the lock set is part of the contract**: the `Held` list of a signature names EXACTLY the locks held at every call — `∀ L, Held(L) ∈ Λ ↔ L ∈ haelt(S)` («SG-20»). Only so can a `locks` inside the callee stand above *everything* held (`H006` across call boundaries); a helper used under two lock sets is two signatures; **at a call every `Held(L)` of the callee stands in the caller's Λ** (`N587`: an enclosing `locks L` or the caller's own `Held(L)`, never an `effects` line) | `Signatur.haelt`, `RufPasst.hh`, `Signatur.anfang`, `Vertrag.ende` |
| a **call** `f(a, b);` | the callee's `writes` ⊆ the caller's, its `consumes` ⊆ Λ, its `Held` = the held set, and a callee with `or R` is callable only through `let … else` | `Stmt.call f args hp hr` with `hp : RufPasst`, `hr : gruende = 0`; theorem `ruf_hat_alles` |
| an **indirect call** `p(a, b);` | the same, against the signature at the **type** of `p` («SG-8») | `Stmt.callInd`, `Block.bindCallInd`; theorem `zeigerruf_hat_alles` |

For example, `spec fn small(x : u32 in 0 .. 100) -> bool = x < 10;` checks each use against
that parameter type before inlining. Integer argument intervals must be contained in the declared
range and Boolean parameters require Boolean arguments. Record, array, string and floating-point
parameters accept named values and record field paths whose elaborated type equals the declared
type. A record parameter accepts its nominal constructor, including Boolean, integer, string,
array and record literals as fields. Record fields and array elements can also read locals of the
exact declared type at any nesting depth. Each array retains its declared length and element
type, and each record retains its nominal schema. The checker visits all fields and elements
before substitution. An array literal passed directly to a predicate takes its declared element
type and length from the parameter, including an empty literal at length zero.
A string literal also fits a string parameter whose declared bound equals its UTF-8 byte
length. Concatenating supported string arguments adds their byte bounds before the parameter
type is checked. An arity mismatch or unresolved argument type refuses. An argument with range `0 .. 9`
fits the example parameter, while an argument with range `0 .. 101` exceeds its declared type.
`Folds/SpecArguments.lean` checks in the caller's scope, including quantifier domains. An argument
whose names overlap a binder of the predicate is refused as `spec …: argument … names a binder of
the predicate`, including binders within the argument; `Folds/Substitution.lean` does not inline
that call. Expansion exhaustion refuses too. No binder capture is silently accepted.

**Adapters `fn … from f` — static reuse without objects.**
No new word (`from` is contextual), no new model form: an adapter desugars to an ordinary
function whose body calls `f` with the mapped arguments, before elaboration.

```ebnf
adaptfn    = [ "pub" ] "fn" ident "(" [ adaptparams ] ")" [ "->" typeexpr ] [ "or" ident ]
             "from" path
             [ "=>" ident [ "else" "(" ident ")" endblock ] ]
             [ "requires" predlist ] [ "ensures" predlist ]
             [ "effects" "{" efflist "}" ] [ "costs" "<=" expr "ops" ]
             [ "[" { stmt } "]" ]                                    (* prelude, runs before the call *)
             ( endblock | ";" ) ;
adaptparams = adaptparam { "," adaptparam } ;
adaptparam  = ".." | "-" ident | ident ":" typeexpr ;
```

```gabbro
fn scaled_area(.., -scale, factor: u8 in 1 .. 16) -> u64
    from area => a
    ensures result >= 1 effects { reads Circles } costs <= 60 ops
    [ let scale = factor * 2; ]
{ return a + 1; }

fn area_x4(.., -scale) -> u64 from area [ let scale = 4; ];      (* `;`: returns `f`'s result as it is *)
```

- `..` (at most once) splices every parameter of `f` in `f`'s order; `-x` drops the
  parameter `f` has; `x: T` adds a new one. No name stands twice after expansion.
- The prelude binds every dropped parameter with `let`, exactly once on every path; it may
  `return` early (the return type and channel are `g`'s).
- `f` is a black box: `g` sees `f`'s signature and contract, never its body.
- Same `or R` on both sides: the error propagates (`?` shape); otherwise `else (e) endblock`
  is required, and different reasons keep the written `else` (no implicit mapping).
- The short body `;` only when `g`'s result type equals `f`'s.
- `requires`/`ensures` are written, never derived. `effects`/`costs` may be omitted: they are
  the computed sum of prelude, `f` and body.
- Refused: `f` is `divergent`, a `spec`, the adapter itself, or called in its own prelude;
  `-x` for a parameter `f` has not; `..` twice; a doubled name; a prelude that leaves a
  dropped parameter unbound; a short body over a different result type; a changed channel
  without `else`.
- *Lean:* `SItemTief.adaptT`, expanded by `Uebersetze.entfalteAdapt` to `fnT` in `elabU`;
  machine G never sees the form.

**`breaking`** names the region in which an invariant rests:

```ebnf
breakstmt = "breaking" identlist block ;
```

It must be restored at the end of the enclosing body; the region is **visible instead of
hidden**. *Lean:* `Stmt.breaking i body` — the name stands in the term (`D013`), and the
restoration is demanded at `return` like without `breaking` (`schuldet`): a `breaking` cannot
lose an obligation, it can only say where one rests.

---

### 6.1 Spec groups and implementations (check model A)

A spec group names an interface over a nonempty tuple of types and optional effect parameters.
It is distinct from the predicate helper `spec fn`: the token after `spec` or `impl` selects
between a group name and the existing `fn` modifier form.

```ebnf
item       += specdecl | impldecl ;
specdecl    = [ "pub" ] "spec" ident "[" ident { "," ident } [ ";" effparams ] "]"
              "{" { specfn } "}" ;
effparams   = "effects" ident { "," ident } ;
specfn      = "fn" ident "(" [ params ] ")" [ "->" typeexpr ] [ "or" ident ]
              [ "requires" predlist ] [ "ensures" predlist ]
              "effects" "{" efflist "}" "costs" "<=" expr "ops" ";" ;
impldecl    = "impl" ident "[" typelist [ ";" effargs ] "]" "{" { fndecl } "}" ;
effargs     = "effects" "{" efflist "}" { "," "{" efflist "}" } ;
efflist    += ident | ident "[" typelist "]" ;
call       += path "::" ident [ "::[" typelist "]" ] "(" [ arglist ] ")" ;
```

Here `typelist` is nonempty. An effect list may be empty. An identifier in the effect list
of a spec function denotes its declared effect parameter; `Shape[T]` denotes the effects
of the corresponding instance. Type and effect arguments are substituted before checking.

```gabbro
spec Shape[T; effects E] {
    fn area(s: T) -> u64 ensures result >= 1 effects { E } costs <= 50 ops;
}
impl Shape[index into Circles; effects { reads Circles }] {
    fn area(s: index into Circles) -> u64
        ensures result >= 1 effects { reads Circles } costs <= 20 ops
    { return 3 * Circles[s].r * Circles[s].r + 1; }
}
// c: index into Circles
let a = Shape::area(c);
let b = Shape::area::[index into Circles](c);
```

Conformance is decidable (`Parser.Spec.conforms`). After instance substitution, each
implementation precondition conjunct must occur in the spec preconditions, and each spec
postcondition conjunct in the implementation postconditions. Predicate helpers are expanded
as at `refines`; conjunctions are flattened, parentheses are absent from the syntax tree,
and inclusion ignores order and duplicate conjuncts. Implementation parameter names are
renamed to the corresponding spec parameters for comparison. Parameter types, result type
and reason channel must agree. Implementation effects are a subset of the substituted
spec effects, and its explicit constant-evaluable cost bound is no greater than the spec's.

A spec function may contain no `Held(L)`. Every declared function must have one implementation
body, with no additional functions or other items. There is at most one implementation for
each spec and type tuple, independently of its effect arguments; aliases are transparent.
Missing implementations, stronger preconditions, weaker postconditions, greater effects or
costs, duplicate implementations and every other conformance failure are named refusals
(`spec.function.missing`, `spec.requires`, `spec.ensures`, `spec.effects`, `spec.cost`,
`spec.implementation.duplicate`, respectively). There are no default bodies or overlapping
implementations.

The front end infers the type tuple from typed arguments or uses the explicit tuple, then
rewrites the call to the unique implementation's ordinary direct function. If an argument
does not determine a type parameter, an explicit tuple is required (`spec.call.type.required`).
The implementation's own signature and contracts are retained and checked by the ordinary
elaborator. No dynamic dispatch or new G constructor is introduced; `Akzeptiert` is unchanged.
The instantiation order is parametric modules, generic functions, spec calls, then function
literals.

The output-form theorem is `Spec.expand_ordinary`. Calls hidden in uninterpreted loop headers
are refused as `spec.call.raw.header` until their ordinary header elaborator supports expansion.

## 7. Statements

```ebnf
block      = "{" { stmt } "}" ;
endblock   = "{" { stmt } endstmt "}" ;                          (* «SG-5» *)
endstmt    = "return" [ expr ] ";" | "leave" ident ";" | "next" ident ";" ;
(* NO value on `leave` («SG-25», §18): the first match leaves through a
   variable bound before the loop — `assignVar` plus `leave`, read after the
   loop. The bound still comes from the domain; no cursor or bitmap is
   hand-threaded. *)
(* The block that does NOT fall off. The `else` of a `let … else`, of a `narrow`, of a
   register read and a `format` check ends here: the branch must diverge or return.
   `leave`/`next` only under a loop. A
   `return R::F;` is a `return expr;` whose expression is a ground. *)
stmt       = letstmt | allocstmt | resetstmt | growstmt | freestmt | childstmt | startstmt | assign | stateassign | ifstmt | matchstmt | loopform | breakstmt
           | narrowstmt | lockstmt | observestmt | leavestmt | nextstmt | publishstmt
           | awaitload | exchstmt | advstmt | "return" [ expr ] ";" | exprstmt
           | libcall ";"
           | checkstmt ;
checkstmt  = "check" expr "else" endblock ;   (* a run-time check; the statements
   after it run where expr holds. Sugar over a branch on `!expr` (`Block.check`). *)
leavestmt  = "leave" ident ";" ;
nextstmt   = "next" ident ";" ;
advstmt    = "advances" ident "->" ident ";" ;                   (* «SG-14» *)
(* The step on a phase mark, as a statement in the body that `advances` at the head
   promises. `O004`/`O006` (the body composes to its promise, every branch reaches the same
   stage) become the shape: Λ after the statement carries the mark at the next stage, and
   `return` compares Λ with the head. *)
awaitload  = "let" ident "=" place "awaits" "{" placelist "}" ";" ;
exchstmt   = "let" ident "=" place "exchange" xform
             [ "publishes" ( placelist | "nothing" ) ]
             [ "awaits" "{" placelist "}" ] ";" ;
xform      = "update" "(" ident ")"
             [ "bounded" expr "ops" ] [ "on_exceeded" ident ] block
           | expr "when" pred "returns" ident ;
(* «C4b»: the same two clauses as at `retry` -- a bounded CAS loop, and the writer says the
   bound and the exit. *)
tuplepattern = "(" ( ident | "_" ) "," ( ident | "_" ) { "," ( ident | "_" ) } ")" ;
letstmt    = "let" tuplepattern [ ":" tupletype ] "=" expr ";"
           | "let" [ "mut" ] ident [ ":" typeexpr ] "=" expr ";"
           | "let" ident [ ":" typeexpr ] "=" ( call | place ) "else" "(" ident ")" endblock ;   (* «B14b»; «SG-5»: endblock *)
           | "let" ident [ ":" typeexpr ] "=" call "?" ";" ;   (* reason propagation, below *)
           | "let" [ "mut" ] ident [ ":" typeexpr ] "=" libcall ";" ;
(* Reason propagation `?`: `let x = f(args) ?;`
   (resp. `f(args) ?;`, value discarded) is the explicit `else` form with the re-raise
   spelled out — `let x = f(…) else (e) { match e { F1 => { return R::F1; } … } };` with one
   arm per ground of `R`. Allowed only when the enclosing function carries the SAME `or R`
   as the callee (a type ascription is refused, like at the explicit form); a different
   channel, a missing channel, or a non-call under `?` is refused — the writer then keeps
   the written `else`. No new word, no new model form.
   *Lean:* `SAnw.bindQ`/`callQ`, expanded by `Uebersetze.entfalteFrage` in `elabU`;
   machine G never sees the form. *)
assign     = place ( "=" | "+=" | "-=" | "&=" | "|=" ) expr ";" ;
(* An assignment below a table slot field may combine record projections and
   fixed-array subscripts, as in `T.slots[i].node.children[j] = child;`.
   The checker requires in-range indices, read access to the aggregate and
   write access to the slot field. The assignment stores the rebuilt field
   value with only the selected component replaced. Mutable local and static
   aggregates support the same mixed projections, as in
   `nodes[i].child = child;`. Static updates require the declared write
   authority and cannot update an atomic static by plain assignment. *)
stateassign = "transition" shiftplace ":" ident "->" ident ";" ;   (* «SG-19» *)
(* The transition of a `state` field: `transition T.slots[i].s : Idle -> Busy;` names the
   declared transition -- the SAME construct and the same word as a device `transition`
   (§10), one level down. That the field STANDS on `Idle` is the writer's logic
   (`logik vorzustand`); that `Idle -> Busy` is DECLARED is the shape. `state`
   transitions are written only through this statement, never through `assign`.
   `shiftplace` has no `->` suffix, and the two stage names are
   identifiers, not expressions -- so the arrow is never a pointer suffix. No new word. *)
exprstmt   = call ";" | call "?" ";" ;   (* reason propagation, above *)
(* There is no `call else (reason) endblock` production without a `let` binding,
   for either foreign or indirect calls. The parser requires `;` (or `?;`) here.
   Use `let ignored = foreign(args) else (e) endblock` or the corresponding
   `let ignored = pointer(args) else (e) endblock` when the call returns a value:
   these export to Block/Endblock.bindAxiomElse and bindCallIndElse. Discarding
   an ordinary direct call's result with `call ?;` creates an internal binding
   through the reason desugaring; it does not emit a G statement-else node.
   Stmt.axiomCallElse and Stmt.callIndElse are model forms for the G-to-IR lowerer. *)
ifstmt     = "if" expr block { "else" "if" expr block } [ "else" block ] ;
matchstmt  = "match" expr "{" { matcharm } "}" ;
matcharm   = ( ident [ "(" ident ")" ] | int ) "=>" block ;
(* ONE arm per case, in declaration order: exhaustiveness is the SHAPE of the arm list, not a
   check (`M123`). Over an `option`: `Some(k) => … None => …`, `k : index into T`. Over a
   `reason` with `n` grounds: `n` arms. *)
narrowstmt = "narrow" place "to" ( range | "finite" ) "else" endblock ;   (* «SG-5» *)
(* «F»: `finite` establishes not-NaN-ness. «SG-17»: in the core every float is finite
   by type, so `narrow x to finite` is `narrow x to <its whole range>` -- a range narrowing;
   the form stays for the corpus. *)
(* The Core integer-local form accepts a public local, signed literal bounds and an
   else block containing an explicit return. Success shadows the local with an immutable
   snapshot typed at the intersection of the two ranges. The return sees the original local. *)
allocstmt  = "let" [ "mut" ] ident [ ":" typeexpr ] "=" "alloc" ident "(" expr ")"
             [ "else" block ] ";" ;                             (* «E4», §9.1 *)
(* Monotone allocation: `i` is the next free slot of the named arena, holding the value.
   The `else` runs when the arena is full; it is owed exactly when the static allocation
   count since the last reset may exceed the reservation (`N212`). A bare `alloc` stays an
   ordinary expression -- only a name followed by `(` gives the word its meaning. *)
resetstmt  = "reset" ident [ "at" expr "count" expr ] ";" ;      (* «E4», §9.1; the range form: M-ALLTAG C *)
(* A fresh generation of the named arena: the used counter goes back to zero, and every
   index bound before is stale afterwards (`N211`). `reset = 1;` stays an assignment --
   the head word decides, like at every other keyword statement. *)
growstmt   = "grow" ident "by" expr "else" block ";" ;      (* §9.1 *)
freestmt   = "free" place ";" ;                            (* §9.1 *)
(* Give a slot back: the place is exactly one arena slot (`A[i]`), the name dies
   statically (`N586`: no later read, no second `free`, copies included). No `else` --
   freeing a live slot cannot fail, so the grammar has no branch form to owe. *)
(* Commit-on-demand below the ceiling: `n` further slots of the named arena become
   readable and writable, or the `else` runs (OOM below the ceiling). The `else` always
   stands -- the grammar has no branchless form, so a missing `else` is `P001` at the
   reader, not a checker question. The amount is any expression at the reader and must
    be a translation-time constant at the checker (`N426`). `grow = 1;` stays
   an assignment -- the head word decides, like at `reset` above. *)
childstmt  = "child" block ;                                    (* §12.1 *)
startstmt  = ident "{" path { "," path } [ "," ] "}" ";" ;      (* §11; `ident` spelled `start`, read by text, not a vocabulary word *)
(* The hosted thread start: the listed roots are the declared-concurrent bodies the program starts
   (`concurrentdecl`, §11). `start` is no keyword (no such word in the `wortschatz` table): only the identifier
   `start` directly followed by `{` is this statement, so `start = 1;`, `start(x);` and `start f;`
   keep their ordinary readings and refusals. The Lean reader is `SAnw.start`. *)
(* The clone-child path (K-1): the block that runs on the handed stack of a `syscall`
   gate with a `stack` clause. It never returns into the caller's frame -- no `return`
   inside (`N448`), no `leave`/`next` past the region, and no fall-through past the
   block (every path ends in a `-> never` gate call or a never-exiting loop, `N449`) --
   behind a DOMINATING call of a gate claiming a stack, one call per region (`N450`).
   The child is its own thread: never started inside
   `locks`/`observes`/`breaking` or under `requires Held` (`N456`), and every carrier
   its path touches that anyone writes is guarded, atomic or per-core (`N457`).
   `child = 1;` stays an assignment, like at
   `reset` above. The model side is the thread machine of the goal theorem (a `child` is a
   `kind` step). No new word: `child` is the `tree` word (§9, `edge`). *)
```

**`start { f, g };` — the hosted thread start.** `start` is no word of the table in §1,
and the reader decides by the head alone -- only `start` followed by `{`
is the statement, `start = 1;` stays an assignment. The shape is the `concurrent` list
(`"start" "{" path { "," path } [ "," ] "}" ";"`). The named roots run as threads of their
own and are JOINED before the starter proceeds; no detached form exists. The rules:

* **A root may be a member as well.** Boot starts every `concurrent` member, `entry` root and `boot`
  dispatch; a root the statement names too runs a second time: two instances of one routine are a
  pool, held to `N462` like every started root (`concurrent { A, B };` beside `start { A, B };`
  is clean when `A` and `B` are pool-safe).
* **A root is a thread root:** an `impl fn` with a body, no parameters, no result, no
  signature-held lock (`N458`); a root named twice is a pool and is admitted exactly when it
  is pool-safe (`N462`), as the model judges every run-time root.
* **The starter holds nothing across the join:** no `start` inside `locks`/`observes`/
  `breaking` or under `requires Held` (`N461`). A root taking a lock its starter holds would
  wait for the starter, which waits for the root.
* **A started root is pool-safe:** it stands in no declared pair, so every carrier it (or
  anything it calls) touches that anyone writes is guarded, atomic or per-core (`N462`).
* **The roots are the starter's calls:** call-graph edges, so their effects meet the
  starter's `effects` (`E008`), and the statement costs the sum of the roots' declared
  costs plus two per root (create and join) -- the sum, since nothing promises each root
  a core.

**Guard narrowing.** In the reader, the then block gets the guard, the else block or
`else if` chain its negation, and the continuation gets the negation if the then block
always ends (`return`, `leave`, `next` on every path).

`Kontext/GuardNarrowing.lean` intersects the declared inclusive range of an immutable
plain-number local or parameter with comparison bounds. `<`, `<=`, `>`, `>=`, equality's true
path and inequality's false path can bound it. Excluding a literal or named constant at an
endpoint shrinks the other path too: after `if k == 0 { return 0; }`, `0 .. 159` becomes `1 .. 159`;
under `k != 159` it becomes `0 .. 158`. An interior exclusion gives no interval bound.
Negation reverses polarity; true `&&` and false `||` intersect facts. Empty or unchanged
intersections add nothing. Statics, fields, slots, registers, floats, options, index-kind
bindings and unresolved local ranges are excluded.

`GuardRelation.lean` bounds a used difference of two distinct immutable number names from their
comparison, with the same branch and continuation scope. `a >= b` makes `a - b` nonnegative;
`a > b` makes `a - b - 1` nonnegative; `i < n` bounds `n - i - 1`. Exact integer difference and
both operand ranges supply the interval. A fresh binding computes it once at entry; rewrites
stop before a possible rebinding of either operand or the generated name. Mutable operands
and unresolved ranges are excluded.
Full-range `u64` operands use the same total `eng` form and the verified multiword
lowering for the signed 65-bit intermediate.

`GuardMutable.lean` permits unary facts for mutable number locals via an immutable snapshot at
entry to the then block or a plain else block. Only straight-line reads before a possible
assignment/rebinding use it. The right-hand side of the first plain assignment can use the
snapshot, but its target and later reads use the declared mutable binding. Nested blocks,
loops and unhandled statements are barriers. No outer mutable facts enter an `else if` chain
or the continuation, even after a returning then block.

Each inserted fact uses a total narrowing binding (`USide.eng`): the checked guard and unchanged
value make its fallback unreachable. Its range test counts in costs, with no extra return
path or `ensures` duty. Other cases still need explicit `narrow … else`.

With that compiler switch, `Records/Narrowing.lean` expands an explicit narrow of a
local record field chain into a field snapshot and the existing local `narrow`.
Successful reads, including the block's ending, use the snapshot until a possible
mutation or rebinding of the root; unknown statements are barriers. Failure arms keep
the original record. The first write's value can still use the snapshot, including through
ordinary compound-assignment expansion; its target and later reads retain the original record.
This adds no G constructor or acceptance rule.

`return f(args);` inside a branch or match arm is lifted to a binding and a return of its result;
a final top-level call remains direct. Record-field arguments such as `return nxt(r.node, r.pos);`
work for parameters and local records. Argument/return types and effects remain checked, and
hoisting preserves evaluation order.

In ordinary functions, `match e { 1 => { … } 'A' => { … } CODE => { … } _ => { … } }`
on an integer is sugar for ordered integer-equality `if`/`else if` tests and a final `else`.
Patterns are integer literals (including character literals) or named integer constants;
the final binder-free wildcard is mandatory, with no range-enumeration exhaustiveness rule.
Duplicate values, including equal character/number/constant spellings, and pattern binders
are refused. A name shared by a number constant and a tagged case is ambiguous and refused.
The scrutinee is evaluated once: a known local or parameter is reused, and every other
expression is bound to a fresh source-inexpressible local before testing. Named tagged cases
keep the existing tagged path; an all-wildcard list cannot identify a numeric match and stays
refused. This adds no G form.

**Tagged, option and reason `match` is exhaustive.** In ordinary functions, a tagged match may end in one binder-free
`_ => { … }` arm after at least one named arm. The named cases must identify one unique
tagged type; the wildcard expands to its remaining cases in declaration order, discarding
their payloads. A lone, repeated, non-final or binding wildcard stays refused, as do
wildcards in option and reason matches. A tagged payload declared as `option index into T` keeps
that type in its arm: a nested `Some(i)`/`None` match checks `i` against the table count.
**Error propagation** is `let … else (e) { … }`: no hidden control flow, and the
`else` branch is an `endblock` — it cannot fall off, so the binding after it always has a value.

**Attributes and Lean.** The **resource context** Λ («SG-6») of a position is the multiset of
`Held(L)` witnesses and linear marks (with stage) in hand — not written, derived from the
enclosing `locks` blocks and the statements before the position:

```
Λ at the head of a body       = the `Held(L)` of the signature + the marks it consumes, at their stage
Λ after `f(…);`               = Λ − consumes(f) + allocs(f)
Λ inside `locks L { … }`      = Λ + Held(L)                       (the witness is not consumable)
Λ after `advances a -> b;`    = Λ − marke(m, a) + marke(m, b)
Λ after `retires`             = Λ − marke(m, s)
Λ at `return`                 ≡ the `Held` of the signature + the marks it allocs  (multiset EQUALITY)
```

| statement | attribute | outcome where one fails at run time | Lean |
|---|---|---|---|
| `x = e;` (local) | `e` has the type of `x` | — | `Stmt.assignVar` |
| `T.slots[i].f = e;` | `i : index into T`; guards of `T` in Λ; **`writes T` in the contract** | — | `Stmt.assignSlot t f i e hw hL`; theorem `zuweisung_hat_recht` |
| `p->f = e;` | the same, and `p : ptr<…, rw>` | — | `Stmt.assignThru` |
| `G = e;` (static) | guards of `G` in Λ; `writes G` | — | `Stmt.assignGlob` |
| `transition T.slots[i].s : A -> B;` | `A -> B` declared at `state`; `B` in the field's range; `writes T`; guards | **`logik vorzustand`** if the field is not on `A` | `Stmt.shift`; theorem `uebergang_erklaert` |
| `x += e;` etc. | SUGAR for `x = x + e;` | — | `Expr.add` |
| `let x = e;` | binds; `mut` is a surface flag | — | `Block.bind e rest` |
| `let x = f(…);` | as a call; `f` has a return type and no `or` | — | `Block.bindCall` |
| `let x = p(…);` | indirect, against the type of `p` | — | `Block.bindCallInd` |
| `let x = f(…) else (e) endblock;` | `f` has `or R`; `e : reason R` in the `else`; the `else` does not fall off | — | `Block.bindCallElse f args he hp hr err rest` |
| `let x? = ax(…);` / `let x? = ax(…) else (e) endblock;` | foreign call with an optional result; success binds `x` only when the declared result exists; the `else` handles the declared reason channel | — | `Block.bindAxiomOpt` / `Block.bindAxiomOptElse` (connected elaboration) |
| `let x = axiom(…);` | the axiom's `writes` ⊆ the contract's | **`hardware (annahme a)`** if the answer is outside the declared type (every type has a decoding: a sum is `marke + cases * last` (`cases` the number of cases), a float its binary64 bits, a pointer an address the loaded image names; `einpassen_voll`); a declared type WITHOUT a value (`-> never`, an empty range) admits no answer: the call does not return, named `HaltArt.nieZurueck` | `Block.bindAxiom` |
| `let x = R;` (register) | `R` has a readable class (§10); the value is held against the type AND against the register's declared promise (`requires` without `else`) | **`hardware (register r)`** if outside the type; **`hardware (geraet r)`** if the promise fails — the device assumption, named at the register | `Block.regRead r hk rest`, `D.rzusage`; theorem `register_lesbar` |
| `let x = R else (e) endblock;` | `R` carries `requires … else` (§10): the promise is checked on the binding | — (the `else` runs) | `Block.regReadElse` |
| `let x = A awaits { p, q };` | `{ p, q }` is **exactly** the payload declared at `A` («SG-13») | **`hardware (sichtbarkeit A10)`** if the machine does not deliver the publication — the memory model, as an outcome | `Block.awaits g payload hp hL rest`, `Orakel.sichtbar`; theorem `awaits_paart` |
| `let x = A exchange update(v) { … } …;` | read, compute, write as **one** statement; `bounded`/`on_exceeded` as at `retry` | — | `Block.exchange g neu hw hL rest` |
| `A = e publishes { p, q };` | the declared payload; `writes A` | — | `Stmt.publish`; theorem `publish_paart` |
| `if c blk else blk` | | — | `Stmt.ite` |
| `match e { arms }` | one arm per case (see production) | — | `Stmt.onTag`, `Stmt.onOption`, `Stmt.onWhy`; `Arms`, `GrundArms` |
| `narrow x to lo .. hi else endblock` | the `else` does not fall off; after it `x : lo .. hi` | — | `Block.narrow e lo hi sonst rest` |
| `let i = alloc A (v) else blk` | `i : index into A` of the current generation; `v` has the element type; `writes A`; the `else` is owed past the reservation (`N212`) | — (the `else` runs when the arena is full) | **SUGAR**: `Block.arenaAlloc` = `Block.narrow` on the `used` counter + `Stmt.assignSlot` + `Stmt.assignGlob`; theorems `arenaAlloc_unter_schranke`/`_an_schranke`, bridge `arenaAlloc_gdw_modell` to `Arena.alloc`. *The generation stays checker state (`N211`)* |
| `reset A;` | `A` is a declared arena; `writes A` | — | **SUGAR**: `Stmt.arenaReset` = `Stmt.assignGlob zaehl 0`; theorem `arenaReset_stand`. The model function `Arena.reset` keeps the generation half: every older index is stale by typing |
| `narrow x to finite` / a float range | | — | `Block.floatNarrow` |
| `let y = a op b;` on floats, `let y = 1.5 rounded;`, `let y = f64(n);` | the result **range is declared** (by the type of `y`); the machine computes | **`logik bereich`** if the result is outside or not finite — the program's own logic under the kernel IEEE model, which the user proves never happens | `Block.float`, `gleitLit`, `gleitVon` («SG-17») |
| `f(…);` | see §6 | `logik (vorbedingung f)` … from the callee | `Stmt.call`, `Stmt.callInd` |
| `axiom(…);` | | `hardware (annahme a)` | `Stmt.axiomCall` |
| `R = e;` (register) | `R` has a writable class (§10) | — (the device is outside the world) | `Stmt.regWrite`; theorem `register_schreibbar` |
| `transition t { R.b : 0 -> 1 }` | `R` writable, its declared mirror `m` readable; one read of `m`, one write of `R` with the bits under the mask replaced | — | `Stmt.transition r hk m hm hl maske bits`; theorem `transition_hat_spiegel` |
| `T.slots[i].f = e` on `n` bytes | a byte-carrier write of `n` bytes at `i`, `hi(i) + n ≤ count`, `writes T`, guards | — | `Stmt.putBytes` |
| `locks L blk`, `observes D blk` | §11 | — | `Stmt.locks L hr body` |
| `breaking I blk` | §6 | — | `Stmt.breaking` |
| `advances a -> b;` | the mark is at `a` in Λ, `b = a+1 < stages` | — | `Stmt.advances m a h hs`; theorem `stufe_steigt` |
| `retires` (at the head, §6) | the mark at stage `s` in Λ | — | `Stmt.retires m s h a` |
| `return e;` | `e` has the return type; **Λ ≡ allocs** | `logik (nachbedingung f)`, `logik (invariante i)` at the call | `Stmt.ret`, `Endblock.ret`; theorem `rueckgabe_bilanziert` |
| `return R::F;` | the function has `or R` | — | `Stmt.retWhy`, `Endblock.retWhy` |
| `leave l;`, `next l;` | inside a loop (`l = true`) | — | `Stmt.leave`, `Stmt.next` |
| a `format` field's `where`, a `requires` at a read | the condition, or the named `else` (§9) | — | `Block.check c sonst rest` |

*Lean:* `Stmt`, `Block` (falls off: outcome `ok`), `Endblock` (does not: outcome `EndAusgang`
has no `ok`), `Arms`, `GrundArms` — `Syntax.lean` §4. **Theorem `exec_rahmen`** (`Satz.lean`
§3): a body under contract `V` writes only what `V` names — for every program, every depth,
every world; the only premise is that the hardware keeps ITS `effects` (H1). The proof is a
structural induction over **all** of `Stmt`/`Block`/`Endblock`/`Arms`/`GrundArms`, each
constructor a case.

### Statement calls with a reason handler

```ebnf
statement += path "(" [ arguments ] ")" [ "?" | "else" [ "(" ident ")" ] block ] ";" ;
statement += "(" expr ")" "(" [ arguments ] ")" "else" [ "(" ident ")" ] block ";" ;
```

`f(args) else { ... };` handles failure of a fallible foreign call and discards
its normal answer. `else (reason) { ... };` additionally names the reason inside
the handler, using the same reason binding as `let ... else (reason) { ... }`.
The handler must end with a return or another valid block exit. Success continues
with the original local scope; the discarded answer introduces no local.
A user function or an infallible foreign callee with a statement handler is
refused by the named `call else needs an axiom callee` or
`call else needs a fallible axiom callee` elaboration error, respectively.
The existing foreign result-type and contract admission rules still apply.

For a function pointer, `p(args) else { ... };` and
`(p)(args) else (reason) { ... };` use the pointer type's argument, effect,
result and reason contract. `(&f)(args) else { ... };` evaluates the function
reference once through the existing typed pointer binding. Success discards the
value; the ending failure block has its own reason scope. An infallible pointer
is refused with `indirect call else needs a fallible function pointer`; an
explicit expression that is not a pointer is refused with
`call else needs a function pointer`. The exporter admits local
function pointers and function references as these expressions; other expression
shapes are refused with `indirect call else expression without G form`.
The canonical `Stmt.callIndElse` requires a value result type; a fallible void
pointer statement is therefore refused with `indirect call else needs a result type`.

### Linear marks at run time: the stand

The context Λ says what the derivation holds; the STAND says what the run
holds. One stand per run: every linear mark is free or owned by exactly one
thread at exactly one stage. A mark step is one of three — create (only from
void, only below the stage count, never an `owner` mark: ownership marks are never
produced, `eigner_nie_erzeugt`), advance (only in the hand of the same thread,
only to the next stage below the count), consume (only from the hand into the
void). There is no fourth step: no forging, no duplication, no handoff to
another thread.

| derivation (Λ, §7) | run (stand) |
|---|---|
| head Λ = `Held` + consumed marks | initial stand: all void (`Anfang`) |
| call: Λ − consumes + allocs | the callee's produced marks appear in its own hand |
| `advances a -> b;` | the same thread advances the same mark `a -> a+1` |
| `retires` | the owning thread consumes the mark into the void |
| `return`: Λ ≡ `Held` + allocs | every produced mark is owned, every consumed mark is gone |

Single-threadedness (W4) is the shape every mark step preserves: two events
naming stages `s`, `s'` of the SAME mark name the SAME thread — stages may
differ (advance changes the stage, never the owning thread), threads may not.
The model forms are `Stand`, `MarkenSchritt`, `Verlauf`, `Einfaedig`, projected
into `Gesittet.marke_eindeutig`.

### Library calls — `@library#function ( args ) { region }`

A library call is a **run-time call** of `function` in `library`.
It stands in statement position and in binding position:

```ebnf
libcall    = "@" ident "#" ident "(" [ arglist ] ")" "{" libregion "}" ;
libregion  = ? brace-balanced token tree, captured without interpreting ? ;
```

`stmt` carries `libcall ";"`, `letstmt` carries `"=" libcall ";"`; `arglist`
is the ordinary argument list. The region is a brace-balanced token tree the
reader captures WITHOUT interpreting: the opening `{`, nested `{ … }` pairs,
the closing `}`. What the region MEANS — compiled at translation time into a
payload the call carries — is translated in §7.3: an exact-length row of integer
literals through the identity translator. A call that resolves `lib` to a used module and
`function` to a declared `library fn` in it (§7.1) is checked like an
ordinary call — arguments, effects, `or R`, costs — and where §7.3
cannot translate it refused with `N069`, which names the translator that
WOULD run it (§7.2). A call
that resolves nowhere is refused with `N057`; the refusal is controlled —
never a crash and never a silent acceptance. In any other expression position
the reader refuses the `@` with `P011`.

```gabbro
@spirv#kernel(n) { dispatch 0 };
let code = @spirv#kernel(n) { dispatch 0 };
```

| spelling | attribute | Lean |
|---|---|---|
| `@lib#fn(args) { region };` | a run-time call; the region is captured uninterpreted; resolved calls §7.3 cannot translate refused with `N069`, unresolved with `N057` | no term — refused by `N057`/`N069` |
| `let x = @lib#fn(args) { region };` | binds; the call is a run-time call; translated or refused like the statement form | no term — refused by `N057`/`N069` |

### 7.1 `library fn` — the declaration with a payload type

A library module declares a run-time function with a contract and a PAYLOAD TYPE; the
example block is an excerpt (`…`), not a translation unit.

**The surface** — a `library fn` is an ordinary function with a body, every
clause in the fixed order of §6, and one extra clause behind the signature:

```gabbro
module gpu::spirv {
table KernelTab count 1 {
    slot {
        words : u32,
    }
}
…
pub library fn kernel(n : u32) -> u32 payload KernelTab
    requires n <= 1024
    ensures result == n
    effects { pure }
    costs <= 8 ops
{
    return n;
}
…
```

```gabbro
module app {
use gpu::spirv;
…
@spirv#kernel(n) { dispatch 0 };
…
}
```

**The checks** — each names what an ordinary declaration already carries,
plus the four things only a library declaration can fail:

* **payload** — the clause is mandatory on a `library fn` (`P043`); it names
  a declared table — a tree table is a table — resolved from the declaring
  module outward (`N060`). It stands behind the signature because it extends
  the call shape (what the translator fills), not the contract.
* **body** — a Gabbro block, nothing else (`P044`: no `;`, no `= pred ;`,
   no foreign body). The transitive call hull holds no foreign body (`N059`) — structure, never prose
   comparison.
* **call** — `@lib#f` resolves `lib` like any name (own module, enclosing,
  root, `use` lines) and `f` to a `library fn` in it; arguments, effects
  (through the call graph), `or R` and costs are checked exactly like an
  ordinary call. Resolved calls are refused with `N069` unless their
  translator runs them (§7.2, §7.3); unresolved calls with `N057`.
* **no bypass** — a direct call to a `library fn` is refused (`N061`):
  without a region there is no payload.

*Lean:* a library call is an `Ax` whose parameter list is the ordinary
parameters with the payload appended — no new statement constructor.
Theorem `bibliotheksruf_ist_ax`: the typing and effect obligations
of such a call are exactly the `Stmt.axiomCall` premises for the serving
axiom, as an equivalence.

### 7.2 `translator` — the declaration from region to payload

A library declares, for each of its run-time functions, the *translator*: a total,
effect-free Gabbro function from the call region's AST (a tree table type)
to the function's payload type. Running it needs the compile-time evaluator.
A resolved call whose region the translation stage (§7.3) cannot translate
is refused with `N069`, which names the translator that WOULD run.

**The surface** — one translator per library function, in the same module,
named after its own job and linked with `for`:

```ebnf
translatordecl = [ "pub" ] "translator" ident "for" ident "(" ident ":" typeexpr ")"
                 [ "->" typeexpr ]
                 (* The result names the served function's payload table;
                    absent or naming anything else it is `N204`. *)
                 [ "requires" predlist ] [ "ensures" predlist ]
                 [ "effects" "{" efflist "}" ]
                 (* `effects { pure }`, held by `N202`, not by the grammar:
                    a translator with effects must be REFUSED, not unwritable. *)
                 [ "costs" "<=" expr "ops" ]
                 [ "decreases" expr ]
                 (* The termination witness, held by `N203` for the same reason. *)
                 endblock ;
                 (* A Gabbro block, nothing else (`P044`) -- the translator IS
                    ordinary Gabbro checked by the ordinary checker. *)
```

```gabbro
module gpu::spirv {
table KernelTab count 1 {
    slot {
        words : u32,
    }
}
…
pub translator build for kernel(region : KernelTab) -> KernelTab
    effects { pure }
    costs <= 8 ops
    decreases region.words
{
    return region;
}
…
```

The example translates by identity: the region AST already stands in
payload form. A translator between two DIFFERENT tables needs
translation-time value construction -- building a fresh payload value
without a run-time effect -- which is the compile-time evaluator's work:
a `pure` body cannot construct a table value out of another table's
(`M140` is nominal, and a carrier read under `pure` is `E010`). The
declaration and the typing are checked; calls stay refused until a translator
RUNS.

**The checks** — the body is an ordinary function body: types, contracts,
effects and costs are checked by the ordinary checker, and the transitive
call hull holds no foreign body (`N059`). Five refusals hold the five things only the
linkage can fail:

* **one translator** — every `library fn` with a payload type has exactly
  one translator in its module: none is `N200` on the function, a second
  one — and a translator naming no library function at all — is `N201` on
  the translator;
* **pure** — the translator's signature is `effects { pure }` (`N202` for
  anything else, including a missing clause);
* **total** — it carries a `decreases` clause (`N203` without one);
* **fitting** — its result type names the served function's payload table
  (`N204` for anything else, including a missing result).

| spelling | attribute | Lean |
|---|---|---|
| `translator build for kernel(region : RegionAst) -> KernelTab effects { pure } decreases e { … }` | a total, effect-free map from the region AST to the payload; checked like any function body; runs only at translation time (§7.3) | no new term — an ordinary pure function; the certificate checks its OUTPUT |

*Lean:* nothing new. A translator is an ordinary Gabbro function with a
`pure` contract and a termination witness; the translation certificate
checks the produced payload, never the translator.

### 7.3 The translation stage

**Checked, translated, and lowered.** Where the region is an exact-length
row of integer literals and the translator is the identity
(`return <region>;`, the region already standing in payload form), the
checker runs the translation at translation time: token `i` fills row `i`
of the payload table's single integer field, every value held against the
field range. The region fills the library function's LAST parameter, which
is a pointer at the payload table -- so the call passes one argument
short, the ordinary arguments held against the shortened signature like
any call's. The accepted payload is passed as a payload-table argument,
one table per call site, named by call span. Anything else is refused,
each fault in its own code:

| code | what falls | where it points |
|---|---|---|
| `N230` | the integer count misses the payload count (short or long) | the first homeless token, or the region where rows stay empty |
| `N231` | the translator body is not `return <region>;` | the translator |
| `N232` | a payload entry outside the field range | the offending region token |
| `N233` | the declaration fits no translation stage form: a payload table with anything but one integer field and a constant count, a library function with no payload pointer to fill, a call passing that pointer explicitly | the payload clause, the function, the bypassed argument |
| `N234` | the contract names the payload parameter -- no source value could ever discharge it | the contract predicate |

A region with any non-integer token stays `N069`: the region is captured,
not interpreted. The translator itself is never
verified -- the certificate is the payload's TYPING, every entry in its
field range as a `List.all` predicate, closed by `decide`.

```gabbro
module summe {
table SumTab count 4 {
    slot {
        v : u32 in 0 .. 100,
    }
}
library fn sum(t : ptr<normal, r> SumTab) -> u32 in 0 .. 400 payload SumTab
    ensures result <= 400
    effects { reads t.slots }
    costs <= 16 ops
{
    return t.slots[0].v + t.slots[1].v + t.slots[2].v + t.slots[3].v;
}
translator build for sum(region : SumTab) -> SumTab
    effects { pure }
    costs <= 8 ops
    decreases region.v
{
    return region;
}
impl fn hole_summe() -> u32 in 0 .. 400
    effects { reads SumTab.slots }
    costs <= 64 ops
{
    let s = @summe#sum() { 10 20 30 40 };
    return s;
}
}
```

| spelling | attribute | Lean |
|---|---|---|
| `@lib#fn(args) { 10 20 30 40 }` with an identity translator | translated at compile time; the payload is a well-typed value of the payload table; the call lowers with `&<payload>` | the payload typing, certified; the translator has no term |

*Lean:* the payload as a certificate, never the translator that filled
it -- `Uebersetzung.nutzlastZert` and the closed `sumPayload_zert`.

---

## 8. Loops — **three forms, and infinite is one of them**

**The rule is not "every loop ends" but: what a loop may do stands beside it.**

```ebnf
loopform   = traverse | retry | forever | whileloop | forrange ;

whileloop  = "while" pred "bounded" constexpr "ops" "on_exceeded" ident block ;
forrange   = "for" ident "in" constexpr "..<" constexpr
             [ "on_exceeded" ident ] block ;
(* Both use the existing retry rule, without a `progress` clause. *)

traverse   = "traverse" ident [ "of" expr ]
             "over"  domain
             "by"    ( "unvisited" | "consuming" )
             [ "decreases" expr ]
             [ "touches" efflist ]
             [ "invariant" pred ]
             block ;
(* The `traverse` invariant is a `pred` like every contract: `forall/exists k in slots of T : p`
   stands there as in a `requires` (`Stmt.traverse t inv body`, `inv : Expr .bool`). *)

retry      = "retry" [ ident ] [ "until" pred ]
             "bounded"     expr "ops"
             [ "progress"  ident ]
             "on_exceeded" ( ident | endblock )                  (* «SG-11» *)
             [ "effects" "{" efflist "}" ]
             [ "invariant" pred ]
             block ;
(* `on_exceeded ident` is SUGAR for `on_exceeded { ident(); return; }` -- the overrun is a
   named exit, and a named exit is an `endblock`. *)

forever    = "forever" [ ident ]
             "per_pass"  "bounded" expr "ops"
             "on_exceeded" ident
             "effects"   "{" efflist "}"
             "progress"  ident                                  (* «SG-11»: COMPULSORY *)
             [ "leaves"    identlist ]
             [ "invariant" pred ]
             block ;
(* `progress` names WHO ends the loop -- an assumption with a falsifier. A wait loop
   with no `progress` would be writable, and no latch could ever close it. In the
   core a `forever` ends by `leave` or by the environment, and
   the environment's contribution IS the named assumption: outcome `hardware (fortschritt a)`.
   A loop that names nobody would have a third kind of end. *)
```

**`invariant pred` stands at all three, immediately before the block**; `M133` refuses one
that names nothing. `decreases` at a loop is the same measure
over the passes that `decreases` at a `fn` is over the recursion, and it is a **witness** — it
says nothing about the run that `unvisited` does not.

| Form | ends? | what discharges the plumbing | outcome where a clause fails | Lean |
|---|---|---|---|---|
| **`traverse`** | yes, through the set | range **and** termination by the finite index set; `by consuming` additionally the removal as a generated `ops` operation | `logik schleife` if `invariant` fails at a pass boundary | `Stmt.traverse t inv body` — iterates `alleIndizes (count t)`; the binder is `index into T` |
| **`retry`** | yes, through `bounded` | termination as a **number**; the overrun is **named** | `logik schleife`; the overrun runs the `on_exceeded` block | `Stmt.retry n bis body ueberlauf` |
| **`while` / `for`** | yes, through the static pass bound | `while` names an overrun; `for` derives its bound from the range | the existing retry overrun; no progress assumption | `Stmt.wloop n c body overflow = Stmt.retry n (.not c) body overflow` |
| **`forever`** | **no — and that is permitted** | every **pass** is bounded, the **frame** stands in `effects`, the end is named | `logik schleife`; **`hardware (fortschritt a)`** if the environment does not end it | `Stmt.forever a inv body` — the passes come from outside (H2) |

`while` exports as `retry N (!c)` with no progress duty. `N` is a nonnegative closed
integer expression over literals and declared constants; locals do not count as static.
The condition is tested before each pass and once after the last permitted pass; a still-true
condition then calls the zero-argument foreign handler. `ops` retains the retry spelling;
`N` bounds passes, and the existing cost rule includes tests, bodies and overflow.

`for` requires static integer endpoints and uses `max(hi - lo, 0)` passes. Its mutable index
is local to the body; the generated increment also precedes `next i`, while `leave i` exits
immediately. It uses required narrowing and retains arithmetic duties. A body may not shadow
the index. No handler is needed for an empty range or when a recursive scan of body writes
excludes writes to the index. Otherwise `on_exceeded h` is required and has the same semantics
as at `while`. Unknown clauses, missing bounds, nonstatic bounds and noninteger endpoints
are refused by name; no header clause is ignored. See LANGUAGE §9.1 for the refusal names.

```gabbro
forever
    per_pass bounded 4096 ops
    on_exceeded watchdog_schlug_an
    effects  { reads READY, writes CURRENT, locks SCHEDS }
    progress timer_tick_arrives
{ … }
```

`leave` ends the loop, `next` the pass; inside the body `Λ` must be the same at every pass
boundary (`Block true Γ Λ Λ` in Lean — a loop body neither consumes nor allocates a mark,
which is `O006` as shape). `touches`/`effects` at a loop are a **sub-contract** of the
function's: SUGAR, the function's contract is what the theorem holds.

An ordinary `traverse i over slots of T by unvisited` body may call functions. A written
`touches` header is justified either by a covering enclosing signature or by the loop body's
own writes and callees' signature effects. Reads impose no signature-right duty; the body check
allows writes outside the loop to be omitted. When that check is needed, unknown callees and
unsupported analysis refuse. Lifting stays inside the loop and does not remove the type/effect checks.

---

## 9. Tables, traversals, formats

```ebnf
table      = [ "pub" ] "table" ident [ "space" ident ] [ "count" constexpr ] [ "backed" ident ]
             [ "owner" ident ]                                   (* «SG-9» *)
             [ "shared" ]                                        (* «SG-21»: no new word *)
             "{" { constdecl | slotdecl | invariant | opdecl | treedecl | occdecl } "}" ;
(* Canonical Lean table export: `space Name` binds a nominal space independently
   of `owner Mark`. The reader accepts the optional header clauses in either
   order; a duplicate `space` clause is refused. The default is `normal`.
   Explicitly repeated names on different tables share that nominal space.
   This binder supplies no address, protection or implicit hardware behavior. *)
(* `shared`: the carrier is reachable from more than one thread (`H013` as a declaration).
   A shared carrier HAS a guard (`protects` or `owner`) -- a shared carrier without one is
   not declarable; an unshared one belongs to one thread (`per cpu`, a stack, boot). This is
   the premise `Wettlauf.lean` takes for its race theorem. *)
(* `owner m` names a `linear type m;` whose mark every access to the table must hold. A table
   without `owner` and without `protects` is accessible from anywhere -- which is what a
   `static` is today. The FIRST mark is minted once, by a single declared minter
   function returning the mark without taking it (a named assumption, executed
   once); no signature (re)produces it (`D266`, the checker half of
   `eigner_nie_erzeugt`), it travels by linear handoff (`M2`: exactly once, never doubled),
   and every access to the table -- read or write -- holds it (`D267`, reads through the
   very walk `E010` reads). The single mint executes exactly once: one static site, outside
   every loop, in a root nothing calls, started at most once (`D268`). One mint, one
    execution, no copy -- so a second ownership mark for the same slots cannot come into being. A mark
   with no minter, no mint execution, or a minter no guarded access exercises, keeps the
   `D026` refusal; a malformed producer falls under `D265`-`D268`. *)
treedecl   = "tree" "{" edge { "," edge } [ "," ] "}" ;
edge       = ( "parent" | "child" | "sibling" ) ident ;
(* «B41b»: the edge on which `descendants of` and `ancestors of` run -- ONCE at the table
   (`T001`-`T003`: the field exists, it is `option index into Self`, no edge twice). *)
occdecl    = "occupied" ident ";" ;
(* The field at which a slot is OCCUPIED (`D010`/`D011`) -- the premise `sigma s = Some sl` of
   `Table_Ops_Erhaltung.thy` as a declaration. *)
opdecl     = "ops" opname { "," opname } ";" ;
opname     = "insert" | "remove" | "relabel" ;
(* «NL.1»: the operation set is CLOSED. `T::insert(t, n [, p])`, `T::remove(t, s)` are
   ordinary calls; `relabel` gets no call form because it gets no body. *)
walkdecl   = "walk" ident "levels" constexpr "{"
               "node" ":" array ","
               "down" ":" ident "when" pred ","
               "leaf" ":" pred ","
               { invariant }
             "}" ;
slotdecl   = "slot" "{" [ slotField { "," slotField } [ "," ] ] "}" ;
slotField  = ident ":" slottype [ "by" "ops" ] ;
(* `by ops`: this field is written ONLY by the generated operations -- `refcount -= 1` by hand
   is not writable. «SG-8»: as shape, the field's carrier is in the `writes` of the
   generated operations and of no other function. *)
arena      = [ "pub" ] "arena" ident "capacity" constexpr ".." constexpr [ "max" constexpr ] "of" typeexpr [ "pb" path "blw" constexpr ] ";" ;
(* «E4» (§9.1): a monotone region beside the table -- no body, no slots, no guards. Only
   `..` joins the bounds: both count elements, so `..<` would be a second spelling of
   `hi - 1`. The optional `max` ceiling reserves address for `M` slots while
   storage starts committed up to `hi` (`0 <= lo <= hi <= M`, all three constants --
   `N210`); without it the ceiling is `hi` by construction. The `pb P blw B` clause
   switches the UNBOUNDED form:
   no `max`, the ceiling is the counter room, and before every commit the generator asks
   the nullary question `P` (gate or function, integer answer, no error channel) for free
   bytes -- below the user threshold `B` (e.g. `blw 1048576`, 1 MiB) the `else` runs.
   `N584` refuses a probe naming nothing, `N585` a probe of the wrong shape and a
   threshold no translation-time constant. *)
slottype   = typeexpr | intty "wrapping" ;
invariant  = "invariant" ident ":" pred ";" ;

format     = [ "pub" ] "format" ident [ "@version" int ] [ "endian" ( "little" | "big" ) ]
             "{" { field } "}" ;
reason     = [ "pub" ] "reason" ident "{" { ident "=" int string } [ "exhaustive" ] "}" ;
state      = "state" ident "{" { transition } "}" ;
```

**`count` is the ADDRESS SPACE, `backed` the MEMORY:** `count N` says how many places the type
knows; `backed k` names the VALUE up to which they are backed — `M103` holds every index
against the declared bound, and with `backed` that is `k`, reached by `narrow i to 0 ..< k`.

Computed slot indices are accepted when their inferred range lies inside the table count:
`if k >= 1 { return T.slots[k - 1].v; }` needs no intermediate source binding. Binding,
assignment-value, argument and return reads share the rule. Calls in an index are evaluated
once at that read; hoisting cannot move them past an earlier residual mutable read.
A slot store may take an array read (`src.slots[i].b = TEXT[i];`) or a bare nullary case
(`T.slots[i].k = Leaf;`) directly; the compiler retains the element range or case identity
before the checked store.

A tagged field read can initialize an annotated, inferred or mutable local, retaining the
field's declared tagged identity. This match-based transport needs a payload-free case for its
temporary's initial value; a call in the index executes once before the value is read.
The ordinary guard and index premises apply
to every read; a store also needs a write right and a value fitting its field type.

**`@version` — the REFUSAL.** Gabbro does not migrate between format
versions; two `format`s of one name in one scope fall to `N001`, and `@version` has no reader.

**Attributes and Lean.**

| declaration | reading | Lean |
|---|---|---|
| `table T count N { slot { f : τ } }` | a carrier with `N` slots; every access carries `i : index into T` and the guards of `T` | `D.Tab`, `D.count`, `D.Feld`, `D.typ`, `D.braucht` |
| `arena A capacity lo .. hi of T` | a monotone region: `lo` the reservation, `hi` the hard bound (`0 <= lo <= hi`, both constants — `N210`); `A[i]` reads `T`, `alloc` stores it, `reset` starts a fresh generation | `Arena k g`, `ArenaIdx g n`, `Marke g`; theorems `alloc_innerhalb_reserve`, `keine_fragmentierung`, `reset_used`. `ArenaForm D` — a table of `count = hi` slots beside a global `used` counter, which is what the lowering writes |
| `arena A capacity lo .. hi max M of T` | the dynamic form: address reserved for `M` slots, storage committed up to `hi` (`0 <= lo <= hi <= M`, all three constants — `N210`) | the static `ArenaForm` of `hi` slots beside `used` is exactly the committed-prefix behavior, so the static lowering is sound where no `grow` stands; the dynamic form is future work, not a second model |
| `arena A capacity lo .. hi of T pb P blw B` | the UNBOUNDED form: no `max`, the ceiling is the counter room (`u32::MAX`); the generator reserves address space once (`mmap(PROT_NONE)`, no RAM) and commits per 1 MiB on demand (`mprotect`); before each commit it asks `P` for free bytes, below `B` the `else` runs (OOM path) — one probe per MiB, zero on the fast path; freestanding `P` measures itself | `ArenaDyn.lean`: ceiling `M`, committed prefix `c`, past-ceiling refusal, real OOM below `M` (the `else` is the program's); the 1 MiB steps overshoot the need invisibly (no introspection), hence refinement-true |
| `reset X at i count n;` | gives `n` elements of the zero-initialised `static mut` array `X` back, from element `i`: they read as zero afterwards, and whole pages of the range go back to the operating system through the program's own `gabbro_os_leeren`. `N569`; the END of the range is held against the length (`M103`); it is a store (`writes X`) | none: the exporter refuses the statement by name (`LG005`) — the exporter has no model of a released page |
| `grow A by n else { … };` | commit `n` constant slots below the ceiling, or run the `else` (OOM below the ceiling); the `else` always stands (`N426`; the decidable refusal and `N213`) | no constructor yet: the committed prefix is checker flow, and the lowering refuses the statement by name until the dynamic arm lands |
| `free A[i];` | give exactly one slot back: the name dies statically (`N586` refuses any later read, any second `free`, borrowed and computed shapes); no `else` (freeing a live slot cannot fail) | `FreiZustand`: high-water plus freed slots, `freiAlloc`/`freiFree` with four proved preservation theorems; the exporter refuses by name (`LG005`) until the Block form lands |
| `owner m` | `marke m ∈ Λ` at every access — **refused as `D026` until the producer stands**: a declared `linear` mark, exactly one foreign minter executed once, every access holding it (`D265`/`D266`/`D267`/`D268`); the first mark is minted once and travels by handoff | `D.eigner`, `D.braucht` (`.inr (m, s)`) — **the one construction that makes memory safety a matter of Λ**: no ownership mark, no access; one mint, one execution, no second ownership mark |
| `backed k` | `narrow i to 0 ..< k` before the access — SUGAR over `narrow` | `Block.narrow` |
| `invariant I : p;` | `I` is owed by every function whose `effects` writes `T` («SG-10»); evaluated at every value return, within the writer's declared `costs`. **Such a function holds the locks of every carrier of `I`** (`U003`: `invarianten_gehalten`), because it reads them all at return. Reason exits retain the invariant proof obligation. | `D.Inv`, `D.traeger`, `Programm.invariante`, `schuldet` → `logik (invariante i)` |
| `owner m`, `shared` | a shared carrier has a guard; an unshared one belongs to one thread | `D.geteilt`, `D.geteilt_bewacht` («SG-21») |
| `ops insert, remove` | **generated functions** with `requires` (the slot is fresh, the parent reachable, `s` a leaf — `D012`) and `writes T`; called like any function | `D.Fn` with a `Signatur`; `Stmt.call` — SUGAR over §6 |
| `tree { parent p, child c }` | which field `reaches … via` and the domains use | `Expr.reaches t f hf` with `hf : typ t f = opt (count t)` |
| `occupied f` | the field the generated `ops` test | the generated `requires` |
| `wrapping` | a field whose width, not range, is the type: `+` on it is `(a + b) % 2^w` — SUGAR over `rem` with the width as denominator | `Expr.rem` with a literal `2^w` |
| `by ops` | the field is in the `writes` of the generated operations and of no other function | `D.sigNr … .schreibt` |
| `walk W levels n { node : [Pte; 512], down : f when p, leaf : q }` | `n` tables of `count 512`, one per level; `mappings of` is a `traverse` per level, nested `n` deep, filtered by `p`/`q` — SUGAR («SG-16») | `D.Tab` per level; `Stmt.traverse` nested; `Expr.forallSlots` nested |
| `format F endian e { field @bitpos where p, … }` | a **view** on a byte carrier: a field `@[hi:lo]` at offset `o` is `(bytes(o, n) >> lo) & mask`, `embeds … scale s` multiplies, `endian big` reverses the byte list, `offset_into` is the offset's bound at the read; **`where p` is a check at the field's read**: the condition, or the named `else` of the enclosing `let … else` | `Expr.getBytes`, `Zucker.Expr.bitfeld/embeds`, `bytesZuZahlBig`; `Block.check c sonst rest` («SG-16») |
| `reason R { A = 1 "…", B = 2 "…" }` | `n` grounds; the number is for the report, not the calculation (`M124`). **`pub`** — see below | `Ty.why n` |
| `state S { transition t { f : A -> B } }` | the declared transitions of a field; `transition T.slots[i].f : A -> B;` is derivable only for a declared pair. **The stages of `S` are the numbers 0, 1, 2, … in the order the stage names are first written** in its `transition` lines; each line allows its one pair; **the field a `transition` statement is applied to is the field `S` governs** (one state per field; a pair declared by two states is ambiguous and refused); the target stage lies in the field's range | `D.erlaubt t f von nach`; `Stmt.shift` («SG-19») |

### Nominal table spaces

```gabbro
table T count 2 space Data { slot { value : u32 in 0 .. 100, } }
```

`space Data` binds the table to the nominal space used by `ptr<Data, r> T`.
Omitting it selects `normal`. The registry starts with `normal` and then uses
first declaration order; several tables may explicitly share one name. The
printer puts the binder before `count`; the reader also accepts it among the
other header clauses and refuses a second `space` clause in the same header.

`owner Mark` remains a separate linear-mark obligation and may coexist with
`space Data`. A space name supplies no address, hardware protection or implicit
permission. Existing owner, lock, field, binding and hardware duties still apply.
Unknown pointer-space names and incompatible table capabilities remain refused.

### Call-scoped owner loans and owned access

```ebnf
effect     += "borrows" name ;
effect     += "moves" name ;
effect     += "mints" name ;
```

A function that touches an `owner`-guarded table through an `own@m` capability
borrows the owner mark for the call: `effects { …, borrows Marke }`. The loan is
the `OwnerFlow.loans` entry: the callee holds the mark during the call, the
caller gets the same mark back on normal return. A `borrows` that names no
table owner is refused (`loan without owner`); a mark both `consumes`d
(`takes`) and borrowed is refused (`mark both consumed and borrowed`); ordinary
`allocs` of an owner stays refused (`owner produced without mint`).

```gabbro
impl fn u(r : ptr<normal, rw+own@Marke> T, i : index into T) -> bool
  effects { reads r.slots, writes r.slots, borrows Marke }
  { r.slots[i].b = true; return r.slots[i].b; }
```

Reads and writes through the owned capability elaborate to the canonical owned
accesses `Expr.thruOwn` / `Stmt.assignThruOwn`: the same guarded carrier as
`thru` / `assignThru`, plus the resolved owner mark, the table's owner entry
and the guard at the held stage. Machine G evaluates and executes them exactly
like the plain forms. Access without the held mark is refused
(`access without held guard`); an unresolvable owner is refused
(`owned read/write without a declared owner mark`).

### Checked owner mint and linear handoff

A function that creates an `owner`-guarded table's mark declares it:
`effects { …, mints Marke }`. The mint is the checked `OwnerFlow.mints`
output: the minter holds the fresh owner from its start frame and returns it
on every exit. It is never ordinary production (`eigner_nie_erzeugt` still
forbids owner `produziert`). A `mints` that names no table owner is refused
(`mint without owner`); a second mint of the same instance is refused
(`duplicate mint`).

```gabbro
impl fn minter(r : ptr<normal, rw+own@Marke> T, i : index into T) -> bool
  effects { reads r.slots, writes r.slots, mints Marke }
  { r.slots[i].b = true; return r.slots[i].b; }
```

A function that takes an owner's mark for the call declares
`effects { …, moves Marke }`. The handoff is the `OwnerMove` handback: the
callee holds the same nominal identity during the call and hands it back at
the same stage on the normal and the reason return alike. A `moves` that
names no table owner is refused (`move without owner`); a mark both borrowed
and moved, or consumed and moved, is refused (`mark both borrowed and moved`,
`mark both consumed and moved`); moving a mark the caller does not hold is
refused at the call (`call without held mark`).

```gabbro
impl fn mover(p : ptr<normal, rw+own@Marke> T, i : index into T) -> bool
  effects { reads p.slots, writes p.slots, moves Marke }
  { p.slots[i].b = true; return p.slots[i].b; }
impl fn caller() -> bool
  effects { writes T.slots, moves Marke }
  { mover(&T, 0); return true; }
```

A terminal transfer uses the existing `consumes` effect: the callee receives
the mark and promises no handback (`OwnerMove.after := none` for an owner).
It must explicitly discharge that input before returning:

```gabbro
impl fn finish() effects { consumes Marke } { retires Marke; }
impl fn caller() effects { consumes Marke } { finish(); }
```

`retires Marke;` removes exactly the held mark from the resource inventory.
The same statement discharges an ordinary linear mark, such as a Duty.
It introduces no runtime value and no hardware assumption. Retiring an unheld
or already retired mark is refused (`retire without held mark`); retiring a
`borrows` loan is refused (`retire of borrowed mark`), because loans must be
returned. Dropping a terminal input without retire fails the exact return
inventory check. Retiring a `moves` handback also fails that check, because
the promised output is missing.

Resource-only handoffs and retirement emit no runtime words: `nachSig` erases
the call inputs and appends exactly the outputs, and `retires` lowers through
the existing ghost statement case.

A nested assignment such as `T.slots[i].point.x = value;` reads the
containing record and stores its updated value at the same slot. The
ordinary slot bounds, read and write authority, and guard checks apply.


```gabbro
format Elf64 endian little {
    e_phoff     : u64 offset_into Self where e_phoff + e_phentsize * e_phnum <= lenof(Self),
    e_phentsize : u16 in 56 .. 56,
    e_phnum     : u16 in 0 .. 65535,
}
```

`offset_into Self` binds the offset to the buffer length; the `where` clause is the **only**
additional statement and is a `pruefung` at the read.

**`pub reason`.** A `reason` stands in a SIGNATURE (`-> T or R`, §6), and a signature is
what travels into a `.gabi`. `N038` — the closed export hull — therefore demands a
`pub` at `R`: without it, no function with an error channel could be called from
another module at all. A `reason` without `pub` is private, and `N025` refuses a
`use` on a private one.

The word does at a `reason` exactly what it does at a `type`: it puts the declaration in the
export set. The `reason` block is written out verbatim into the interface, so an importer
sees the grounds it has to name in its `else` — nothing is hidden and nothing is implicit (D2).

### 9.1 Arenas — a heap that is never unbounded («E4»)

The rule is: *a heap is allowed but never unbounded: every region has an upper and a
lower bound*. The arena is the monotone form: release only as a whole (`reset`),
no fragmentation, allocation fails only beyond the upper bound. The pool form (fixed
element size, per-element release) is every `table T count N` with generated
`insert`/`remove`.

**The surface** — one declaration, two statements, one read:

```gabbro
arena Log capacity 2 .. 8 of u32;

impl fn nutzen() -> u32 effects { writes Log } costs <= 16 ops {
    let a = alloc Log (10);
    let b = alloc Log (20);
    let c = alloc Log (a + b) else {
        return 0;
    };
    reset Log;
    let d = alloc Log (c);
    return Log[d];
}
```

A dynamic arena carries its ceiling in the declaration and grows it explicitly:

```gabbro
arena Log capacity 2 .. 8 max 64 of u32;

impl fn nutzen() -> u32 effects { writes Log } costs <= 32 ops {
    grow Log by 8 else {
        return 0;
    };
    let a = alloc Log (10);
    return Log[a];
}
```

* The declaration holds the reservation `lo` and the hard bound `hi` (`N210`
  holds `0 <= lo <= hi` over constants) plus the element type. It is a static
  array of `hi` elements beside a `used` counter — no heap allocation.
* `let i = alloc A (v)` stores `v` in the next free slot and binds its index,
  typed `index into A` of the current generation. The `else` runs when the arena
  is full; it is owed exactly when the static allocation count since the last
  reset may exceed the reservation (`N212`) — counted like `costs`, joined with
  the maximum at branches, saturated across loops.
* `A[i]` reads. A place over an arena is exactly `A[i]`, and `i` is an index of
  `A` (`N214`); the slot is never written outside `alloc`.
* `reset A;` consumes the generation and starts a fresh one: the counter goes
  back to zero, and an index bound before is stale afterwards (`N211`) -- also
  when the `reset` stands in a routine called or started since, for a parameter
  typed `index into A` used after it, and for a stale index handed to such a
  parameter. An index carried through a global, a field, a slot or a call result
  has no tracked generation and is refused wherever the program resets that arena.
  A `reset` in a concurrently running routine is not tracked.
* `arena A capacity lo .. hi max M of T` reserves address for `M`
  slots while storage starts committed up to `hi`: `0 <= lo <= hi <= M`, all
  three translation-time constants (`N210`). Without the clause the ceiling
  is `hi` by construction, and the declaration reads byte for byte as the
  static form above. A `max` clause on tables is reserved future syntax --
  not parsed, not refused, not built.
* `grow A by n else { … };` commits `n` further slots below the
  ceiling, or runs the `else` (OOM below the ceiling). The `else` always
  stands -- boolean discipline: both outcomes of the commit decision are
  written down. The amount is a translation-time constant (`N426`). The bound
  is whole-run (`reset` gives no commit back): every path, every loop pass
  (a loop without a constant pass bound makes it unbounded), every call, and
  every root of the call graph entered once per load (an `entry` dispatch
  target without bound). Until the dynamic arm lands, the lowering refuses
  the statement by name.

*Lean:* the generation is a type index (`Arena k g`, `ArenaIdx g n`, `Marke g`
with a private constructor), so a stale index does not typecheck; `alloc`
succeeds exactly below the bound (`alloc_erfolg`/`alloc_fehlschlag`), the first
`lo` allocations after a reset never fail (`alloc_innerhalb_reserve`), and the
indices are contiguous (`keine_fragmentierung`). The checker's generation
counter and its static count are the shadow of those types over one body —
counted per function, like `costs` (a reservation shared across functions is
future work, not a silent promise).

* `free A[i];` gives exactly one slot back: the place is one arena
  slot, the index a bare name bound by `alloc` to the current generation. The
  name dies statically -- any later read or second `free` falls with `N586`
  (copies died with it, rebinding clears it, joins take the union, `reset`
   clears it); a parameter index is borrowed (the owning thread frees), a computed place
  names no death to carry. No `else`: freeing a live slot cannot fail. At run
  time the slot carries the link word (intrusive LIFO, zero overhead), so the
  next `alloc` reuses it without commit and without sampling; elements under
  8 bytes carry no link (`Y103`).

*Lean:* `FreiZustand` beside the committed prefix -- high-water mark (monotone)
plus freed slots (all below it); `freiAlloc` takes from the list or the mark,
`freiFree` refuses doubles with `none`. Proved: reuse stays below the mark
(`freiAlloc_unter_marke`), the mark never shrinks (`freiAlloc_marke_monoton`),
free-then-take roundtrips (`frei_rundlauf`), no second free
(`frei_doppelt_nein`). The G exporter refuses the statement by name (`LG005`)
until the Block form lands.

---

## 10. Devices — and trap 4

```ebnf
device  = [ "pub" ] "device" ident [ "(" params ")" ] "at" space
          "{" [ mirrors ] { regdecl | bank | transition } "}" ;
mirrors = "mirrors" place "from" place ";" ;       (* ONCE per device, not per transition *)
bank    = "bank" ident "at" expr "stride" expr "count" expr "{" { regdecl } "}" ;
regdecl = "reg" ident ":" ( intty [ "wrapping" ] | "bool" ) "@" expr
          "class" registerClass [ registerPhases ]
          [ "fields" "{" [ registerField { "," registerField } [ "," ] ] "}" ]
          [ "requires" pred [ "else" ident "::" ident ] ]
          [ "depends" "{" [ carrier { "," carrier } [ "," ] ] "}" ] ;
(* «B26»: the `else` is the FALSIFIER; with it the READ is fallible and must stand in a
   `let … else` (`R011`). Why no fact is made of it: the register is volatile, and a hostile
   device may report anything. *)
(* `depends` names the device-state carriers the register's answer may rest on
   (§10, `D.rtraeger`). A bare carrier only (`N258` refuses `T.feld`); unknown names
   (`N255`) and declared non-carriers (`N257`) fall beside it. *)
registerClass = "r" | "w" | "rw" | "w1c" | "rc" ;
registerPhases = "in" ident { "," registerClass "in" ident } ;
(* «B18»: a class per STAGE of a declared `order` (`R009`: every stage named exactly once).
   At the access the stage of the mark in Λ decides (`R005`/`R006`); where NO mark of this
   order is in scope, what EVERY stage allows holds. *)
registerField = ident "@" bitpos [ "class" registerClass ] ;
carrier  = ident [ "." ident ] ;                    (* the head names the carrier; see §10 *)
transition = "transition" ident "{" transset "}"
             [ "requires" pred ] [ "effects" "{" efflist "}" ] ;
transset   = placeshift { "," placeshift } ;      (* SEVERAL places in ONE move *)
placeshift = shiftplace ":" expr "->" expr ;                   (* G3 *)
shiftplace = ident { "." ident | "[" expr "]" } ;
```

```gabbro
device Vtd(base: Pa) at mmio {
    reg GCMD : u32 @0x18 class w fields { TE @31, SRTP @30, IRE @25 }
    reg GSTS : u32 @0x1c class r  fields { TES @31, RTPS @30 }
    reg CAP  : u64 @0x08 class r  fields { FRO @[33:24], ND @[2:0] }

    bank FRR at CAP.FRO * 16 stride 16 count 256 { reg FR : u64 @0x8 class rw }

    mirrors GCMD from GSTS;          // ONCE: all state bits come from GSTS

    transition arm_te { GCMD.TE: 0 -> 1 }
        requires GSTS.RTPS == 1
        effects  { writes GCMD }
}
```

**`mirrors` kills trap 4, and `class w` alone did not.** `transition scharf_te { GCMD.TE: 0
-> 1 }` lowers to **one read of the mirror and one write** — the `0 ->` half says *which* bit
the write replaces; every other bit comes from the mirror.

**Attributes and Lean — «SG-15»: the class is an attribute of the access.**

| spelling | attribute | outcome | Lean |
|---|---|---|---|
| `reg R : τ @off class K` | a register of type `τ` and class `K` — **outside the world**: a device is not a carrier. `τ` is an integer range or `bool` (a truth-valued register: `D.rtyp R = Ty.bool`, its promise read at `0`/`1`; a write takes a truth value) | | `D.Reg`, `D.rtyp`, `D.rklasse`, `Regklasse` |
| `let x = R;` | `K` is readable (`r`, `rw`, `w1c`, `rc`); the machine answers **raw**, the answer is held against `τ` | **`hardware (register r)`** if outside `τ` | `Block.regRead r hk rest`; `Orakel.regLies` |
| `let x = R else (e) endblock;` | additionally `R`'s `requires p` is checked **on the binding**; the `else` does not fall off | — | `Block.regReadElse r hk zusage sonst rest` |
| `R = e;` | `K` is writable (`w`, `rw`, `w1c`) | — (the world is unchanged: the device is not in it) | `Stmt.regWrite r hk e`; `Orakel.regSchreib` |
| `transition t { R.b : 0 -> 1 }` | `R` writable, `m = mirrors(R)` readable (a declaration fact, `D.spiegel`); ONE read of `m`, ONE write of `R`: `(m & ~mask) \| bits` | | `Stmt.transition` — core, not sugar («SG-15») |
| `class rw in setup, r in live` | the class is a function of the **stage** of the order mark in Λ: `hk` is `(rklasse r (stage of m in Λ)).lesbar` | | `D.rklasse` per stage — the core carries one class per register and the staged form is its `D` built per stage |
| `fields { b @31 class r }` | a field with its own class: a register per field — SUGAR | | `D.Reg` per field |
| `bank B at e stride s count n { reg … }` | `n` registers with an index of `index into B` — a table of registers | | `D.Reg` per index; the index is `Ty.index n` |
| `mirrors W from R` | the source of the carried bits — a declaration fact read by the `transition` sugar | | none |
| `requires p` at `reg` without `else` | **the device's promise, held at every read** — a value that breaks it is `hardware (geraet r)`: the assumption about the device, named at its register | `hardware (geraet r)` | `D.rzusage r`, `Block.regRead` |
| `reg R : τ @off class K … depends { C1, C2 }` | the device-state carriers the answer of `R` may rest on — tables or globals of this unit, bare names (`N258` refuses `T.feld`: a slot is not a carrier in the model); a function reading `R` holds by signature a lock guarding each carrier some function writes, or the carrier is written by none (`N256`) | `hardware (reglokal R)`, one manifest line per register with its carriers | `D.rtraeger r` |

**`depends` carries the device into the footprint.** `ziel_ort_geraet` admits a
register read only under two premises the checker establishes per program. The first is
hardware: `RegLokal` — the answer of `R` depends on the carriers `D.rtraeger r` alone, so
two reads agree wherever those carriers agree. The second is a decidable program fact:
`fussOrtGB` — every such carrier is guarded by a lock the reading function holds BY
SIGNATURE, or is written by no function at all. `depends { … }` is where the declaration
names those carriers, and the manifest lists the assumption per register with them
(`hardware (reglokal R)`), beside the named `assume` items — it is a hardware assumption,
not a proof.

Three refusals hold the clause itself: `N255` (a name nothing declares), `N257` (a declared
item that is no carrier — a lock, a device, a register, a function), `N258` (a dotted
place: carrier granularity is the model's, and `GleichAuf` cannot see a slot). What the
clause does NOT buy: a reader that takes the guard only in a `locks` block is still
refused (`N256` holds `requires Held(L)`, never a block — the repaired machine has no
bare lock steps); writes to the carriers from another unit are outside the cut (the
unwritten disjunct reads this unit's declared `writes`); and a device whose answer moves
with no write to its carriers violates `RegLokal` itself, which no grammar establishes.

```gabbro
module abhaengigkeiten {

table Zustand count 4 {
    slot { bereit : u32, }
}

lock Sperre protects { Zustand } rank 0;

device Geraet(basis : u64) at mmio {
    reg ST : u32 @0x00 class r depends { Zustand }
}

// The reader holds the guard BY SIGNATURE: `Sperre` protects `Zustand`, and
// `Zustand` is written below, so the read of `ST` needs `requires Held(Sperre)`.
// A lock taken only in a `locks` block does not count (`N256`).
impl fn lesen(d : Geraet) -> u32
    requires Held(Sperre)
    effects { reads d }
    costs <= 8 ops
{
    let stand = d.ST;
    return stand;
}

impl fn schreiben(i : index into Zustand, w : u32) -> u32
    requires Held(Sperre)
    effects { writes Zustand }
    costs <= 8 ops
{
    Zustand.slots[i].bereit = w;
    return 0;
}

}
```

> **Devices go through hardware assumptions — and every one is named.** A register is not in
> `World D`: its value is whatever the oracle answers, and a write does not change the world.
> That is *"a hostile device may report anything"* as semantics. What the grammar holds it to
> is the DECLARATION: the type (`hardware (register r)`), the promise (`hardware (geraet r)`),
> the mirror (`transition` reads it, by construction), the class (not derivable otherwise). The
> **order** in which the device sees two accesses is the one thing left to an `assume` with a
> falsifier (`dma_visibility_in_order`) — and it is left there because no grammar can see a
> bus.

---

## 11. Concurrency

```ebnf
atomicdecl  = [ "pub" ] "atomic" ident ":" typeexpr
              [ "publishes" payload ]                           (* G1 *)
              [ "acquire" | "release" | "seq" | "relaxed" ]
              [ "observed" "by" ident ] ";" ;
(* «V9»: `observed by <assume>` -- the other side stands in SILICON; the assumption carries
   the pairing, with a falsifier (`N031`). *)
publishstmt = place "=" expr "publishes" payload ";" ;
payload     = "{" placelist "}" | "nothing" ;
lockdecl   = [ "pub" ] "lock" ident "protects" "{" placelist "}"
             "rank" constexpr [ "held" "<=" constexpr "ops" ]
             [ "shared" "held" "<=" constexpr "ops" ] [ "masks" ident ]
             [ "invariant" pred ] ";" ;
lockstmt   = "locks" [ "shared" ] place block ;
rcudecl    = "rcu" ident "protects" "{" placelist "}" [ "reclaims" place ] ";" ;
observestmt = "observes" ident block ;
groupDecl  = "group" ident "over" "{" ident { "," ident } [ "," ] "}"
             ( "{" { invariant } "}" | ";" ) ;
concurrentdecl = "concurrent" "{" startmember { "," startmember } [ "," ] "}" ";" ;
startmember = path [ "(" [ expr { "," expr } ] ")" ] ;
(* «SG-23»: the declared-concurrent bodies -- paths, not idents (dispatch roots or
   scheduler entry `fn`s); one member at least, trailing comma allowed like `group`.
   A member is started with one value per parameter of its function (the model's
   start carries its arguments): an integer literal inside the
   declared range, `true`/`false`, `None` for an `option index`, `&T` for a `ptr<normal, …> T`
   (`Expr.ptrOf`; a pointer value is the one pointer to its carrier) -- `N591` refuses a wrong count,
   `N592` a value outside the parameter's type. The Lean front end reads it the same way
   (`uStartMit`). *)
```

```gabbro
lock CAPS protects { plaetze, cdt } rank 2 masks irqs;
atomic COLOR_DONE : bool publishes { color_report } release;
group Zustellung over { Endpunkte, Faeden } {
    invariant wartende_haben_grund :
        forall e in slots of Endpunkte :
            Faeden.slots[Endpunkte.slots[e].wartet].gruende > 0;
}
```

**Attributes and Lean — the race discipline as shape.**

| spelling | attribute | Lean |
|---|---|---|
| `lock L protects { T, G } rank n` | every access to `T`/`G` carries **`Held(L) ∈ Λ`** (`H007`); reads and writes alike («SG-6a») | `D.Lock`, `D.rang`, `D.braucht t = [.inl L]`, `darf` |
| `lock L protects { T, G } rank n invariant p` | **`p` reads only `T`/`G` and named constants** (`N275`/`N277`) and is a **pure** contract expression — no `old`, no `result`, no call, no `Held`, no quantifier (`N276`); every `locks L` body re-establishes it at release, and that duty is **recorded, not decided** (obligation kind `L`, like `ensures`) | `SperrInv`: `orte L = [T, G]`, `inv L` the predicate over the snapshot |
| `locks L blk` | **`rank(L) > rank(M)` for every `Held(M) ∈ Λ`** (`H006`), `L` itself included: a lock held by an enclosing block, by `requires Held(L)` or by a callee that takes it is not taken again (`N588`) — «SG-7»; the body's Λ is `Λ + Held(L)` and ends with it (the witness is not consumable); the lock is released at the closing `}` | `Stmt.locks L hr body` with `hr : ∀ M, Res.held M ∈ Λ → rang M < rang L`; theorem `sperre_steigt`, **`keine_verklemmung`**: two bodies each holding one lock and each deriving a `locks` on the other's do not exist — `rang L1 < rang L2 < rang L1` |
| `locks shared L blk` | a second witness kind on the same lock: `Held(L, shared)`; a write under it is not derivable | a second `D.Lock` value paired with `L` in `D` (SUGAR) |
| `held <= n ops`, `shared held <= n ops` | cost bounds — the emitter's, §16 (7) | none |
| `masks irqs` | the state the lock establishes; `H102` reads it against `via idt` entries — a statement about two bodies, §16 (1) | none (declaration fact) |
| `rcu D protects { T } reclaims p` | `observes D` is a **lock without rank** whose witness the reads of `T` require (`H009`); a write of `T` requires a real lock in addition (`H010`); `reclaims` names the return site, which must stand under the writer's lock and not in `observes` (`H011`/`H012`) — all four as `braucht` lists | `D.Lock` (rank `0`, never compared: `observes` derives no `locks` inside it) + `D.braucht`; the **grace period** is an `assume` |
| `observes D blk` | | `Stmt.locks` on the RCU lock (SUGAR) |
| `atomic A : τ publishes { p, q } release` | a global whose writes carry the payload; `V001`–`V004` (every publication has an `awaits` with the **same** set) as shape («SG-13») | `D.Glob`, `D.nutzlast g` |
| `A = e publishes { p, q };` | `{ p, q } = payload(A)`; `writes A` | `Stmt.publish g e payload hp hw hL`; theorem `publish_paart` |
| `let x = A awaits { p, q };` | the same set | `Block.awaits`; theorem `awaits_paart`. The awaits-then-act gap (a load that rebinds clean and is never revalidated) is named in §16.2 item 10 |
| `let x = A exchange update(v) { … } …;` | read–compute–write as one statement | `Block.exchange` |
| `acquire` `release` `seq` `relaxed` | the memory order — **the meaning of the publication is the memory model**, assumption A10 (`assume c11_release_acquire_*`), §16 (2) | none |
| `observed by a` | the other side is the assumption `a` | `D.Annahme` |
| `group G over { T, U } { invariant I }` | `I` has carriers `T` and `U`: owed by every function that writes either («SG-10»); `U003` (a function writing two carriers holds all their locks) is the `braucht` of each access, `U005` (two ranks equal) is `keine_verklemmung`'s premise, `U006` (leaving between the writes) is `schuldet` at every `return` | `D.Inv` with `traeger = [T, U]` |
| `concurrent { f, g }` | the declared-concurrent bodies («SG-23»): pairwise non-interference over the transitive hulls — shared writes fall (`W001`), undeclared overlapping roots fall (`W002`), incomplete hulls refuse (`W003`) | `Nebeneinander` premise in `Wettlauf.lean` — what stands in no set never runs concurrently. The joint run of N declared bodies is `GemeinsamerLauf` (`InterferenzAllgemein.lean`): one world chain, each step in its own frame, every pair declared; lock-shared carriers carry an invariant each (`TraegerInv`), and `AllgemeinStabil` proves it: sequentially valid assertions survive to the last chain world (shared-side preservation per step assumed, entry validity at the chain head). Reads already overlap freely under W001 (only writes need the lock); the stable-reads shape below names why they stay stable |
| `accumulates` (§1) | a global plus a generated `merge` assignment; `per cpu N` is the cell table | SUGAR |

**What the discipline proves — over interleavings.** Every
access to a carrier derives its guard, every `locks` derives its rank, every publication
derives its pairing — properties of one derivation. The semantics writes a **trace**: the
world carries every access with the static Λ of its site and the locks dynamically held, and
every `nimmt`/`gibt`. `exec_spur` proves that every event a body leaves behind
carries its guards, holds every lock its Λ names, takes no lock twice and none out of rank,
and that the trace stays consistent. `Wettlauf.lean` then takes **any interleaving** of such
traces and proves:

| theorem | statement | premise beyond the traces |
|---|---|---|
| `kein_wettlauf` | two accesses of different threads to one table are ordered by happens-before (program order, and `gibt L` before `nimmt L`) | (W3) a lock excludes: whoever takes `L` takes it while no other thread holds it — what a lock IS, the promise of the lock primitive (a foreign body); (W4) a mark is in one thread — linearity, no statement moves a mark across threads; (W5) an unshared carrier belongs to one thread — `shared` |
| `kein_wettlauf_global` | the same for a global, **or the global is `atomic`** — and then the machine orders it (A10, `hardware (sichtbarkeit)`) | the same |
| `keine_ueberkreuzung` | no thread takes `L2` holding `L1` while another takes `L1` holding `L2` — the wait chain a deadlock needs has no beginning | none: it is `keine_verklemmung` over runs |

**There is no third case.** A conflicting pair of accesses is either happens-before ordered, or
on an `atomic` — whose ordering is the memory model, a named hardware assumption. The remaining
premise is (W3), booked where the lock primitive is booked.

### Per-form atomicity — which emitted forms are single accesses

Section 11 proves properties of derivations: every access derives its
guard, every publication derives its pairing. A form is admitted as
tear-free only when it lowers to a single machine memory access, which no
concurrent observer can tear; admission is never free, and each admitted
row carries its price. A sequence form is refused as self-sufficient and
names the exact guarantee that redeems it. Only lock-prefixed instructions
are atomic read-modify-write; a single non-locked read-modify-write
instruction is one instruction with two observable halves, a sequence in
consequence, not an atomic form. Machine shapes are named per target-table
row and per optimisation level; a port names its arch and re-checks the
atomic rows.

Admitted — single access, with price:

| form | Gabbro source | machine shape | price of the admission |
|---|---|---|---|
| slot plain assign | plain assign to a slot field | single narrow store | aligned narrow store; one non-torn write, no ordering claim beyond it |
| shared global plain assign | plain assign to a static global | single 8-byte store | eight byte alignment; one non-torn write, no read-modify-write atomicity, no ordering |
| atomic compare-exchange | exchange with declared ordering | single locked compare-exchange | the declared ordering itself |
| release store and acquire load | publishes store and awaits load | single narrow store and load | the declared memory order; weakly ordered targets need the fence their row names |
| lock take and release | locks block entry and exit | one call instruction per op | atomicity lives outside the unit: the body is foreign |

Refused as self-sufficient, with consequence:

| form | Gabbro source | machine shape | guarantee needed | what breaks without it |
|---|---|---|---|---|
| slot compound assign | compound assign on a slot field | load, operate, store, or a single unlocked memory-operand instruction | exclusive access; the atomic form is the upgrade path | lost update under concurrency |
| guarded compound assign | compound assign inside a guard | load, operate, store triple | exclusive access; the guard sits beside the sequence, never merges it | the same lost update; the guard refines when the sequence runs without merging it |
| relaxed merge-add | accumulates report path | load, add, store sequence | single-writer-per-cell | concurrent writes to one cell tear; mid-sequence reads see the middle |

Volatile register access carries no verdict here; the `fluechtig` row is
carried as an axiom by name.

### Stable reads — the read half beside the write half

A carrier that no declared-concurrent body writes is read-only shared
data, and every concurrent read of it is stable: the foreign frame never
touches it, so disjointness holds by absence of writes, not by lock. The
pair check refuses overlapping shared writes and lets shared reads
overlap freely — and the stability theorems say why: a foreign step in a
disjoint frame preserves every assertion that reads only its own frame.
The config-table shape is the standing instance (dispatch tables,
capability tables, calibration constants, filled before the concurrent
set starts and written by nobody inside it). What the shape costs is
stated beside it: the read-only claim is a whole-set claim, so adding a
writer anywhere in the set moves the carrier out of this subsection and
under a lock, an atomic, or a pairing rule. The model forms are
`RequiresLiestIn`, `EnsuresLiestIn`, `InvarianteLiestIn` (via hull bridges);
`LesenStabilKette` folds the whole-set claim to the last world
(`requiresStabil_kette`, `ensuresStabil_kette`, `invarianteStabil_kette`).

Contract reads stay inside the frame: `requires`/`ensures`/`invariante`
evaluations read only their frame (`haengtAb_requires_bei_Lesen`,
`haengtAb_ensures_bei_Lesen`, `haengtAb_invariante_bei_Lesen`), and a
foreign step disjoint from it preserves the verdict on both sides. Lock-
shared carriers are excluded here by construction (ordered by
happens-before, not preserved by stability); the footprint direction for
abstract assertions stays a premise.

### `concurrent`, `effects`, `shared` — from declaration to computation

The three declarations that feed the closed-world check arrive computed,
not transcribed. `effects { writes T }` is the footprint source: per body,
filtered over the declared carrier domain, it IS `Bau.schreibtFn` — a
function without `effects` is already a compile error, so the source is
total. Direct calls (`f(…)`, `let x = f(…)`, `… else …`) are the edge
source: they ARE `Bau.ruft`, restricted to the declared function domain.
`concurrent { … }` members resolve to thread numbers over the entries and
ARE `Bau.neben`. What the computation drops (a call outside the domain, an
effect outside the carriers, a pair outside the entries, any indirect or
foreign call) the checker REFUSES — the fidelity shapes state exactly
that. Unknown carriers count as `shared`: the loud direction, demanding
the guard. The model forms are `bauAus`, `bauLaufSpiegel`, `kantenTreue`,
`fussTreue`, `paarTreue`, `paarVoll`; premises consumed: `Geteilt.Bau`/
`BauLauf`/`traegerBis`, `Nebeneinander`.

### Memory access statements

A statement that reads or writes one cell of an owned region names its order:

```ebnf
statement += "mem" ( load | store | swap | cas | fetch_add | await | publish | fence ) ;
load       = "load" ident ":" type "=" region "," index "," mode ";" ;
store      = "store" region "," index "," value "," mode ";" ;
swap       = "swap" ident ":" type "=" region "," index "," value "," mode ";" ;
cas        = "cas" ident ":" type "=" region "," index "," expected "," new "," mode ";" ;
fetch_add  = "fetch_add" ident ":" type "=" region "," index "," amount "," mode ";" ;
await      = "await" ident ":" type "=" region "," index "," marker "," mode ";" ;
publish    = "publish" region "," index "," value "," mode ";" ;
fence      = "fence" mode ";" ;
mode       = "na" | "rlx" | "ra" | "sc" ;
```

`region` is the name of an owned-region local, `index` and `value` are integer
expressions. `mem load x : T = r, i, m;` evaluates `i`, reads one cell of `r`
in mode `m` and binds the value read to `x` at the written type `T`;
`mem store r, i, v, m;` evaluates `i` and `v` and writes one cell of `r` in
mode `m`. `mem swap x : T = r, i, v, m;` evaluates `i` and `v`, atomically
writes `v` into one cell of `r` in mode `m` and binds the value read to `x`
at the written type `T`. `mem cas x : T = r, i, e, v, m;` evaluates `i`, `e`
and `v`, atomically writes `v` into one cell of `r` in mode `m` when the value
read equals `e`, and binds the value read to `x` at the written type `T`. An
update needs an atomic mode: `na` is refused for it by the checker. The modes
are the four of the memory model: `na` the plain access, `rlx` the relaxed
atomic, `ra` the release-acquire atomic and `sc` the sequentially consistent
one. `mem fetch_add x : T = r, i, a, m;` evaluates `i` and `a`, atomically adds
`a` to the value of one cell of `r` in mode `m`, writes the sum back and binds
the value read to `x` at the written type `T`. The head word `mem` is reserved;
the words after it are unreserved. `mem await x : T = r, i, k, m;` observes one
cell of `r` in mode `m` until it sees the signed marker `k`, then binds the
value observed to `x` at the written type `T`; the publication extends the same
form without reserving more. `mem publish r, i, v, m;` evaluates `i` and `v` and writes `v` into one cell of `r` in mode `m` as a release publication; it binds nothing.
`mem fence m;` orders in mode `m`: a fence accesses nothing and binds nothing; its
class is `zaun`.

Each form elaborates to one access instruction (`Befehl.zugriff`) at the end
of the evaluated operands; the write footprint of a store or an update is its
region, a load writes nothing, a fence accesses nothing. The registry carries the nine frame statements
for the constructor; the joint satisfiability exhibits a load and a store
stepped from canonical initialisation.

---

## 12. Hardware assumptions and axioms — **load-bearing, not trimming**

```ebnf
assume = "assume" ident [ "arch" ident ] string
         ( "falsifier" ident | "unfalsifiable" string ) ";" ;
axiom  = "axiom" ident "(" [ params ] ")" [ "->" typeexpr ]
         [ "requires" pred ]                                    (* G2 *)
         "effects" "{" efflist "}"
         ( "falsifier" ident | "unfalsifiable" string ) ";" ;
```

```gabbro
assume vtd_te_effective
    "GCMD.TE switches translation on; DMA without a context entry faults."
    falsifier probe_vtd_te;

assume dma_visibility_in_order arch x86_64
    "Two volatile accesses in program order become visible to the device in that order."
    falsifier probe_dma_order;

assume x2apic_two_step
    "EN and EXTD in one write is a forbidden transition."
    unfalsifiable "qemu64 has no x2APIC";

axiom write_cr3(p: Pa) effects { writes tlb, writes active_table } falsifier probe_cr3;
```

**`arch` at an assumption is OPTIONAL** («B40»): an assumption about a timer holds on every
machine this unit targets; one about caches, barriers or register semantics names one
architecture, and `A005` holds the name against a declared `arch`. **Three classes, and the
third does not exist syntactically:** *falsified*, *not falsifiable* (with a reason), *not
run* — the absence of both statements, a compile error.

**The assumption set is emitted into the artefact** ("proved under A1…An") as a **set of names
with a class**. The promise is relative, and that stands in the artefact instead of in a
footnote: *memory-safe under A1…An*.

**Attributes and Lean — this is where `hardware` comes from.**

| spelling | reading | Lean |
|---|---|---|
| `assume a "…" falsifier p` | a **named** assumption; the grammar makes sure it is named at every site that rests on it (`progress`, `retires`, `observed by`) | `D.Annahme`; `Hardware.fortschritt a` |
| `axiom x(params) -> τ requires p effects { … } falsifier q` | a **foreign body**: the machine acts (H1, the `Orakel`), the answer is held against `τ`; `requires p` is a `pruefung` before the call (SUGAR); the axiom's `writes` ⊆ the caller's | `D.Ax`, `Orakel.wirkt`; `Stmt.axiomCall`, `Block.bindAxiom` → **`hardware (annahme a)`** |
| that an axiom writes **only** its `effects` | **an assumption, not a theorem** — the premise `RahmenO` of `exec_rahmen` | `RahmenO O` |

> **The axiom layer is the largest unproved surface of the language** — larger than the
> compiler — and therefore countable and ratchetable. In the theorem it is exactly the
> parameter `O : Orakel D`, and `#print axioms` shows that nothing
> else was assumed.

### 12.1 `syscall` — the user side of a system call

What follows is the surface of `LANGUAGE.md` §16 («SS-1»), written as grammar,
named checks and one example. Every `syscall`
item is held against its own shape -- register map, errno decoding, machine and
counterpart. The example block is an excerpt (`…`), not a
translation unit.

Syscall number `56` is reserved for generated thread startup. Gates bound to
`exit` (`60`) or `exit_group` (`231`) must declare `-> never`.

**The checks** — each names the passes of §1 it mirrors (`G4`, `G7` at
`entrydecl`; `A005` at `assume`). The `syscalldecl` production whose lines
they point at stands in §1 beside `entrydecl`.

* **arch** — the `arch` after `abi` is held against a declared `arch`, as for
  `assume` (`A005`). A syscall for a machine no `arch` declares is refused.
  **`x86_64` and `aarch64` are open** (`A006` refuses every other machine).
* **register map** — `regs in` / `regs out` / `clobbers` carry the same checks
  as `entry` (`G4`, `G7` at `entrydecl`): the in-registers are pairwise
  distinct (`N063`), no out register is clobbered (`N064`), every parameter is
  bound exactly once (`N065`), and every named register is a general register of
  the declared `arch` (`N066`; the sixteen x86_64 ones, or the aarch64 set); `clobbers` may be empty.
* **error map** — `errors` is a total map from the errnos the contract admits
  to the declared reasons (`or R`): every admitted errno has exactly one arm,
  every target is a case of the declared channel (`N067`). The decoding is
  generated; an errno outside the table is `hardware (annahme a)` — the kernel
  answered outside its contract.
* **a REGION answer** (memory from outside comes as a region, never from a
  number) — `-> ptr<normal, …> u8 or R`:
  the word zero is `hardware`; without the `or R` channel the declaration is
  refused (`C186`). The contract names the extent —
  `ensures n <= lenof(result)`, over the gate's parameters — and a `let … else`
  that binds the answer to a name bound once and never assigned carries it:
  every index through the name is held against it (`N571`), and so is every
  length it is passed with (`N463`). No expression turns a number into a
  pointer (`M140`). Machine G has no byte pointers (`LG002`).
* **`assume … falsifier …` or `kernel <path>`** — with `kernel`, the call is
  paired with a Gabbro kernel's dispatch `entry` for the same `number` and no
  assumption is named (refused as `N068` until the pairing check lands); with
  `assume`, the per-call assumption is named with its falsifier, as for a
  device (`N004`/`N005` shape).
* **`costs <= n ops`** — the declared cost of one call through the gate. A
  call counts it on top of the dispatch step (`1 + fa`, never zero); without
  a countable promise the declaration falls (`N322`), no bounded loop can
  host a call through it, and a caller with a cost promise meets `K003` over
   it. A promise about the kernel, like `costs` at a gate — counted.
* **buffers: `requires x <= lenof(p)`** — a
  parameter that points at numbers is a buffer the kernel moves BYTES
  through: it points at `u8`/`i8`, and the gate bounds it by a clause
  `requires x <= lenof(p)` (or `<`) over one of its integer parameters
   (`N464`). A pointer parameter that points at numbers beside a length
   parameter is held to the same clause; a lone object pointer with
  no length beside it is one object, not a transfer. `lenof` of a pointer
  parameter is the number of elements the
  caller's object holds from the pointer on. At every call, of any callee,
  the clause is decided (`N463`): an array passed for `p` bounds the range of
  `x`'s argument by its length where it decays; a forwarded pointer must be
  the caller's own parameter under the caller's own clause. A kernel that
  finds the end of its data by a terminator (a path read up to its NUL) owes
  that as a named caller obligation in the contract — `examples/149`:
  `spec fn path_nul_terminated`, required by the gate and counted `V` at
  every call; where the program builds the buffer itself the checker decides
  it (`N507`: a proved `buf[L-1] = 0` store, an untouched zeroed buffer, or
  forwarding under the caller's own clause).
* **`stack r` + `child { … }`** — the checked clone handoff.
  The `stack` clause names the handed-stack register AS a stack — the one
  clause that may claim stack-ness, between `regs out` and `clobbers`, at
  most once (`N447`); it names a register bound in `regs in`, kept out of
  `clobbers` and out of `regs out` (`N446`). The `child` block is the child
  path: it never returns into the caller's frame (`N448`), never falls
  through past the block (`N449`) and runs behind a call of a gate claiming
  a stack that dominates it, one call per region (`N450`). It is a thread of
  its own: no `child` inside `locks`/`observes`/`breaking` or
  under `requires Held` (`N456`), and every carrier its path or its callees
  touch that anyone writes is guarded, atomic or per-core (`N457`). The gate's number, registers and error map stay user-made in
  the declaration; the stack switch is the runtime's assumption. The
  spill-read rule (`N451`/`N452`) keeps the path off unhanded caller slots.
  A `child` outside the gate+guard+region triple is refused by name (`C185`).
  **The checker's reading assumes the lowering enters the child by jump at the
  region** (the statements between the gate call and the region are parent code)
  -- a lowering that changes `C185` keeps that or re-checks the gap.

The §1 production line says `regbind` (`ident ":" ident`, entry order) for both
maps, but the examples write `regs in { rdi = fd }` (register first, `=`) and
`regs out { rax }` (bare registers). What parses is what the examples write,
with `:` accepted beside `=` at `regs in`; a `regs out` pair has no reading
(the out value has no Gabbro-side name) and falls at the parser.

```gabbro
syscall write(fd : Fd, buf : ptr<normal, r> Bytes, len : u64 in 0 .. MAXLEN)
    -> u64 in 0 .. MAXLEN or IoError
    abi linux arch x86_64 number 1
    regs in  { rdi = fd, rsi = buf, rdx = len }
    regs out { rax }
    clobbers { rcx, r11 }
    errors   { EBADF => BadFd, EINTR => Interrupted, EAGAIN => WouldBlock }
    requires Open(fd)
    ensures  result <= len
    effects  { reads buf, writes os.fds }
    costs    <= 8 ops
    assume   linux_write_contract falsifier sonde_write;
…
```

**Foreign result areas.** A target binding may declare `result area REGISTER`
immediately after `regs out { ... }`, before any `stack` or `clobbers` clause:

```ebnf
result_area = "result" "area" ident ;
sysbind     = "number" expr "regs" "in" regmap "regs" "out" regmap
              [ result_area ] { "stack" ident } "clobbers" names "errors" errmap ;
```

The register is an explicit hidden argument containing the address of a
caller-owned result area. It must be an unused request argument register;
overlap with a source parameter is refused by name. Source arguments retain
their existing order. This profile supports scalar request arguments;
combining it with the separate pointer-buffer profile is refused.

The area uses the ordinary internal value ABI: exactly `valueWords(resultType)`
64-bit words, in canonical word order. The provider must initialize the complete
value and preserve every other frame byte and all permission maps. Declared
world effects retain their original source contract. This realization is a
binding/user-logic duty, not a hardware assumption. The compiler copies the
complete value into the local binding with the ordinary value transport.

For a fallible call, the normal answer register carries only a tag: zero means
success, and a listed negative errno selects its declared reason. Unknown
nonzero tags stop with 110 before reading the payload. An infallible area
provider supplies a valid typed result under its contract; its answer register
is ignored. Without an explicit area clause, a multiword answer is refused by
name. One-word integer, Bool and capability profiles remain available.

Reference answers name cells of their nominal represented open region. Region
capabilities retain their nominal identity and canonical capability encoding.
Freshness and disjointness remain obligations of the binding's source contract;
the clause introduces no integer-to-pointer conversion or implicit region storage.

*Lean:* a `syscall` declaration is an `Ax` with `sysabi` (number, register
map, clobbers); the answer type is the sum `ok value | reason r`, filled by
the generated errno decoding; `einpassen` holds the raw answer against it.
Ghost OS state (`os.fds`, …) is tables the semantics treats like any carrier.

### 12.2 `profile` — the one hardware profile, and what libraries require

The main program declares the profile: the one set of hardware
assumptions the whole program runs under. A library does not assert
assumptions; it requires profile entries, by reference to the declared
assumption, never by a copy of its text. Linking refuses a library whose
requirements are not in the profile — consistency is a subset check
against one set, decidable and cheap.

```ebnf
profiledecl     = "profile" "{" { profileentry } "}" ";" ;
requiresprofile = "requires" "profile" "{" { profileentry } "}" ";" ;
profileentry    = ( "arch" | "rounding" | "fp_contract" | "memory_model"
                  | "interrupt_routing" | "environment" ) ident ";"
                | "assume" ident ";" ;
```

```gabbro
assume gpu_progress
    "The GPU retires one work item per clock."
    falsifier sonde_gpu_tick;

module gpu::spirv {
…
requires profile {
    arch x86_64;
    fp_contract off;
    assume gpu_progress;
};
…
}

profile {
    arch x86_64;
    rounding nearest;
    fp_contract off;
    memory_model c11;
    assume gpu_progress;
};
```

**The checks** — each names what the declaration carries, plus the five
things only a profile can fail:

* **one profile** — at most one `profile` block per unit; the second falls
  (`N219`). Two profiles are two sets, and merging them silently would hide
  exactly the conflict below.
* **key agreement** — two keyed entries with one key and different values
  are refused at the block itself (`N215`), in `profile` and in `requires
  profile` alike. Duplicates with one value are silent: a set holds them
  once.
* **same name, same content** — an `assume <name>` entry references the
  declared assumption; where two declarations under that name carry
  different statements, the reference is ambiguous and falls (`N216`). A
  reference naming no declared assumption falls beside it (`N219`).
* **linking** — every requirement of every library stands in the program's
  profile with identical content (`N217`): a keyed requirement needs the
  key with the value, an `assume` requirement a profile reference to a
  declaration with the same name and content.
* **platform** — `fp_contract` other than `off` contradicts the float
  prelude, which binds `-ffp-contract=off` for every compiler
  (`LANGUAGE.md` §3.4); an `arch` the unit never declares contradicts the
  declared machines (`N218`). Without declared machines nothing is
  refused — a unit with no machine named constrains no machine.

`environment linux;` selects the ticket lock's private futex WAIT and WAKE-all binding;
`environment freestanding;` selects a syscall-free spin retry on the serving ticket. `environment`
is contextual inside a profile, not a reserved identifier elsewhere. Both bindings retain the same
FIFO ticket order and lock safety. `--environment linux|freestanding`, when supplied,
must agree with the source profile; without either declaration the Linux binding
is selected. This binds lock waiting only; other image facilities retain their own checked bindings.

**The manifest** lists every keyed profile entry and
every requirement with its library and the calls relying on it.

| spelling | attribute | Lean |
|---|---|---|
| `profile { … }` | the ONE assumption set of the program theorem | `Profil`, `Profil.gut`, `profil_modell` |
| `requires profile { … }` | the library's requirements as name references | `Bibliothek`, `Profil.bindet`, `bindung_fuegt_nichts_hinzu` |
| `arch x86_64;` etc. | a keyed mode assumption: key plus value | `AnnahmeEintrag.modus`, `istModus` |
| `assume a;` | the declared assumption, referenced, never copied | `AnnahmeEintrag.frei`, `anforderungEintrag` |

*Lean:* the program theorem takes one assumption set, the profile; a
library's set is required to be a subset, so linking adds no premise. For
keyed mode assumptions the profile induces its own model
(`modusVonProfil`).

---

### 12.3 `target` — system calls as named variables, bound per kernel

A gate need not carry its kernel in its own text:
`abi linux arch x86_64 number 1`, the register map, the errno map, the named assumption.
A gate can name a **variable** instead, and ONE statement elsewhere
binds it for a kernel:

```gabbro
syscall sys_write;                                   // the variable

syscall write(fd : u64, buf : u64, len : u64) -> u64 or IoError
    via sys_write                                    // no number, no registers here
    requires len <= 1024
    ensures result <= len
    effects { pure }
    costs <= 8 ops;

target linux_x86_64 abi linux arch x86_64 {
    sys_write = number 1
        regs in { rdi = fd, rsi = buf, rdx = len }
        regs out { rax }
        clobbers { rcx, r11 }
        errors { EBADF => BadFd, EINTR => Interrupted }
        assume linux_write_contract falsifier sonde_write;
}

target metal abi metal arch x86_64 {                 // the bare-metal image's kernel entry
    sys_write = number 1
        regs in { rdi = fd, rsi = buf, rdx = len }
        regs out { rax }
        clobbers { }
        errors { EBADF = 9 => BadFd, EINTR = 4 => Interrupted }
        assume metal_kernel_contract falsifier sonde_metall_systemruf;
}

target linux_x86_64;                                 // the active one
…
```

**What a binding carries** — exactly the target-dependent half of a gate: the number, the
register map (`regs in`/`regs out`/`stack`), what the kernel destroys (`clobbers`), the
error convention (`errors`, with an explicit errno number where the kernel numbers it
differently from the reason case), and the named assumption with its falsifier. **What the
gate keeps** — its parameters, answer, `or R` channel, `requires`/`ensures`, `effects`,
`costs`: the contract the program relies on, the same for every kernel.

The build accepts `--testbuild` alongside `--arch` and `--target`; it selects `when TESTBUILD` items before name resolution (shipping selection is the default).

**The active target** is `--target T` (or `GABBRO_TARGET=T`) when given, else the one
`target T;` selection, else the one block name. The Lean parser fills every `via` gate from
the active binding before any pass runs, so every
pass and the exporter read an ordinary gate. `progress V` over a variable
names the assumption the active target binds for it.

**The checks** (`N562`-`N567`):

* `N562` — `via V` names a declared `syscall V;`, and no second gate uses `V`;
* `N563` — EVERY target binds every variable a gate uses (switching never meets an
  unbound gate); a `via` gate in a unit with no target falls here too;
* `N564` — a binding names a declared variable, once per target;
* `N565` — the active target is determined: one selection or one block name; a selection
  (or `--target`) names a block; one name is one ABI;
* `N566` — a different target is a different named assumption: two targets never bind one
  variable under ONE assumption, and no `progress` clause names an assumption a target
  binds (it would keep resting on it under the other target);
* `N567` — a unit with targets writes no literal gate;
* every binding of an INACTIVE target is filled into a copy of its gate and held to
  `N063`-`N068`, `A006` and `N004`/`N005` like the active one;
* `N568` — linking: two units call ONE kernel (the same active target, or literal
  gates of the same ABI) — linking is claimed only under the same hardware assumptions.

**The templates** admitted for a binding are (`C182` refuses every other pair):
`abi linux arch x86_64` executes `syscall` (destroys `rcx`, `r11`),
`abi metal arch x86_64` executes `int $0x80` into the image's kernel entry
(the vector-0x80 slot hands the saved frame to the image's kernel service
`metall_systemruf`; or the program's own `entry … vector 0x80` takes the slot), which
destroys nothing but `rax` and memory. Both answer `-errno` in `-4095..-1`. A target
with its own trap instruction and convention needs its own named template.

**Not claimed:** variables and targets are unit-global names (a module path does not scope
them); the template rules run for the emitted target only.

## 13. `check` — the linear checking obligation

```ebnf
check = "check" ident "{"
          "claim"        string
          "measures"     placelist
          "gates"        identlist
          "can_fail"     block
          [ "floor"      predlist ]
          [ "counterprobe" string "expects" ident ]
        "}" ;
```

The compiler generates a `linear ghost Duty(ident)`. **Four compile errors fall out of
M1/M2/M3, not out of special rules:** `gates` missing → the obligation is never consumed;
`can_fail` missing → likewise; a quantity under `measures` that the **measured path** writes →
write right; a one-sided threshold without `floor` → the quantity has no range. `expects` names
an **external** probe that belongs to exactly one obligation (`N024`). Since «TB» a `check` can
stand under `when TESTBUILD`.

*Lean:* a `check` is a **mark**: `D.Marke` `Duty`, produced by the `check` (a generated function
with `allocs Duty`), consumed by the functions `gates` names (`consumes Duty` in their
signature). That is the whole construct — the linear discipline of §6 («SG-6») does the rest,
and *"the obligation is never consumed"* is *"`return` with a mark in Λ that `allocs` does not
name"*: not derivable.

---

## 14. Boot and checked machine access

Assembly bodies, `prim fn`, `raw fn`, `entrust` and `extern fn` are refused. Their words
remain reserved only to report one dedicated diagnostic per form. There is no
same-address-space foreign code: in-image bindings are ordinary Gabbro functions.
Foreign code runs only outside the address space, attached through a channel to a
pinned catalogue row selected by name — a process or guest, a socket or pipe, or a
lent region with a protocol. The selected row supplies the service contract; a program
never writes one. A fault in foreign code delivers only wrong answers through the
channel and never breaks a guarantee. Machine access uses the checked
language constructs described in [LOW-LEVEL-SYNTAX-PLAN.md](LOW-LEVEL-SYNTAX-PLAN.md).

| refused form | refusal | poison probe |
|---|---|---|
| `= asm { … }` | `N594` | `1488-assembly-refused.gab` |
| `prim fn` | `N595` | `1489-prim-function-refused.gab` |
| `raw fn` | `N596` | `1490-raw-function-refused.gab` |
| `entrust` | `N597` | `1491-entrust-refused.gab` |

`entry`, `boot`, `axiom`/`assume`, `syscall` and device registers remain language forms.
Boot phase marks use the ordinary linear ownership and stage discipline. A retirement clause
consumes its named mark and carries its declared mapping obligation and falsifier; it grants
no unchecked access to a numeric address. Unsupported machine constructs are refused until
model rules and verified lowering exist. There is no instruction-text escape hatch.

---

## 15. What deliberately does not exist

`while` · `for` · `goto` · `union` as reinterpretation · preprocessor · implicit conversion
(the widening of a range is an **attribute**, «SG-1») · `void*` · pointer arithmetic · **the
address of an expression** · non-exhaustive matching · exceptions · inheritance · reflection · GC ·
assignment as an expression · forward declaration · self-hosting · user-defined quantifier
domains · recursion in `spec fn` · hand-written lemmas · **the braced compound literal** (`P037`)
· **migration between format versions** · **signed division** («SG-3»: `narrow` to `0 ..`
first) · **a `forever` without `progress`** («SG-11») · **an `else` that falls off** («SG-5») ·
**a `state` write that is not a declared transition** («SG-19») · **a register access against
its class** («SG-15») · **a publication without its declared payload** («SG-13») · **a second
ownership mark for a carrier** («SG-9»).

Each of these is an **absence of a constructor** — not a refusal a pass issues, but a term that
cannot be written. Example: `x / x` — `.div` demands `1 ≤ 0`.

---

## 16. What the theorem says — and what it does NOT cover even with this syntax

The goal is stated in `PERFECT-MODEL.md`; the model in `core/` proves it.
What follows, in the language of this file: the theorems (§16.1); the premise
classes, with the surface construct or checker rule behind each decidable
premise (§16.2); and what the theorems do not cover (§16.3).

### 16.1 The theorems

**`ziel_ort_geraet`**. Over machine G —
no bare lock steps, every memory step carrying `HeldGenau`, every live frame's
static holdings held by its thread (`rufG_haelt_statisch`) and
two threads never holding one lock (`exklusivG`) — every machine
reachable from the start machine satisfies `vertragAmOrtG`: at every `eintritt`
event of every thread log the callee's `requires` holds with the logged actual
parameters at the logged entry world (`ReqAmEintritt`), and
at every `rueck` event the `ensures` holds with the logged entry world as the
`old` side, the logged return world, and the actual parameters and result
(`EnsAmRueck`). Contracts hold at their place — entry and return, with the
actual values — nothing is quantified away. Its legs are
`ziel_ort` (the loop-free, oracle-free fragment) and `ziel_ort_voll` (loops,
exits, reasons, axioms, indirect calls through `KandOk`, no register reads) —
and `ziel_ort_voll` on a register-local oracle follows from the flagship
(`ziel_ort_voll_lokal`). Axioms: `propext`, `Classical.choice`, `Quot.sound` only.

**`rennfrei_g`**. On any reachable run, a step that changes a
guarded carrier holds every guard of that carrier before the step, and after the
step no other thread holds that guard — two threads writing one guarded carrier
are always ordered through the lock. The adjacent form `rennfrei_g_nah` says two
steps back to back by different threads never both change one guarded carrier.

**`frame_schritte_beschraenkt` and `kosten_passt_deklaration`**.
On any run, a frame's own steps between its entry and its return are bounded by
a syntax-directed cost of its body — each call counting the callee's cost one
depth down (`rufTief`) or the callee's declared cost under the decidable check
`kostenPasst` over a closed function list. The Lean bound meets the checker's
number from above (`frame_schritte_pruefer`, per form). Counted are the frame's
own thread steps; other threads' steps and waiting time are not — see the
scheduler assumption in §16.2.

**The single-body legs underneath.** `zwei_fehler`: every outcome
of a body is control flow or `logik` or `hardware`, and the type has no further
constructor. `exec_rahmen`: a body under contract writes only what its contract
names, gives every lock back, and every access carries its guards in rank order.
`AllgemeinStabil` proves what the joint model consumes — context, coverage,
per-thread frame dependence and chain-head entry validity, every assertion at
the last world. Frame-bound reader assertions survive disjoint steps
(`requiresStabil_kette`, `ensuresStabil_kette`, `invarianteStabil_kette`):
ordered writes stay writes, preserved reads stay reads. The inversion theorems
(`slot_hat_waechter`, `zeiger_hat_waechter`, `bytes_in_tabelle`,
`zuweisung_hat_recht`, `sdivision_ohne_null`, `register_schreibbar`,
`transition_hat_spiegel`, `uebergang_erklaert`, `publish_paart`, `stufe_steigt`, …)
say for each site what its derivation had to carry. Every sugar is defined as a
term of the core, so it has no meaning of its own to get wrong.

| where the outcome comes from | outcome | class |
|---|---|---|
| `requires` of the callee false at the call | `logik (vorbedingung f)` | logic |
| `ensures` false at `return` | `logik (nachbedingung f)` | logic |
| an owed `invariant` false at `return` | `logik (invariante i)` | logic |
| a loop `invariant` false at a pass boundary | `logik schleife` | logic |
| the recursion does not bottom out (`decreases`) | `logik (abstieg f)` | logic |
| a `state` field is not on the pre-state of its transition | `logik vorzustand` | logic |
| an `axiom` or foreign body answers outside its declared type | `hardware (annahme a)` | hardware |
| a `forever … progress a` is not ended by the environment | `hardware (fortschritt a)` | hardware |
| a float result leaves its declared range or is not finite (the kernel IEEE model decides it) | `logik bereich` | logic |
| a register answers outside its declared type | `hardware (register r)` | hardware |
| a register answers against its declared promise (`requires` at the `reg`) | `hardware (geraet r)` | hardware |
| an `awaits` does not see the publication it pairs with (the memory model) | `hardware (sichtbarkeit A10)` | hardware |

**And there is no thirteenth row.** Index out of range, overflow, division by zero (signed or
not), an unguarded access (direct, through a pointer, through a byte view, in a quantifier, in
`old(…)`), a missing write right, a dropped or duplicated mark, a lock taken out of rank or
twice, a callee that does not declare the held set, a non-exhaustive match, a fall-off
`else`, a call with the wrong signature, a write through a read-only pointer, a byte run past
its carrier, a register written against its class, a `transition` without its mirror, a
publication with the wrong payload, a phase step out of order, a shared carrier without a
guard, a data race on a guarded carrier, a crossing of the lock order — **none of these has
an outcome, because none of these has a term or a run.**

### 16.2 The premise classes — and what establishes each decidable premise

Classes: USER (the user's own logic), HARDWARE (a named assumption), DECIDABLE (a
Bool the checker computes, with its soundness theorem), START (a fact about the start
configuration), DATA (an object, not an obligation).

| premise | class | established by |
|---|---|---|
| `KoerperGutG` — one triple per function plus caller duty | USER | the `requires` / `ensures` / `invariant` / `decreases` clauses and the `state` pre-state (§§5–8); Lean legs `hoare_call` and `rufG_treu`. It quantifies over ALL frame-respecting register-local oracles, so the sequential proof must survive register answers that change between reads — locality may be assumed, stability may not. |
| `StartGut` — every start function's `requires` at the start world | USER (boot) | the boot assignment `init` against the entry contracts. |
| `GutO` — axiom answers inside declared frames, held locks and trace untouched | HARDWARE | the `effects` of every `axiom` / `extern` body (§§1, 6, 14); the per-syscall instance from the kernel contract (`syscall_paarung`). |
| `RegLokal` — register answers from the register's device carriers, `awaits` visibility from the awaited global only | HARDWARE, named | the `device` / `reg` declarations with `mirrors`, class, and `requires` promises (§10); transfer `regLies_gleich` / `sichtbar_gleich`. |
| waiting — fair scheduling (`FairF`) | runtime assumption, named | the waiting bound `GabbroZielWarten` (`wartezeit`) holds under the fairness window `F`; the hold time of every section is no assumption: it follows from the checked hold bound (`lock L … held <= N ops`, §11, `K002` as the model Bool `haltPasst`) by `haltezeit_aus`. |
| `programmImFragmentG = true` — every body in the widened `gOk` fragment | DECIDABLE | all forms including loops, exits, reasons, axioms; indirect calls only where `KandOk` holds (every function of the pointer's signature keeps its contract carriers in the caller's footprint); register reads only with their device carriers in the footprint. Soundness: `programmImFragmentG_ok`. |
| `fussOrtGB = true` — every widened-footprint carrier guarded by a signature lock or written by none | DECIDABLE | the footprint covers direct callees' contract carriers and read registers' device carriers; surface: `effects { writes T }`, the `requires Held(L)` signature lock sets, `H007` guard-per-access, `W001` / `W002` concurrent-write refusal. Soundness: `fussOrtGB_ok`. |
| `StartExklusiv` — no two start threads share a signature lock | START | the `concurrent` member list against the entry functions' held sets (§11); decidable for constant assignments (`audit_startExklusiv_const`). |
| `kostenPasst = true` — every body cost fits its `costs` declaration over a closed list | DECIDABLE | the `costs <= n ops`, `bounded`, `per_pass bounded` clauses (§§6, 8); checker `K001` (declared costs hold), `K006` / `K007` (loop bounds), `K008` / `K009` (recursion measure), `K005`; Lean `kosten_passt_deklaration` with correspondence `frame_schritte_pruefer`. |
| `hvoll`, `e0` — the member list is complete; the declaration has a carrier | DATA | a finite enumeration check; a declaration-shape datum (carrier-less programs are out — §16.3). |

### 16.3 What the three theorems do NOT cover

- **Fragment edge.** `ziel_ort` covers `kOk` bodies only; `ziel_ort_voll` adds loops, exits, reasons, axioms and indirect calls but no `regLies`, `regLiesElse` or `awaits`. The flagship admits those under `RegLokal` and `fussOrtGB`. Indirect calls stay restricted to `KandOk`. Every read is a trace event; whether `ziel_ort_voll` extends to the register and awaits forms is open.
- **Carrier-less declarations.** With no table, global or lock every world has the empty trace and the replay would need an unproved determinism lemma — out of all three (`e0`).
- **Locks-block-only readers.** Footprint carriers and device carriers need a guard held BY SIGNATURE, or no writer at all. A reader that takes the lock only in a `locks` block is not covered.
- **Non-local oracles.** Without `RegLokal` the flagship does not apply (`ziel_ort_voll` stays as proved and covers no registers or awaits). `RegLokal`'s visibility half is minimal — the awaited global only; answers depending on `publishes` payload globals are outside it. G has no asynchronous device step (`GeraetSchreibt` is a shape beside the run): a register whose answer changes between reads with no write to its carriers violates `RegLokal`.
- **Waiting, termination, time.** G steps are not checker ops and not cycles. TARGET 4 (a waiting bound under fairness from the `held` declarations) is not stated. Termination is not proved: a frame may stop stepping for good (an unfreed lock, an invisible payload, a spent `passes` budget, a failed leaf, `leave` / `next` in an `else` block) — then it takes fewer steps, never more. Stuck states are not violations: G does not step, and `VertragAmOrtG` covers only logged steps.
- **Converse adequacy.** Forward adequacy is existential, against the contract-ignoring handler `rufRumpf` — never the checking `rufAt`. Calls need `Tief` depth admission; indirect calls are not done; axioms and `bindAxiom` are not simulated; `ret` under `locks` is excluded. The converse covers the loop-free, error-channel-free, axiom-free, oracle-free fragment only.
- **Lock-free sharing.** Atomic globals (`AtomarAusgenommen`) and published payloads (`PaarungAusgenommen`) are allowed races by design and excluded from `SchreibRasse`. Unshared carriers are checker duty (`PCUnsharedSep`). No non-adjacent race with explicit release.
- **Witness shape.** The `voll` witness moves one thread under `true` contracts; the `geraet` witness has no device-driven change and no `awaits`; no witness interleaves inside a critical section (the lock forbids it).
- **User-copy hazard (§3).** The region check stands beside the run and the world has no user partition — check-then-copy across the user/kernel boundary has shapes but no discharge; the validated copy is proved under the named snapshot premise only.
- **The parser.** `Syntax.lean` is a tree and this file a token grammar; the map between them is translation validation T3 — an open item below.
- **Handler scheduling (§1).** When a handler runs stays a scheduling fact (a handler is a thread in the run model); `masks irqs` is a declaration the run's well-formedness may use.


## 18. Time, order, and the last expressiveness

**What must not be left on the writer that is not logic and not a
hardware measure.** Each item below names its «SG-n», its Lean carrier, and
what the writer still owes by hand.

**The goal, repeated so the additions can be checked against it:** whoever
verifies a Gabbro program proves **only** their own logic (`requires`,
`ensures`, `invariant`, `decreases`, a `state` pre-state) and their hardware
measures (`assume`/`axiom` with `falsifier`, `progress`, a register promise, the
memory model A10) — **and nothing else**. Everything else is carried by Gabbro,
assuming Gabbro is formally verified. The model in `core/` states this, and
its `#print axioms` shows nothing but `propext`/`Classical.choice`/`Quot.sound`.

| | production | writer still proves by hand | carried by | Lean |
|---|---|---|---|---|
| **«SG-22» time split** | `deadline <= n ops arch X falsifier p` at `fn` (§6) | the `ops` number, honestly and tightly, like `costs`; the falsifier probe for the cycles on `X` | the budget (`costs`, `held <=`, `bounded`, `per_pass … ops`) is logic checked against the declaration; a missed deadline is **`hardware (fortschritt a)`** — the named environment assumption, not a silent reinterpretation of `ops`. Structural checks: the number reads (`K011`), the machine is declared (`K012`); the probe's shape, when it resolves in-unit, is held by `N056` (same tail as `retires`), an unresolved probe is a program next to the tree; `unfalsifiable` stays legal and marked, and the manifest carries `frist_<fn>_eingehalten` with the class. The Lean side names the mapping `fristAlsAnnahme` and proves nothing about time; `fristlauf_erschöpfend` mirrors that mapping by shape and proves exhaustiveness — every run is `ok` or expiry | `Hardware.fortschritt`; `fristAlsAnnahme`; `fristlauf_erschöpfend` |
| **«SG-23» payload order** | `A = e publishes {p,q};` after the writes of `{p,q}`, `let x = A awaits {p,q};` before their reads (same sets as «SG-13») | the logic of what is published | the **order** — the rule stands in the grammar (`Stmt.publish`, `Block.awaits`), with refusals `V006`/`V007` | `Stmt.publish`, `Block.awaits` |
| **«SG-24» counting** | `count k in slots of T : p` as an expression (§4) | the predicate `p` | the traversal that counts it — SUGAR for a call to the table's **generated** count function, like `ops insert/remove` (§9): `Block.bindCall` with its `requires`; over **one** table only, a cross-table count is a `group` invariant, never a hand-maintained counter | `Block.bindCall` |
| **«SG-25» first match** | NO new syntax: bind the result into a variable before the loop, `leave` out, read it after | which match is first (the logic) | termination and the bound — still from the domain; `assignVar` plus `leave`, never a hand-threaded cursor or bitmap | `Stmt.assignVar`, `Stmt.leave` |
| **«SG-26» general option** | NO new syntax: over non-index `T` spell the two-case `tagged` sum; `match` over it is exhaustive by shape | the case split | the shape — over `index into T` it stays the carrier's index option (`Expr.some`/`none`); nothing is lost and no constructor is added for what a declaration already says | `Ty.sum`, `Arms` |
| **«SG-27» variable tails** | NO new syntax: `backed k` plus `narrow i to 0 ..< k` before the access (§9) | that the entry length check holds once | everything after: the bound as an attribute at every access (`leseBytes`/`schreibBytes` with the run's bound) — a runtime length the declaration does not know would be a hand-threaded check at every access, i.e. manual plumbing | `Expr.getBytes`, `Block.narrow` |

**What deliberately stays a hardware assumption** (no new constructor, no new
proof duty): the lock primitive's exclusion (W3), the memory-model pairing A10
(`hardware (sichtbarkeit)`), the device bus order (`assume
dma_visibility_in_order` named at the `transition` site), IEEE rounding (`assume
ieee754_round_to_nearest_even`), RCU grace (`reclaims … after grace a` naming
its `assume`, same pattern as `retires … falsifier`), IRQ arrival (`progress`
plus probe), and the whole axiom layer. The lowering is a **closed list of
forms** (`CForm`); nothing else is lowered without a ruling. Each primitive
expands boundedly, and the `ops` count is preserved across lowering.
Wall-clock and cycles never enter the logic — they enter through
`deadline` and its falsifier.

**Maximal writability without leaking plumbing.** `count` (SUGAR over a generated
call), the first-match idiom, the `tagged`-spelled option, and `backed` +
`narrow` are named idioms; `count` gets its generated function like `ops`.
`deadline` and payload order close the two time/race remainders.
No manual plumbing enters through any of them. What stays unwritable stays
unwritable on purpose: user-defined domains, recursion in `spec fn`,
hand-written lemmas, a TAL self-proof of the entry path, and the bus as seen
by the grammar (§15, §16.2).

### Expiry shapes — check at `t`, run at `t'`, expiry strictly between

A deadline names by when, in cycles on a named machine, with a probe that
can refute it. The model gives that statement named shapes: a check-use pair
with carried order, a deadline as named assumption plus probe, expiry as the
strict betweenness of check, moment and use, and an answer mapping expiry
onto `Hardware.fortschritt` (the `fristAlsAnnahme` mapping, mirrored by
shape). Time never enters as wall-clock — a moment is a step index. Endpoint
coincidence is `ok`, not expiry; every run is `ok` or expiry, no third
outcome. Each deadline carries the fourfold linkage (clause, falsifier,
manifest entry, register row). Time stays a hardware outcome.

---

## Open items

- **The parser from this grammar into the model tree** — translation validation:
  the token-to-tree map needs a certificate, so the handwritten parser leaves
  the trusted base. Every production must map to its constructor or be named
  as unmapped.
- **The `owner` producer** — the first mark is minted once, by a single
  foreign body returning the mark without taking it (a named assumption, like
  every foreign body); the single mint executes exactly once (one static site
  outside every loop, in a root nothing calls, started at most once,
  `D268`); it travels by linear handoff, and every access to the table, read
  or write, holds it (`D267`, reads through the `E010` walk). `D026` refuses
  the incomplete story (no minter, no mint execution, or a minter no guarded
  access exercises). Borrowing the mark back across a call is refused:
  `consumes` plus `allocs` for an owner mark is move-only.
- **The user-memory region check** — the validated copy is proved under the
  named snapshot premise, but the region check stands beside the run: no range
  check inside the run, no user partition in the world (§16.3). Until both
  stand, check-then-copy across the user/kernel boundary has shapes but no
  discharge.
- **The lock hold bound** — `held <= N ops` (`lockdecl`, §11, `K002`) is the
  model Bool `haltPasst`; the hold time of a section on every run follows from
  it (`haltezeit_aus`), and the waiting bound `GabbroZielWarten` takes it
  instead of a hold-time premise. Fair scheduling (`FairF`) stays a named
  runtime assumption.
- **What is not covered — named, not forgotten:** the seam CPU ↔ device has
  no mechanised model; the entry path has no downstream prover; liveness and
  progress fall under no mechanism except the named assumption
  (`hardware (fortschritt a)`). The full list is §16.3.

---

## 19. Program composition — in what order the contracts stand

A program is a **body table**: one row per routine with its callees, its
optional `decreases` measure, and its loop identifiers — plus, per routine,
the environment entry that runs the body (`Runs`: where the body ends, the
environment answers with exactly that state and value). The claim is that
both environment premises of the safety theorem are theorems over this table:

| premise | theorem after composition | induction |
|---|---|---|
| `UmgebungOK` (every declared callee keeps the world and answers per its signature) | `umgebung_ok_of_runs` | topological order where acyclic, measure where cyclic |
| `SchleifenOK` (every registered loop keeps the world and its scope) | `schleifen_ok_of_runsloop` | index list of the loop (`iterate`) |

**Acyclic part — no measure needed.** Where the call graph below a routine is
acyclic, callees precede their callers in a topological order and contracts
are proved innermost first: a leaf meets its duty directly, a caller closes
each call site with the already proved callee contract. The induction is over
the graph order, which is well founded because the fragment is finite and
acyclic.

**Cycles — `decreases` or refusal.** A cycle cannot use the order above: no
member precedes the others. Every member of a cycle must therefore carry a
`decreases` expression, and the induction is over the measure, not the graph —
the `RecursionCycleCarried` shape: where the environment
runs every body and every duty holds under the bounded contracts of all cycle
members, every member holds its contract. A cycle with a member edge that
carries no `decreases` is not composed; it is refused (`K008`/`K009` on the
checker side, an undischarged bounded duty on the model side).

**Loops — one pass per index.** A loop runs as a sequence of passes over an
index list (`iterate`); each pass preserves the world and the scope under the
invariant, `leave` ends the visitation early. Recursion through a loop body
nests the inductions in a fixed order: the measure induction outside, the
loop rule inside.

**Foreign bodies stay hypotheses.** `extern` services
have no row and hence no duty; their contracts remain hypotheses about the
environment, threaded through rather than closed.

### Separate images including accelerator images

```ebnf
interface    = "interface" ident "{" { member } "}" ";" ;
member       = ( "entry" | "kernel" | "fn" ) ident ";" ;
image        = "image" ident "format" ( "elf" | "accel" | "module" )
               [ "for" ident { "," ident } ] [ "implements" ident ]
               "{" { member } "}" ";" ;
loadfor      = "let" ident "=" "load" "module" ident "as" ident "for" ident
               "into" ident "else" ident ";" ;
extract      = "let" ident "=" ident "." ident ";" ;
retireupd    = "update" "module" ident "to" ident "else" ident ";" ;
retireunload = "unload" ident "else" ident ";" ;
```

```gabbro
interface render_kernels {
    kernel shade;
}
image app format elf { entry main }
image kernels format accel for amd_rdna3, intel_xe2 implements render_kernels { kernel shade; }
image storage format module implements block_driver { fn submit; fn complete; }
let k = load module bytes as render_kernels for amd_rdna3 into gs else malformed;
let code = k.shade;
update module k to bytes2 else kept;
unload k else busy;
```

The spelling carries only names; signatures, families and spaces are resolved
against the declared kernels, functions and catalogue rows. The checker decides:

- every item belongs to exactly one image (items without an indication belong
  to the image with the entry); a call into another image is admitted only
  through that image's interface, a direct call is refused;
- `implements I` requires every function and kernel of `I` with exactly the
  signature (effects, `or` channel, costs, rights, memory classes), otherwise
  refused;
- `for F1, F2` names one image per family; a family without a target-table row
  or with unsupported formats (for example an `mma` format its row does not
  carry) is refused;
- `load ... for F` takes only an image of family `F` (format and descriptor
  checked); `into gs` maps the code executable-only and only in the device
  address space after every writable mapping (CPU or DMA) has been revoked;
- `k.shade` has type `accel_code<render_kernels.shade>`; a dispatch takes only
  code and an argument record of the same kernel signature; code from
  `image.kernel(...)` and from a loaded module is interchangeable at the same
  signature;
- `update` and `unload` wait until every dispatch with old code has reached
  its fence, then unmap and flush the device translation caches; open handles
  or outstanding dispatches stay on `else busy` and `else kept`.

The link sentence covers every composition of the program with genuine modules
(CPU and accelerator) in any load, exchange and unload order; no dispatch runs
code whose region is still mapped writable; after `unload` no dispatch runs
old code. Genuineness of the bytes and platform detection are program logic
and are not checked.

The composition shapes are `def`s in the model.

## 20. Fault outcomes — named, beside the semantics, not in it

Four faults have names: `index` (index out of range), `ueberlauf` (store
outside its declared width), `nenner` (zero denominator), `gestalt` (shape
mismatch). They live in a PARALLEL outcome (`ErgebnisF`: `wert` or `fehler`)
next to `Semantik.lean`, never inside it: `eval` stays total, `exec` keeps
its two error exits (`logik`, `hardware`), and no third exit is added to
`Ausgang`.

Why the parallel outcome never faults — and that is the statement,
not a gap: a `slot` index has type `.index (count t)` and carries its range
proof with it; out-of-range is not writable. The fault arm is reachable
only through RAW data (`IndexFalle`: a table plus a bare `Int` with no
range proof) — exactly the place where the checker holds the range.

Agreement shape: no fault implies `eval` agrees (`evalF_ok`, `evalF_stimmt`
as `Prop` definitions). Falsifier shapes are DATA, not proofs: an
out-of-range index reaches `fehler .index` by definition
(`indexFalleErgebnis`), every named case its own fault (`fehlerFallErgebnis`).

Cuts: no threading through `execStmt`/`execBlock` (propagation lemmas for
`evalAll`, step sequence, loop iteration are named, not built); `evalF`
delegates every call to `eval`. The model forms are `Fehlerklasse`,
`ErgebnisF`, `evalF`, `evalF_ok`, `evalF_stimmt`, `IndexFalle`, `FehlerFall`.

## 21. The producer contract — what the lowering must uphold

The lowered image is a closed list of forms (`CForm`).
A closed list is not a contract until somebody says what upholding it
takes, per run, in checkable form. That is this section. It claims no
verified lowering: every sentence below is specified in the model as a
`Prop`-valued `def` — the SHAPE of a later proof, not the proof. The five
later sentences are named `satz_korrespondenz`, `satz_alias`, `satz_kosten`,
`satz_tafel`, and their conjunction `satz_erzeugervertrag`.

### 21.1 Correspondence — one certificate per run

Each compilation run produces a coverage certificate: one row per
evaluation site, `CorrSite = gabbroSite × cSite × form`, collected in
`CorrCert`. The lowering earns trust when four shapes hold
(`satz_korrespondenz`):

1. **Completeness** (`corrComplete`) — every Gabbro evaluation site
   appears at least once.
2. **Order** (`corrOrdered`) — the lowered sites stand in the same order.
3. **Closure** (`corrClosed`) — every lowered form in the image is a decided
   row of the table in §21.4.
4. **No additional effect** (`corrNoExtra`) — no lowered site without a
   Gabbro preimage.

The recomputer is a second program with its own pattern, not the same
code called twice; what is accepted is the mutation list, not the
existence of the checker. A deliberately displaced evaluation site must
be noticed. The common-mode failure (both tables from one text) is named,
not closed; the witness pairs of §21.5 are the only instrument against it.

### 21.2 Alias — no address arithmetic in the image

The emission generates no pointer arithmetic: no site of the form
`d->basis + 8` or `v->bytes + 4` may appear in the image. The obligation is
`AliasObligation`, the list of address-arithmetic site ids in the
image, fulfilled (`aliasKept`, `satz_alias`) exactly when the list is
empty. Every entry is a named site, counted as data, never booked as
residual risk "none". The declaration shapes behind such sites are named
in the spec (`ArithSource`). The sibling slot `zeigerIndex` is NOT
covered by ruling `index` as named: `p[i]` receives an address by index
arithmetic, and the table must say whether it means that too.

### 21.3 Cost — preservation is by carrier

The budget counts Gabbro-side steps (`costs`, `per_pass … ops`); what
happens to the number across lowering is a claim with a named carrier
(`CostCarrier`), and the carrier is data, not prose:

- `cerCo` — the preservation carrier: the lowered count IS the Gabbro count
  (`costKept`). Preservation may be CLAIMED here, once the carrier stands.
- `produktion` — the measured carrier: the count is MEASURED by
  witness pairs (`costMeasured`: `paare` pairs; zero pairs is
  not a measurement), never proved.

The Gabbro-side leg is the bounded lowering (`senkungBegrenzt` over
`Absenkung`: one primitive becomes at most `proPrimitiv` lowered statements).
`satz_kosten` conjoins all three legs. Wall-clock and cycles never enter:
same boundary as §18 «SG-22» — a deadline is `hardware (fortschritt a)`
with its probe, not a second budget.

### 21.4 The ruling table — named shapes, census slots, one status field

Every row is an `EntscheidZiel`: either a named shape or a census slot,
each WITH a `RulingStatus` (`offen` | `aufListe preis` |
`ausErzeuger ersatz`). The status field is what makes holes countable
instead of invisible; `entschieden` says when a row stopped being debt.

- The **named shapes** (`CForm`) stand admitted with the price of
  their semantics named. Two prices carry real trust and say so:
  `beschraenkt` exports the effects-promise into the lowered image's
  undefined-behaviour rules (priced option, never default), `fluechtig`
  is an axiom by name. These admissions are the TEMPLATE ruling, not
  rulings per shape.
- A **census slot** (`OffeneForm`) stands `offen` until it is ruled onto
  the list with the price of its semantics or out of the lowering with
  the price of the change. Two ways out exist: a filled template
  (`bedingtEntscheid`: the lowering writes `if (v > z) { z = v; }`),
  and a generous reading that carries its admission price (as the kept
  `unerreichbarBuiltin` site does).
- `satz_tafel` (every row decided) counts the debt: while any slot
  stands `offen`, it is false. Each unnamed form is ruled one by one,
  onto the list with the price of its semantics or out of the lowering
  with the price of the change. Deciding `?:` alone does not close the
  class: `logUndOder` is the same conditional door, and the float row
  (`floatTyp`/`doubleTyp`) is a missing row, not a missing word.

### 21.5 Witness pairs

Every table entry gets an executable witness pair: a Gabbro fragment,
the expected lowered form, the expected behaviour — run through the
target compiler and compared. With that the entry's meaning is checkable
instead of hand-trusted, and an entry without a witness pair is
incomplete. `costMeasured` counts these pairs on the measured leg.

### 21.6 The derivation certificate — validity as one equation

A certificate is a derivation term as plain data (`CertExpr` mirrors the
`Expr` constructors minus hypotheses; claimed ranges travel beside the
term). Validity is one equation: the printed claim pair equals exactly
what the table recomputes — decidable wherever the world is concrete, so
acceptance and rejection both close by decide. Soundness is the owned
direction: a valid certificate implies the judgment (`zeugnis_sound`,
`block_sound`). Forgery fails by construction: a mismatched print is
provably invalid, never merely refused. Covered: arithmetic with side
conditions (M102, SG-3, M137, width), reads (variables, globals, slots
with exact index types and recomputed guards), straight-line int blocks
with linear balance; CUT shapes for floats, options, sums, grounds,
quantifiers, `reaches`, pointer reads and `RufPasst`-carrying calls.
The printer stays trust base.

### 21.7 What this section does NOT move

- No verified lowering: the certificate is specified, the recomputer is
  a later program.
- No formal lowered-image semantics: meaning lives in the table entry plus its
  witness pair.
- `restrict` and `volatile` stay trust, priced and named.
- The admissions are template, each still owes its `?:`-style
  ruling.

### 21.8 Shared carriers carry assertions in invariant form only

Assertions over lock-shared carriers are admitted only in invariant
(resource-invariant) form: a contract clause that reads a shared carrier
must coincide with that carrier's declared invariant, and every other
shape over the same carrier stays unwritable. The reason is the
interference check it would otherwise owe per run: frame-locality is not
preservation, so only the invariant itself survives every foreign step by
construction (the model forms are `InvariantForm` with
`interferenceFree_of_invariantForm`, bound at goal level by
`ziel_seqLogic_aus_spec_invariantForm`). Checker side the form check is
`D027`, decided against the declared table invariants and the declared
`spec fn` names: a `requires`/`ensures` clause of a shared-side function
(a `locks shared` effect or a `Held(L, shared)` witness in its contract)
that reads a table carrier must call a declared invariant -- or a `spec fn`
stating one -- by name, and a restated predicate is refused. Outside
contract position -- loop invariants, `spec fn` bodies, functions without
a shared side -- non-invariant shapes stay own-logic debt.

### Async functions and futures — model draft, not source admission

This is a proposed surface syntax. Canonical G elaboration refuses async
forms; the rules below are the model draft they would elaborate under.

```gabbro
async fn example(input: u64) -> u64 {
    let saved = input;
    let first = read_first(saved).await;
    let both = join(read_left(saved), read_right(saved)).await;
    return saved + first + both.left + both.right;
}
```

Calling an async function creates a nominal `Future<T>` and saves its arguments;
it does not run the body. `.await` is restricted to async bodies. `join(a, b)`
owns both futures and produces a future of their product. Polling a join visits
both children left to right and retains each completed result, so a completed
child is not polled again while its sibling remains pending.

The future owns a state tag, the local values needed after each suspension,
linear permissions and the awaited child state. Values are saved explicitly;
there is no pointer into the caller's stack and no `Pin` requirement in this
model. Before suspension every held lock must have been released. Owned marks
move into the saved record exactly once; copying values cannot copy authority.

A poll performs finite straight-line work until `Ready(value)` or `Pending`.
`Pending` saves the child's updated state and is a wait stop, not an error.
Polling after `Ready` is refused; the ready result's permissions have already
been transferred. Cancellation invokes the destructor on the complete saved
state, including partially completed joins, then clears storage. Its ordinary
user contract must release every remaining owned resource exactly once. It
does not promise to undo external effects that have already occurred.

The finite semantic core covers straight-line bodies, nested joins, static
save/move annotations and generic table simulation. Typed G layout uses a
nominal record around a finite phase sum, typed saved-local slots,
shape-specific child/join storage, ordinary match dispatch, a bounded retry
poll body and release-before-clear cancellation. Lock boundaries use exact
`HeldB none`, and poll budgets use the ordinary G cost/call gates.
`await_construction_rep` relates lazy construction of direct calls and
nested joins to the typed waiting payload; `waiting_construction_inv`
places that payload in the complete generated record at its declared tag,
keeping the recorded ownership inventory of the running phase.
`await_construction_preserves`, `await_pending_preserves` and
`await_ready_resumes` preserve typed storage, the waiting tag and resource
inventory, and the typed continuation: the polled result binds at the type
of its declared destination, every other live slot is preserved, and the
frame's authority marks are kept.

**Complete table-to-G reification is open.** The representation invariant
connecting the semantic model's arbitrary frames/tasks to these finite
records, full poll simulation, and resource transfer on Ready/cancel are
missing; `ReificationDuty` has no complete G instance. General control
flow across awaits and source resolution of heterogeneous child types
remain open.

The elaborator requires explicit local/result types and immutable
straight-line bindings; it recognises `let x: T = child().await`,
`async::join(a(), b()).await` and a terminal `return child().await`. A
terminal await gets a fresh generated storage slot. Nested awaits in
expressions, mutable locals, control flow across suspension,
generic/fallible async bodies and async inside generic module templates
are refused. Awaiting a future value already stored in a variable is
refused; child construction needs a call/join tree. Cost/resource
annotations are analysis input, not canonical G certificates.

An executor template has an explicit capacity of 1–64 tasks, one owning
thread and externally posted notification bits. Each module use has
separate state. Its `spawn` registers a previously installed task ID; it
does not take ownership of a generated future. Task slots are not reused.
Ownership-taking spawn, generated child poll/drop and a blocking
`block_on` need the representation/segment bridge. Waking, eventual
completion, scheduler fairness and waiting bounds remain outside the
language's claims: they are not claimed for async forms.

## Core journal output

```ebnf
emit-statement = "emit" natural "," identifier ";" .
```

`emit 0, value;` appends the integer held by the visible local `value` to the
public output channel numbered `0`. The flow checker requires the operand to be
public at the emitting statement. Each successful execution appends one entry.

```ebnf
release-statement = "release" natural "," identifier "," "(" identifier "=>" expression ")" ";" .
```

`release 0, value, (input => 0);` explicitly authorizes the pure projection
`input => 0` of the integer local `value` on public channel `0`. The projection
can refer only to its own parameter, whose integer interval is the interval of
`value`. The release site is the instruction position assigned by elaboration.
The observation at that site compares the written projection of the raw value.
