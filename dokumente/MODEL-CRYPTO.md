# MODEL-CRYPTO: the crypto leg in its general form

This is section 8.9 of [PERFECT-MODEL.md](PERFECT-MODEL.md), binding like it, and stands apart because cryptographers
read it alone. Sections named with § are sections of that file. The library built on it, and how a program declares a
release, are [PLAN-COMPILER-READY.md](PLAN-COMPILER-READY.md) §3.

The core knows no cipher, hash, tag or signature. It knows keys, draws, uses and releases. What a release computes is a
function defined in the text; that its results tell nothing is said by the row of the release. The instructions
`crypto`, `wrap` and `mac`, the state fields `noncesSeen`, `keysUsed` and `keysOnce`, the hardware functions `Hw.mac`
and `Hw.keyOf`, the row `CryptoOk` and `TagPurpose` leave the core; single rounds of ciphers and hashes and the
carryless product are ordinary total functions on words (X3).

**The idea.** A key lives in a cell of its own kind whose label has a bit that nobody is cleared for (`keyBit`). What is
computed with a key has this bit too, by the ordinary label rules, so it reaches no data cell, no output and no
observer. One step takes the bit off: `reveal`, the end of a *use* of the key under a declared release, and only when
the cell holds the value of the function that the release names. The run of a program is then exactly what the
definitions of cryptography speak about: an opponent who sees the values of a named function under a key that was drawn,
with every number at most once, and nothing else of that key.

**Declarations and shared words** (`Trusted/Decl`, `Trusted/Event`):

```lean
/-- The label bit of keys and of what is computed with them. No clearance, channel or level of a text has it
    (`DeclsWellFormed`); bit 64 is the bit of leftovers. -/
def keyBit : Nat := 1 <<< 65

/-- Where the words of a key come from. Two keys of one origin have the same words, or words that nobody can tell
    apart beforehand; `apart` says that keys of different origins have different words. -/
inductive Origin where
  | drawn (n : Nat)                                          -- the n-th draw of the run
  | derived (parent : Origin) (fn : Nat) (info : List (List Nat)) (apart : Bool)  -- by `fn` from `info`
  | salted (n fn : Nat) (info : List (List Nat))             -- the same with draw `n` as salt, whatever the parent is
  | given (n : Nat)                                          -- from outside; its words name nothing

/-- The key is new in this run, and no key of another origin has its words. -/
def Origin.New : Origin → Prop
  | .drawn _ | .salted .. => True
  | .derived p _ _ apart => apart = true ∧ p.New
  | .given _ => False

/-- `declare key N …`: what a release does. It rests on the row of kind 23 with the number of the release. -/
structure KeyRelease where
  purpose : Nat                 -- of the key cells it uses
  fn : Nat                      -- the function defined in the text that it computes
  derives : Option (List Nat)   -- it makes a key, which parties of these levels can compute too; `none`: it reveals
  apart : Bool                  -- a derivation whose row says: other data or another salt, another key
  keyWords : Nat                -- the length of the key that the function takes
  numbered : Bool               -- each use takes a number that no other use of the key takes
  level : Nat                   -- the label of what it reveals; never `keyBit`
  carries : List Nat            -- purposes of the keys it may take as data
  limit : Nat                   -- at most so many uses with one key
  size : Nat                    -- at most so many bytes of data in one use

/-- One use. A `Range` is a handle with an offset and a number of bytes. -/
structure Use where
  (key : Handle) (num : Option Nat) (data : List Range) (salt : Option Handle) (dst : Range) (rel : Nat)

/-- What a use finds at its begin: the words of key, data and salt with the number of its draw, the whole cell of `dst`;
    `label`, the join of the labels of the data, where a carried key counts with the level of the release, since it is
    protected by the key that carries it; and `shape`, the join of the control and of the labels of the number, the
    offsets and the sizes. -/
structure Found where
  (key : List Nat) (data : List (List Nat)) (salt : Option (Nat × List Nat)) (cell : List Nat) (label shape : Label)

/-- What the state of A records of a use. -/
structure Used extends Use where
  (origin : Origin) (found : Found)

/-- What the cell of `dst` has to hold at the end: what it held, with the value of the function in the range (`put`
    fills the range, with zeros where words are missing). -/
def Decl.result (d : Decl) (u : Use) (f : Found) : List Nat :=
  put f.cell u.dst (d.value u.rel f.key u.num (f.salt.map Prod.snd) f.data)
/-- The same with zeros in the range: the use was given up. -/
def Decl.cleared (u : Use) (f : Found) : List Nat := put f.cell u.dst []

def KeyRelease.origin (ρ : KeyRelease) (parent : Origin) (f : Found) : Origin :=
  match f.salt, ρ.apart with
  | some (n, _), true => .salted n ρ.fn f.data
  | s, a => .derived parent ρ.fn ((s.map Prod.snd).toList ++ f.data) a
```

`d.value` is the meaning of the definition that the text gives for `fn`: a term over words whose functions may call
themselves with a smaller measure. Tier 1 holds this meaning, a total function; M₀.3a widens the terms by numbers
without width and changes no component of the state. `Decl.heldBy P` lists the levels of the parties that may know the
keys of purpose `P` too. `DeclsWellFormed` refuses a release without its row or its definition, a numbered one that
derives, one without a number that reveals and carries keys, because equal keys would show as equal results, and two
releases of one function that differ in `apart`. `d.fullWord q` says that the declared random question `q` draws every
word below `2 ^ 64` alike: a key drawn from fewer values is no key.

**Instructions** (`Trusted/Instr`), each with one step in A and one event in B:

| Instruction | Effect |
|---|---|
| `draw k q` | fills the cell of `k` with fresh answers to the declared random question `q`, each a full word; the cell keeps the number of the draw until it is written, and the mark *unread* until it is read, compared, written back or part of a use |
| `use u` | begins a use: records what it finds and raises the label of the cell of `u.dst` by `keyBit`; `dst` may be one of the data, so work in place needs no copy |
| `keyLoad r k off rel` | reads a word of a key cell inside a use of release `rel`; the label of `r` gets `keyBit` |
| `reveal dst` | ends a use. The label of the cell becomes the level of the release and the control, joined with the label it had before the use unless the range is the whole cell |
| `keyMake k purpose from` | makes the data cell of `k`, held by this context alone, a key cell with `keyBit`: `from` is `drawn`, `given`, or `derived`, which ends the use of a release that derives into this cell |

`draw` replaces a read of the random source into data where a key or a salt is meant; `Usable`, `Sole` (no other context
or party holds a handle of the cell) and `cellLabel` are those of the memory legs. No allocation makes a key cell; only
`keyMake` does. A cell has at most one open use. For the legs on memory, races and erasure `draw` is a write of the
cell, `keyLoad` a read, `use` a read of key, data and salt, and `reveal` and `keyMake` an access of the whole cell of
`dst`, each through its handle. Recording is ghost: no instruction of this table but `draw` and `keyLoad` has code. In a
transient run `reveal` and `keyMake` take no bit off, so a loop of rounds that is left too early in speculation shows
nothing; a barrier (row 10) is needed only before a branch or an address made of what was revealed, as after a login.

What a body computes with the key it keeps in registers and in cells that were allocated with `keyBit` in their label;
such a cell is no data of a use, nobody reads it outside, and it is erased at its end like every labelled cell. A key
that is prepared once for many uses (the round keys of a cipher) is a key of its own, derived, with one layout for every
implementation that uses it.

**The leg over A** (`Trusted/Properties2`). The state gains `origin`, `made` (each origin with the purpose of a key that
was made of it), `drawnAt`, `uses` and `openUses`. A crash keeps the first four and empties the last, since the contexts
that would end those uses are gone.

```lean
def keyHygienicAt (d : Decl) (s : State) : Step → Prop
  | .access _ via .. | .persist _ via => ¬ s.IsKey via
  | .ctEq _ a b .. => ¬ s.IsKey a ∧ ¬ s.IsKey b
  | .draw c k q .. => d.fullWord q ∧ s.Sole c k ∧ s.WritesData c k
  | .use c u =>
      ∃ ρ o, d.keyRelease u.rel = some ρ ∧ 32 * u.rel + 23 ∈ d.rows ∧ s.KeyFor c u.key ρ.purpose ∧
        s.origin u.key = some o ∧ s.keyWords u.key = ρ.keyWords ∧ s.Sole c u.dst.via ∧ s.WritesData c u.dst.via ∧
        s.openUseAt c u.dst.via = none ∧ s.inDurable u.dst.via.loc = false ∧ Flows (s.shapeLabel u) ρ.level ∧
        (∀ r ∈ u.data, s.ReadsData c r.via ∨ ∃ P ∈ ρ.carries, s.KeyFor c r.via P ∧
          (ρ.derives = none → ∀ ℓ ∈ d.heldBy ρ.purpose, ℓ ∈ d.heldBy P)) ∧
        (u.data.map Range.size).sum ≤ ρ.size ∧
        ρ.numbered = u.num.isSome ∧
        (∀ n, u.num = some n → o.New ∧ (∀ ℓ ∈ d.heldBy ρ.purpose, Flows (s.dataLabel u) ℓ) ∧
          ∀ v ∈ s.uses, v.origin = o → v.num ≠ some n) ∧
        (u.num = none → Flows (s.dataLabel u) ρ.level) ∧
        (∀ w, u.salt = some w → ρ.derives.isSome ∧ ∃ n b, s.drawnAt w = some (n, b)) ∧
        (s.uses.countP fun v => decide (v.origin = o ∧ v.rel = u.rel)) < ρ.limit
  | .keyLoad c key _ rel .. => ∃ v ∈ s.openUses c, v.rel = rel ∧ (key = v.key ∨ key ∈ v.data.map Range.via)
  | .reveal c dst => s.Sole c dst ∧ ∃ v ρ, s.openUseAt c dst = some v ∧ d.keyRelease v.rel = some ρ ∧
      (s.words dst = d.cleared v.toUse v.found ∨ ρ.derives = none ∧ s.words dst = d.result v.toUse v.found)
  | .keyMake c k P src => s.Sole c k ∧ s.WritesData c k ∧ s.inDurable k.loc = false ∧
      match src with
      | .drawn => ∃ n, s.drawnAt k = some (n, true) ∧ ∀ P', (.drawn n, P') ∉ s.made
      | .given => s.cellLabel k ∈ d.heldBy P
      | .derived => ∃ v ρ ps, s.openUseAt c k = some v ∧ d.keyRelease v.rel = some ρ ∧ ρ.derives = some ps ∧
          v.dst.whole ∧ s.words k = d.result v.toUse v.found ∧
          (∀ ℓ ∈ d.heldBy ρ.purpose ++ ps, ℓ ∈ d.heldBy P) ∧
          ∀ P', (ρ.origin v.origin v.found, P') ∈ s.made → P' = P
  | .restore _ | .fork _ => False
  | _ => True

/-- No context ends or leaves its domain with a use open; a forced exit waits for its end, as it waits for a lock. -/
def UsesClosed (init : State) (r : Run) : Prop :=
  AllSteps init r fun s st => ∀ c, st.leaves c → s.openUses c = []

def CryptoHygienic (d : Decl) (init : State) (r : Run) : Prop :=
  AllSteps init r (keyHygienicAt d) ∧ UsesClosed init r
```

`ReadsData c h` and `WritesData c h` say that `c` holds `h` with this right and that its cell is live, of kind data and
without `keyBit`; for a cell in which a use of `c` is open, `WritesData` leaves out the bit. `s.KeyFor c h P` says that
`c` holds `h`, and that its cell is live, of kind key and of purpose `P`; `s.keyWords` is its length. `s.openUses c` are
the open uses of `c`, `s.openUseAt c h` the one whose `dst` lies in the cell of `h`; `s.dataLabel u` and `s.shapeLabel
u` are `label` and `shape` of `Found`. A context that is interrupted keeps its open uses; `leaves` is true of its end, a
change of its domain and `drop`.

What each condition stops:

| Program | Condition |
|---|---|
| reveals the key, a state after few rounds, or anything but the value; changes bytes beside the range | the words of the cell at `reveal` |
| draws a key, copies it as data, then makes the key | the cell is no longer *unread* |
| draws a key from few values, or takes a short key for a function that wants a long one | `fullWord`; `keyWords` |
| chooses the number, the place or the length by a secret | `shape` flows to the level of the release |
| makes a key, crashes before its words are durable, and seals with what it finds | no key cell and no open use lies in the durable region |
| makes one draw, or one derivation, a key for two purposes, or splits one key in halves for two | `made`; two keys come from two derivations with two infos |
| derives a key twice and starts its numbers again | both cells have one origin, and numbers count for the origin. Two releases of one function give one origin too |
| takes one key out of two wraps, or from an exchange whose half serves often, and starts its numbers again | without `apart` the result is not `New` and seals nothing before it is derived with a salt; made twice from the same data it has one origin, so one purpose and one limit |
| reads one key twice from a disk and derives with one salt and one info | the origin of a salted key leaves out the parent |
| two threads take one number, or a run takes one again after a crash | `uses` belongs to the run and stays |
| seals under a key that a peer has agreed to, for somebody else than the peer | `heldBy`: the label of the data must flow to every party that knows the key; a key that is derived from such a key or carried by it is known to the party as well |
| names a row that says nothing of the release | the row is the one of kind 23 with the number of the release |

**The leg over B** (`Trusted/Axiomatic/Flow`), written over events and without a list of what was used. A `use` carries
what it found, `reveal` and `keyMake` the use they end and the words of the cell:

```lean
/-- The origin of the key in the cell of `h`, read off the event that made it. -/
inductive Execution.OriginOf (x : Execution) (d : Decl) : Handle → Origin → Prop
  | drawn {i c h P n ws} : x.event i = some (.keyMake c h P (.drawn n) ws) → x.OriginOf d h (.drawn n)
  | given {i c h P ℓ ws} : x.event i = some (.keyMake c h P (.given ℓ) ws) → x.OriginOf d h (.given i)
  | derived {i j c h P ws u f ρ o} :
      x.event i = some (.keyMake c h P (.derived j) ws) → x.event j = some (.use c u f) →
      d.keyRelease u.rel = some ρ → x.OriginOf d u.key o → x.OriginOf d h (ρ.origin o f)

/-- The cell of `h` holds before `i` the answers of draw `n`; `Unseen`: and nobody has read them. -/
def Execution.Holds (x : Execution) (h : Handle) (n i : Nat) : Prop :=
  ∃ m c q ws, m < i ∧ x.event m = some (.draw c h q n ws) ∧ ∀ j, m < j → j < i → ¬ x.Writes j h
def Execution.Unseen (x : Execution) (h : Handle) (n i : Nat) : Prop :=
  ∃ m c q ws, m < i ∧ x.event m = some (.draw c h q n ws) ∧ ∀ j, m < j → j < i → ¬ x.Touches j h

def CryptoHygiene (x : Execution) (d : Decl) : Prop :=
  -- an access, a comparison or a write-back touches no key cell; a use and `keyLoad` do not count as one
  (∀ i h, x.TouchesAsData i h → ¬ x.IsKey h i) ∧
  (∀ i c h q n ws, x.event i = some (.draw c h q n ws) →
    d.fullWord q ∧ x.AloneAt i c h ∧ x.WritesData c h i) ∧
  -- every use: its release, its key, its data, its number
  (∀ i c u f, x.event i = some (.use c u f) →
    ∃ ρ o, d.keyRelease u.rel = some ρ ∧ 32 * u.rel + 23 ∈ d.rows ∧ x.KeyFor c u.key ρ.purpose i ∧
      x.OriginOf d u.key o ∧ f.key.length = ρ.keyWords ∧ x.AloneAt i c u.dst.via ∧ x.WritesData c u.dst.via i ∧
      (∀ j v, x.OpenAt j c v i → v.dst.via ≠ u.dst.via) ∧ ¬ x.InDurable u.dst.via ∧ Flows f.shape ρ.level ∧
      (∀ r ∈ u.data, x.ReadsData c r.via i ∨ ∃ P ∈ ρ.carries, x.KeyFor c r.via P i ∧
        (ρ.derives = none → ∀ ℓ ∈ d.heldBy ρ.purpose, ℓ ∈ d.heldBy P)) ∧
      (u.data.map Range.size).sum ≤ ρ.size ∧ ρ.numbered = u.num.isSome ∧
      (∀ n, u.num = some n → o.New ∧ (∀ ℓ ∈ d.heldBy ρ.purpose, Flows f.label ℓ) ∧
        ∀ j c' u' f', j ≠ i → x.OriginOf d u'.key o → u'.num = some n → x.event j ≠ some (.use c' u' f')) ∧
      (u.num = none → Flows f.label ρ.level) ∧
      (∀ w, u.salt = some w → ρ.derives.isSome ∧ ∃ n ws, f.salt = some (n, ws) ∧ x.Holds w n i) ∧
      (x.usesOf o u.rel).length ≤ ρ.limit) ∧
  -- a key word is read inside a use of this key or of a key it carries
  (∀ i c key off rel w, x.event i = some (.keyLoad c key off rel w) →
    ∃ j u, x.OpenAt j c u i ∧ u.rel = rel ∧ (u.key = key ∨ key ∈ u.data.map Range.via)) ∧
  -- a use ends with the value of its function, or with zeros
  (∀ i c dst j ws, x.event i = some (.reveal c dst j ws) → x.AloneAt i c dst ∧
    ∃ u f ρ, x.event j = some (.use c u f) ∧ x.OpenAt j c u i ∧ u.dst.via = dst ∧ d.keyRelease u.rel = some ρ ∧
      (ws = d.cleared u f ∨ ρ.derives = none ∧ ws = d.result u f)) ∧
  -- every key: where it comes from, and one purpose for one origin
  (∀ i c h P src ws, x.event i = some (.keyMake c h P src ws) → x.AloneAt i c h ∧ x.WritesData c h i ∧
    ¬ x.InDurable h ∧ match src with
    | .drawn n => x.Unseen h n i ∧ ∀ j c' h' P' ws', j ≠ i → x.event j ≠ some (.keyMake c' h' P' (.drawn n) ws')
    | .given ℓ => x.labelAt h i = ℓ ∧ ℓ ∈ d.heldBy P
    | .derived j => ∃ u f ρ ps, x.event j = some (.use c u f) ∧ x.OpenAt j c u i ∧ u.dst.via = h ∧ u.dst.whole ∧
        d.keyRelease u.rel = some ρ ∧ ρ.derives = some ps ∧ ws = d.result u f ∧
        (∀ ℓ ∈ d.heldBy ρ.purpose ++ ps, ℓ ∈ d.heldBy P) ∧
        ∀ o k c' h' P' src' ws', x.OriginOf d h o → x.OriginOf d h' o →
          x.event k = some (.keyMake c' h' P' src' ws') → P' = P) ∧
  -- every use is closed before its context goes
  (∀ i c, x.Leaves i c → ∀ j u, ¬ x.OpenAt j c u i) ∧
  (∀ i, x.event i ≠ some .restore ∧ x.event i ≠ some .fork)
```

`AloneAt`, `KeyFor`, `IsKey`, `OpenAt`, `Leaves` and the two rights on data are read off the graph by the events before
`i` of the context and by happens-before for what other contexts gave away, as `Holds` and `LiveAt` of the memory legs
are today; none names a list of A. `Hb` orders the events between a draw and its key, since nobody else holds the cell.
The words in `use`, `keyLoad`, `reveal` and `keyMake` are bound to the writes they read, like those of a load; the
number of a draw is the place of its event; being part of a use counts for `Touches`; a crash closes every use.
On S a use, a reveal and a `keyMake` are marks of the image (`tr.op`), as `crypto` is today, and the words are those of
the memory at the mark.

**How a program shows the value.** The condition of `reveal` is a clause like every other, and the checker decides it.
The function of the release is a *definition*: short, without tables, written like the standard, and without code in the
image. Each implementation (rounds of the hardware, lanes, plain words) has `out == f(…)` as an ordinary `ensures` that
it reaches in steps, by the invariants of its loops and by statements about values (SYNTAX.md 7.2). So all of them share
one release and one row, and a new processor adds no assumption. Rounds of a cipher stand in definition and code as the
same function, so they are compared without looking at a bit; products with prepared powers and arithmetic in limbs need
the identities of SYNTAX.md 22.7. A release whose definition is the code itself is sound too, but its row then speaks of
a function that nobody compared with a published one.

**What an observer learns.** `SecureA`, `Secure` and `S.Secure` take the words of every `reveal` whose level flows to
the observer as inputs, as they take the result of a revealed comparison today: the run without secrets writes the same
words at its `reveal` (`Hw.freeTold`; on the hardware a `reveal` leaves the words as they are), and every other thing
the observer sees is the same. By the leg above these words are values of declared functions, so the goal says: *of
every secret the observer learns only the values of the declared releases, each under a key that keeps the leg above.*
Time, addresses, lengths and every other output depend on no secret and no key. What the values tell is what the row of
the release says of its function, in the words of the science of ciphers (`hard.indistinguishable(F)`,
`hard.unforgeable(F)`), and the build report names it; the probabilistic leg takes them as given and says nothing of
their distribution. The row speaks of `F` in the presence of all other releases of the same purpose, since they work
with the same key: a block of the cipher in the open beside a seal, or two derivations whose results overlap, make the
row false though each function alone is good. With `apart` it also says that other data or another salt give another
key, for as many uses as the limit allows: a half of an exchange that serves once has it, though two points may have one
result. The report therefore prints the releases of a purpose together.

**Definitions of `core/` that change.** `Instr` (five for three), `Ref.Step`, `Ref.State`, `Axiomatic.Ev`,
`cryptoHygienicAt`, `CryptoHygienic`, `CryptoHygiene`, `S.CryptoHygiene`; `ReleasesDeclared` on all three (a reveal
names a declared release with a selected row; the count of revealed comparisons stays); the inputs of `SecureA`,
`Secure`, `ProbNoninterferent(B)`, `S.Secure`; `Hw` and row 23, which becomes a family of rows with the number of the
release as argument; `rowsOfText`; `heldBy`; `CryptoTrigger` (a key cell or one of the five instructions); `Decl` with
`declare key` and the definitions of the functions; `NonVacuous`.

**Not vacuous.** (1) `goal_satisfiable` needs an accepted program that draws a key, seals two secrets of different value
under two numbers, sends both, opens one and answers on the outcome; its rows are satisfiable, since a row about a
function restricts no machine. (2) One refused text for each part, as a conjunct of `NonVacuous`: a number used twice; a
number used twice through two cells of one origin; one origin for two purposes, with `apart` and without; a key made of
a draw that was read, of a coin, or too short; a number chosen by a secret; a second use of an open cell; a key in the
durable region; a sealing for a reader under a key that another party holds; a release without its row; a sealing under
a given key and under one that came out of a wrap; a key read outside a use; a key as data of a release that does not
carry it; a key word revealed instead of the value; a byte beside the range changed; the limit passed by one, the size
by one. (3) The leg speaks of runs in which a key is really used, since every use is an event of A and of B.

**Not weaker than the leg it follows.** Each part of the present leg is a case of the new one, except the last:

| Today | Now |
|---|---|
| no access and no comparison reads a key cell | the same; `keyLoad` reads it, inside a use, into a register that nobody may see |
| the key has the purpose of the operation | the same, and for every word that is read |
| a number is not used twice with one key *cell* | not with one *key*: two cells with the same words count as one |
| a key without number serves once, or tags of public data | a release without number shows only what its data may show, with a limit |
| a key leaves by `wrap` alone | a key leaves by a release that carries its purpose |
| no outside answer is named as the choice of the algorithm | there is no such operand: the release is a number in the text, and its function, purpose and row are fixed there |
| no restore, no fork | the same |
| the result of `mac` is free of its label because of `CryptoOk` | it is free because of a declared release with a selected row, whose function it is shown to be |

`CryptoOk` says that one word of output is possible for every datum. It holds for the function `Hw.mac`, which no
processor has, and is false for every cipher whose text is longer than its key, so with it no real library could be
accepted without a contradictory premise. In its place stands the lemma `told_nothing`: for a release whose function has
the property that `CryptoOk` states (every output is reached from every datum by some key), the revealed words need not
be inputs of the comparison. So whatever follows today follows still.

**Limits, said openly.** The rows of releases are assumptions about functions, of the kind *selected row*; they are no
statement about a machine and no part of a proof. A key that came from outside or out of a wrap seals nothing itself,
because the program cannot know where its numbers were used; it opens, tags within its limit, and derives a new key with
a drawn salt. Whether two given keys have equal words the program cannot rule out either, so limit and purpose hold for
each given key by itself. The rows speak of keys whose words were drawn alike: how hard a given key is to guess (a
password) no row says, and the build report names the releases that work with given keys. A limit counts the uses of
this run. The data of a use are there when it begins: a text that is still arriving is sealed record by record. A use in
place whose range is only a part of its cell leaves the label of the cell, so it takes a cell of its own (X16) or writes
to another one. A signature that needs a secret number of its own computes it from key and text, so the whole is one
function (Ed25519, and ECDSA by RFC 6979). Two linked programs that derive one key from an exchange name the end that
seals in the info of the derivation (X23, step M₀.5).
