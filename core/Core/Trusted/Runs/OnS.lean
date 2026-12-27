module

public import Core.Trusted.Properties
public import Core.Trusted.Platform.S.Rules
public import Mathlib.Data.Nat.Pairing

/-
  What a run of A and a trace of S have in common, read from each: what the contexts exchanged with the
  outside, and the operations of the language each context realised, without addresses. `Goal.SRealises`
  compares them, so the marks the rules put on S's code are tied to the steps of A.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- A crash in the list of exchanges (no input carries channel `1`), so the exchanges of two runs agree only
    where they crash alike. -/
def crashExchange : Nat × Bool × Nat × Nat × Nat × List Nat := (0, false, 1, 0, 0, [])

/-- Everything the contexts sent and received in a run of A, in order, each with its context: sends (channel,
    question, payload) and answers (question, payload), every forced exit (an input on channel `2` naming the
    context forced out, which no input uses), and every crash, in the form machine S reads them. A send of A carries
    its payload only, so the matching output on S sends no memory with it. -/
def aExchangesAll (run : Run) : List (Nat × Bool × Nat × Nat × Nat × List Nat) :=
  run.filterMap fun st => match st with
    | .send c m ch _ _ => some (c, true, ch, m.qid, m.payload, [])
    | .recv c m => some (c, false, 0, m.qid, m.payload, [])
    | .crash => some crashExchange
    | .crashWarm => some crashExchange
    | .preempt c c' _ => if c = busSide c' then none else some (c, false, 2, c', 0, [])
    | _ => none

/-- The creations of cells in a run of A, in order, each as its base, generation, size and creator (the generation
    counts the creations at the base, as the allocation step gives it). -/
def creations (run : Run) : List (Loc × Nat × Nat × Ctx) :=
  (run.foldl (fun (acc : (Loc → Option Nat) × List (Loc × Nat × Nat × Ctx)) st => match st.allocExtent with
    | some (base, size) =>
      let g := (acc.1 base).elim 0 (· + 1)
      (upd acc.1 base (some g), acc.2 ++ [(base, g, size, st.ctx)])
    | none => acc) (fun _ => none, [])).2

/-- One access of a party to a word of memory it did not keep to itself: whether it writes, the cell by its creator and
    how many that one created before (as `S.cellAt`), the offset of the word in bytes, the word it reads or writes, and
    the word that stood there before. -/
structure PartyAccess where
  writes : Bool
  cell : Nat × Nat
  off : Nat
  value : Nat
  old : Nat

/-- What party `party` reads and writes in a run of A from `init` in memory it did not keep to itself, in order: every
    access and every erasure (the zero words of the whole cell) through a handle of a cell other than one it created
    and never passed on (each creation, base and generation, on its own). This is what an outside party or a
    device sees and does in memory the program gave it or it passed to the program, a window on S. -/
def aPartySees (init : State) (run : Run) (party : Ctx) : List PartyAccess :=
  let passed := run.filterMap fun st => match st with
    | .grant c _ cap _ _ => if c % 2 ^ 64 = party then some (cap.loc, cap.gen) else none
    | .share c _ cap _ => if c % 2 ^ 64 = party then some (cap.loc, cap.gen) else none
    | _ => none
  let own := (creations run).filterMap fun cr =>
    if cr.2.2.2 % 2 ^ 64 = party ∧ (cr.1, cr.2.1) ∉ passed then some (cr.1, cr.2.1) else none
  let named (cap : Cap) : (Nat × Nat) × Nat :=
    match (creations run).findIdx? fun cr => cr.1 == cap.loc && cr.2.1 == cap.gen with
    | some j => let c := ((creations run)[j]?).elim 0 (·.2.2.2)
      ((c, ((creations run).take j).countP fun cr => cr.2.2.2 == c), ((creations run)[j]?).elim 0 (·.2.2.1))
    | none => ((0, 0), 0)
  (List.range run.length).flatMap fun (i : Nat) => match run[i]? with
    | some (Step.access c via ev _ _) => if c % 2 ^ 64 = party ∧ (via.loc, via.gen) ∉ own then
        [⟨ev.kind.writes, (named via).1, 8 * (ev.loc - via.loc), ev.value, (init.after (run.take i)).word ev.loc⟩]
      else []
    | some (Step.erase c via) => if c % 2 ^ 64 = party ∧ (via.loc, via.gen) ∉ own then
        (List.range (named via).2).map fun w =>
          ⟨true, (named via).1, 8 * w, 0, (init.after (run.take i)).word (via.loc + w)⟩
      else []
    | _ => []

/-- The eight bytes of a word, lowest first, as a write of the word reaches the bytes of S. -/
def wordBytes (v : Nat) : List Nat := (List.range 8).map fun i => v / 256 ^ i % 256

/-- What party `party` reads and writes on S through windows, byte by byte, in order: whether it writes, the place
    (`S.cellAt`) and the byte. -/
def sPartySees (img : S.SImage) (tr : S.STrace) (party : Nat) : List (Bool × Option ((Nat × Nat) × Nat) × Nat) :=
  (List.range tr.length).filterMap fun (i : Nat) => match tr[i]? with
    | some (_, S.SEv.outside q a v) => if q = party then some (true, S.cellAt img tr i a, v % 256) else none
    | some (s, S.SEv.outsideRead q a) => if q = party then some (false, S.cellAt img tr i a, s.mem a) else none
    | _ => none

/-- The access `w` of A explains the access `b` of one byte on S: the same place, a byte of the word with the byte's
    value, and a write leaves the other bytes of the word as they stood. -/
def ExplainsByte (b : Bool × Option ((Nat × Nat) × Nat) × Nat) (w : PartyAccess) : Prop :=
  b.1 = w.writes ∧ ∃ i, i < 8 ∧ b.2.1 = some (w.cell, w.off + i) ∧ (wordBytes w.value)[i]? = some b.2.2 ∧
    (w.writes = true → ∀ j, j < 8 → j ≠ i → (wordBytes w.value)[j]? = (wordBytes w.old)[j]?)

/-- The bytes of an access of A, as S takes them. -/
def PartyAccess.bytes (w : PartyAccess) : List (Bool × Option ((Nat × Nat) × Nat) × Nat) :=
  (List.range 8).map fun i => (w.writes, some (w.cell, w.off + i), w.value / 256 ^ i % 256)

/-- The number of a kind of cell, as S's allocation marks carry it (a key region is kind `1`, `3` is private
    memory of the image, `S.privateKind`). -/
def kindNum : Kind → Nat
  | .data => 0
  | .key => 1
  | .nonce => 2
  | .device => 4

/-- The mark of an effect that rests on an answer: the question it answers. -/
def useMark : Option Msg → List (Nat × Nat)
  | some m => [(14, m.qid)]
  | none => []

/-- The slots of a layout, word by word (whether a slot begins at each word), as one number. -/
def slotCode (slots : List Bool) : Nat := slots.foldr (fun b acc => 2 * acc + if b then 1 else 0) 0

/-- The operations of the language a step of A realises, in order, as S marks them, without addresses:
    creation (label, kind, size, purpose, slot-start words), cell end (freed/quarantined), grant/share
    (receiver, write right?), lock take (rank)/release, domain entry, clause check, mark/require point,
    crypto op (purpose), constant-time comparison (begin/end), join (context), wrap, atomic access,
    declared release, revocation, protect, and before an effect the answer it rests on (its question). -/
def aMarkList : Step → List (Nat × Nat)
  | .alloc _ _ size label kind purpose _ layout _ _ | .allocFresh _ _ size label kind purpose _ layout _ _ _ =>
    [(0, Nat.pair label (Nat.pair (kindNum kind) (Nat.pair size (Nat.pair purpose (slotCode ((List.range size).map
      fun w => (layout w).isSome))))))]
  | .free .. => [(1, 1)]
  | .quarantine .. => [(1, 0)]
    | .grant _ d cap a _ => useMark a ++ [(2, Nat.pair d (if cap.write then 1 else 0))]
    | .share _ d cap _ => [(3, Nat.pair d (if cap.write then 1 else 0))]
  | .lockAcquire _ l rank => [(4, Nat.pair l rank)]
  | .lockRelease _ l => [(5, l)]
  | .switchDomain _ d shp => [(6, d)]
  | .clause _ b => [(7, if b then 1 else 0)]
  | .mark _ p => [(8, p)]
  | .require _ p => [(9, p)]
  | .crypto _ _ _ purpose a _ => useMark a ++ [(10, purpose)]
  | .ctEq .. => [(11, 0), (15, 0)]
  | .join _ c' => [(12, c')]
  | .access _ _ ev a _ => useMark a ++ if ev.order.atomic then [(13, 0)] else []
  | .send _ _ _ released a => useMark a ++ if released then [(17, 0)] else []
  | .wrap .. => [(16, 0)]
  | .revoke .. => [(18, 0)]
  | .protect .. => [(19, 0)]
  | _ => []

/-- The same operation as S marks it; private memory of the image is none (`S.privateKind`, no kind of A). -/
def sMarkOf : S.SOpV → Option (Nat × Nat)
  | .alloc _ size label kind purpose ly => if kind = S.privateKind then none else
    some (0, Nat.pair label (Nat.pair kind (Nat.pair (size / 8) (Nat.pair purpose
      (slotCode ((List.range (size / 8)).map fun w => decide ((8 * w, 8) ∈ ly)))))))
  | .finishRegion _ reuse => some (1, if reuse then 1 else 0)
  | .give t _ keep w => some (if keep then 3 else 2, Nat.pair t (if w then 1 else 0))
  | .acquire l rank => some (4, Nat.pair l rank)
  | .release l => some (5, l)
  | .switchDomain d => some (6, d)
  | .clause h => some (7, if h then 1 else 0)
  | .mark p => some (8, p)
  | .require p => some (9, p)
  | .crypto _ _ purpose => some (10, purpose)
  | .ctBegin => some (11, 0)
  | .join c => some (12, c)
  | .atomic => some (13, 0)
  | .use q _ => some (14, q)
  | .ctEnd => some (15, 0)
  | .wrap _ _ => some (16, 0)
  | .released => some (17, 0)
  | .revoke _ => some (18, 0)
  | .protect _ => some (19, 0)
  | .shared => none
  | .finishPrivate _ => none

/-- The marked operations of context `c` in a run of A, in order. -/
def aMarksOf (run : Run) (c : Ctx) : List (Nat × Nat) :=
  run.flatMap fun st => if st.ctx = c ∧ st.ofHw = false then aMarkList st else []

/-- The marked operations of context `c` in a trace of S, in order. -/
def sMarksOf (img : S.SImage) (tr : S.STrace) (c : Nat) : List (Nat × Nat) :=
  (List.range tr.length).filterMap fun i => match tr.thread i with
    | some k => if tr.ctx img i k = some c then (tr.op img i).bind sMarkOf else none
    | none => none

end Gabbro.Core.Goal
