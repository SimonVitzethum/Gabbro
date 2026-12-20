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
    | .preempt c c' => some (c, false, 2, c', 0, [])
    | _ => none

/-- The creations of cells in a run of A, in order, each as its base, generation, size and creator (the generation
    counts the creations at the base, as the allocation step gives it). -/
def creations (run : Run) : List (Loc × Nat × Nat × Ctx) :=
  (run.foldl (fun (acc : (Loc → Option Nat) × List (Loc × Nat × Nat × Ctx)) st => match st with
    | .alloc c base size .. =>
      let g := (acc.1 base).elim 0 (· + 1)
      (upd acc.1 base (some g), acc.2 ++ [(base, g, size, c)])
    | _ => acc) (fun _ => none, [])).2

/-- The words party `party` writes in a run of A into memory it did not keep to itself, in order: every write
    and every erasure (the zero words of the whole cell) through a handle of a cell other than one it created
    and never passed on (each creation, base and generation, on its own). This is what an outside party or a
    device writes into memory the program gave it or it passed to the program, a window on S. -/
def aOutsideWrites (run : Run) (party : Ctx) : List Nat :=
  let passed := run.filterMap fun st => match st with
    | .grant c _ cap _ _ => if c = party then some (cap.loc, cap.gen) else none
    | .share c _ cap _ => if c = party then some (cap.loc, cap.gen) else none
    | _ => none
  let own := (creations run).filterMap fun cr =>
    if cr.2.2.2 = party ∧ (cr.1, cr.2.1) ∉ passed then some (cr.1, cr.2.1) else none
  let sizeOf (cap : Cap) : Nat :=
    ((creations run).find? fun cr => cr.1 == cap.loc && cr.2.1 == cap.gen).elim 0 (·.2.2.1)
  run.flatMap fun st => match st with
    | .access c via ev _ _ =>
      if c = party ∧ ev.kind.writes = true ∧ (via.loc, via.gen) ∉ own then [ev.value] else []
    | .erase c via => if c = party ∧ (via.loc, via.gen) ∉ own then List.replicate (sizeOf via) 0 else []
    | _ => []

/-- The eight bytes of a word, lowest first, as a write of the word reaches the bytes of S. -/
def wordBytes (v : Nat) : List Nat := (List.range 8).map fun i => v / 256 ^ i % 256

/-- The bytes party `party` writes on S through windows, in order. -/
def sOutsideBytes (tr : S.STrace) (party : Nat) : List Nat :=
  tr.filterMap fun p => match p.2 with
    | .outside q _ v => if q = party then some (v % 256) else none
    | _ => none

/-- The number of a kind of cell, as S's allocation marks carry it (a key region is kind `1`). -/
def kindNum : Kind → Nat
  | .data => 0
  | .key => 1
  | .nonce => 2

/-- The mark of an effect that rests on an answer: the question it answers. -/
def useMark : Option Msg → List (Nat × Nat)
  | some m => [(14, m.qid)]
  | none => []

/-- The slots of a layout, word by word (whether a slot begins at each word), as one number. -/
def slotCode (slots : List Bool) : Nat := slots.foldr (fun b acc => 2 * acc + if b then 1 else 0) 0

/-- The operations of the language a step of A realises, in order, as S marks them, without addresses: the
    creation of a cell (with its label, kind, size in words, purpose and the words its layout begins a slot at),
    the end of one (freed for reuse or quarantined), a grant or share (with the receiver and
    whether it passes the right to write), a lock
    taken (with its rank) or released, a domain entered, a clause checked, a point marked or required, a
    cryptographic operation (with its purpose), a comparison in constant time (its begin and its end), a join
    (with the joined context), a wrap, an atomic access, a declared release, a revocation, a protect, and before
    an effect the answer it rests on (with its question). -/
def aMarkList : Step → List (Nat × Nat)
  | .alloc _ _ size label kind purpose _ layout _ _ =>
    [(0, Nat.pair label (Nat.pair (kindNum kind) (Nat.pair size (Nat.pair purpose (slotCode ((List.range size).map
      fun w => (layout w).isSome))))))]
  | .free .. => [(1, 1)]
  | .quarantine .. => [(1, 0)]
    | .grant _ d cap a _ => useMark a ++ [(2, Nat.pair d (if cap.write then 1 else 0))]
    | .share _ d cap _ => [(3, Nat.pair d (if cap.write then 1 else 0))]
  | .lockAcquire _ l rank => [(4, Nat.pair l rank)]
  | .lockRelease _ l => [(5, l)]
  | .switchDomain _ d => [(6, d)]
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

/-- The same operation as S marks it. -/
def sMarkOf : S.SOpV → Option (Nat × Nat)
  | .alloc _ size label kind purpose ly => some (0, Nat.pair label (Nat.pair kind (Nat.pair (size / 8)
      (Nat.pair purpose (slotCode ((List.range (size / 8)).map fun w => decide ((8 * w, 8) ∈ ly)))))))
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

/-- The marked operations of context `c` in a run of A, in order. -/
def aMarksOf (run : Run) (c : Ctx) : List (Nat × Nat) :=
  run.flatMap fun st => if st.ctx = c ∧ st.ofHw = false then aMarkList st else []

/-- The marked operations of context `c` in a trace of S, in order. -/
def sMarksOf (img : S.SImage) (tr : S.STrace) (c : Nat) : List (Nat × Nat) :=
  (List.range tr.length).filterMap fun i => match tr.thread i with
    | some k => if tr.ctx img i k = some c then (tr.op img i).bind sMarkOf else none
    | none => none

/-- A step of context `c` that is an instruction's own: no answer arriving for it, no tick, touch or transient
    run of it, and no step of the hardware. -/
def OwnStep (c : Ctx) (st : Step) : Prop :=
  st.ctx = c ∧ st.ofHw = false ∧ (match st with
    | .recv .. | .tick .. | .touch .. | .spec .. => False
    | _ => True)

/-- In a run of A, the outside answers only questions asked, and at once, as an input call of S does: every
    answer arrives after its context asked its question, with no crash, no other answer to that question for
    that context and no instruction of that context between; and after an ask, the asking context executes no
    further instruction before the answer arrives. On S an answer exists only as the result of an input call,
    which returns it to the asking thread before the thread goes on, so only such runs of A can be done on S. -/
def AnswersAsked (run : Run) : Prop :=
  (∀ (i : Nat) (c : Ctx) (m : Msg), run[i]? = some (Step.recv c m) → ∃ j : Nat, j < i ∧
    run[j]? = some (Step.ask c m.qid) ∧ ∀ k : Nat, j < k → k < i →
      run[k]? ≠ some Step.crash ∧ run[k]? ≠ some Step.crashWarm ∧
      (∀ m' : Msg, run[k]? = some (Step.recv c m') → m'.qid ≠ m.qid) ∧ ∀ st, run[k]? = some st → ¬ OwnStep c st) ∧
  ∀ (j : Nat) (c : Ctx) (q : Nat), run[j]? = some (Step.ask c q) → ∀ (k : Nat) st, j < k → run[k]? = some st →
    OwnStep c st → ∃ i m, j < i ∧ i < k ∧ run[i]? = some (Step.recv c m) ∧ m.qid = q

end Gabbro.Core.Goal
