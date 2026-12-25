module

public import Core.Trusted.Platform.S.Legs

/-
  The books of a run of S with several threads and locks: who owns each byte, who stands in the queue of each lock,
  which stores are still in a buffer, which threads run and where the others ended. A text brings such books for each
  of its runs (`Books`): at each step it says what the step may touch (`Uses`) and how the books go on (`Does`).
  Everything here is about the trace alone, for any text; that the books of a run order its accesses is shown in
  `Legs`.

  A lock has two words: how many entered its queue, and how many left it. A thread enters with a locked addition to the
  first, which gives it its number; its turn has come when the second holds that number, which it sees with a locked
  access; and it leaves with a locked addition to the second.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

/-- The byte `b` lies in the word `w`. -/
def InWord (w b : Nat) : Prop := 8 * w ≤ b ∧ b < 8 * w + 8

/-- Where the locks are: the word that counts who entered, the word that counts who left, the bytes the lock keeps, and
    its rank. -/
structure Sites where
  next : Nat → Nat
  turn : Nat → Nat
  keeps : Nat → Nat → Prop
  rank : Nat → Nat
  next_turn : ∀ l, next l ≠ turn l
  word_one : ∀ l l' w, w = next l ∨ w = turn l → w = next l' ∨ w = turn l' → l = l'
  keeps_one : ∀ l l' b, keeps l b → keeps l' b → l = l'
  keeps_word : ∀ l l' w b, keeps l b → w = next l' ∨ w = turn l' → ¬ InWord w b

/-- The word `w` is one of the lock `l`. -/
def Sites.Word (W : Sites) (l w : Nat) : Prop := w = W.next l ∨ w = W.turn l

/-- The byte `b` is one of the lock `l`: of a word of its own, or of what it keeps. -/
def Sites.Of (W : Sites) (l b : Nat) : Prop := (∃ w, W.Word l w ∧ InWord w b) ∨ W.keeps l b

/-- The queue of a lock: how many threads left it, the threads in it, whether the first holds the lock, and the step at
    which the lock was left last. -/
structure Ring where
  front : Nat
  line : List Nat
  held : Bool
  left : Option Nat

/-- Nobody stands in the queue, and nobody ever did since the last start. -/
def Ring.Unused (g : Ring) : Prop := g.line = [] ∧ g.held = false ∧ g.left = none

/-- Thread `k` is the first in the queue. -/
def Ring.First (g : Ring) (k : Nat) : Prop := ∃ l, g.line = k :: l

/-- Thread `k` stands in the queue and does not hold the lock. -/
def Ring.Waits (g : Ring) (k : Nat) : Prop := k ∈ g.line ∧ ¬ (g.held = true ∧ g.First k)

/-- The books before a step: the owner of each byte, the queue of each lock, the steps whose stores each thread still
    buffers, the threads that run, and the step at which a thread ended. -/
structure Book where
  own : Nat → Option Nat
  ring : Nat → Ring
  pend : Nat → List Nat
  live : Nat → Prop
  done : Nat → Option Nat

/-- The books of a start: nothing is buffered, no queue was used, no thread has ended, only a running thread owns
    anything, and nobody a byte of a lock. -/
structure Book.Fresh (W : Sites) (B : Book) : Prop where
  ring : ∀ l, (B.ring l).Unused
  pend : ∀ k, B.pend k = []
  done : ∀ k, B.done k = none
  own : ∀ b k, B.own b = some k → B.live k
  locks : ∀ l b, W.Of l b → B.own b = none

section
variable (tr : STrace) (img : SImage) (W : Sites)

/-- The step at `i` touches the byte `b`. -/
def Hits (i b : Nat) : Prop := ∃ x ∈ tr.touches img i, x.addr ≤ b ∧ b < x.addr + x.len

/-- The step at `i` touches the byte `b`, and not atomically. -/
def HitsPlain (i b : Nat) : Prop := ∃ x ∈ tr.touches img i, x.addr ≤ b ∧ b < x.addr + x.len ∧ x.atomic = false

/-- The step at `i` is a locked instruction of thread `k` on the word `w`. -/
def LocksAt (i k w : Nat) : Prop := ∃ a, tr.access img i = some a ∧ a.thread = k ∧ a.addr = 8 * w ∧ a.locked = true ∧
  a.atomic = true

/-- The step at `n` is one of thread `k`, and leaves its buffer empty. -/
def Quits (n k : Nat) : Prop := tr.thread n = some k ∧ ∃ t, tr.threadAt (n + 1) k = some t ∧ t.buf = []

/-- The step at `n` takes no lock and leaves none. -/
def NoLock (n : Nat) : Prop := ∀ l, (∀ r, tr.op img n ≠ some (.acquire l r)) ∧ tr.op img n ≠ some (.release l)

/-- What an access of the step `n` may touch, at least one byte: plainly the bytes its thread owns; atomically, and
    locked, a word of a lock. -/
def Allowed (B : Book) (n : Nat) (x : STouch) : Prop :=
  x.outside = false ∧ B.live x.who ∧
  (x.atomic = false → ∀ b, x.addr ≤ b → b < x.addr + x.len → B.own b = some x.who) ∧
  (x.atomic = true → x.len = 8 ∧ ∃ l w, W.Word l w ∧ x.addr = 8 * w ∧ LocksAt tr img n x.who w)

/-- What the step at `n` may do with the books `B` before it. -/
structure Uses (B : Book) (n : Nat) : Prop where
  touch : ∀ x ∈ tr.touches img n, Allowed tr img W B n x
  live : ∀ k, tr.thread n = some k → B.live k
  /-- An arrival is that of the oldest store in the buffer of its thread. -/
  drain : ∀ s k p, tr[n]? = some (s, .drain k p) → ∃ m ∈ B.pend k, SHb tr img m n ∧
    ∀ b, p.addr ≤ b → b < p.addr + p.bytes.length → Hits tr img m b
  acquire : ∀ l r, tr.op img n = some (.acquire l r) → r = W.rank l ∧ ∃ k, tr.thread n = some k ∧
    (B.ring l).First k ∧ (B.ring l).held = false ∧
    (∀ e, (B.ring l).left = some e → ∃ j, e < j ∧ j < n ∧ LocksAt tr img j k (W.turn l)) ∧
    ∀ l', (B.ring l').First k → (B.ring l').held = true → W.rank l' < W.rank l
  release : ∀ l, tr.op img n = some (.release l) → ∃ k, tr.thread n = some k ∧ (B.ring l).First k ∧
    (B.ring l).held = true

/-- The buffers after the step at `n`: no store is in one that was not there or is not made by the step,
    and none is atomic. -/
def Buffers (B B' : Book) (n : Nat) : Prop :=
  ∀ k, ∀ s ∈ B'.pend k, s ∈ B.pend k ∨ s = n ∧ tr.thread n = some k ∧
    ∀ y ∈ tr.touches img n, y.atomic = false

/-- One lock changes its queue, and the owner of each byte is `own`; everything else stays. -/
def Book.turn (B : Book) (l : Nat) (g : Ring) (own : Nat → Option Nat) (pend : Nat → List Nat) : Book :=
  ⟨own, fun l' => if l' = l then g else B.ring l', pend, B.live, B.done⟩

open Classical in
/-- The owners after the bytes `P` went to `o`. -/
noncomputable def handed (own : Nat → Option Nat) (P : Nat → Prop) (o : Option Nat) : Nat → Option Nat :=
  fun b => if P b then o else own b

/-- How the books go on at the step `n`. -/
inductive Does (B : Book) (n : Nat) : Book → Prop where
  | rest (pend : Nat → List Nat) : NoLock tr img n → (∀ s, tr[n]? ≠ some (s, SEv.crash)) →
      Does B n { B with pend := pend }
  /-- The thread enters the queue. -/
  | enter {l k : Nat} (pend : Nat → List Nat) : NoLock tr img n → LocksAt tr img n k (W.next l) →
      k ∉ (B.ring l).line → (B.ring l).line.length + 1 < 2 ^ 64 →
      Does B n (B.turn l { B.ring l with line := (B.ring l).line ++ [k] } B.own pend)
  /-- The first in the queue takes the lock and what it keeps. -/
  | take {l k : Nat} (pend : Nat → List Nat) : tr.op img n = some (.acquire l (W.rank l)) → tr.thread n = some k →
      (B.ring l).First k →
      Does B n (B.turn l { B.ring l with held := true } (handed B.own (W.keeps l) (some k)) pend)
  /-- The holder leaves. The premise `emptied` is the one that a locked addition meets and a plain store would not. -/
  | leave {l k : Nat} (pend : Nat → List Nat) : tr.op img n = some (.release l) → (emptied : Quits tr n k) →
      LocksAt tr img n k (W.turn l) → (B.ring l).First k → (∀ b, W.keeps l b → B.own b = some k) → pend k = [] →
      Does B n (B.turn l ⟨(B.ring l).front + 1, (B.ring l).line.tail, false, some n⟩
        (handed B.own (W.keeps l) none) pend)
  /-- A new thread starts, and the bytes `P` go to it. -/
  | start {k t : Nat} (P : Nat → Prop) (pend : Nat → List Nat) : NoLock tr img n → Quits tr n k → tr.starts n t →
      ¬ B.live t → (∀ b, P b → B.own b = some k) → (∀ b, B.own b ≠ some t) → pend k = [] → pend t = [] →
      Does B n { B with own := handed B.own P (some t), pend := pend, live := fun j => B.live j ∨ j = t }
  /-- A thread ends outside every queue. -/
  | finish {k : Nat} (pend : Nat → List Nat) : NoLock tr img n → Quits tr n k → (∀ l, k ∉ (B.ring l).line) →
      pend k = [] →
      Does B n ⟨B.own, B.ring, pend, fun j => B.live j ∧ j ≠ k, fun j => if j = k then some n else B.done j⟩
  /-- A thread waited for the end of another, and what that one owned is its own. -/
  | join {k t e : Nat} (pend : Nat → List Nat) : NoLock tr img n → tr.thread n = some k → B.done t = some e →
      ¬ B.live t → SHb tr img e n →
      Does B n { B with own := handed B.own (fun b => B.own b = some t) (some k), pend := pend }
  /-- The bytes `P`, none of a lock, become those of a thread that comes after every access of them: memory it
      has mapped. -/
  | gain {k : Nat} (P : Nat → Prop) (pend : Nat → List Nat) : NoLock tr img n → tr.thread n = some k →
      (∀ b, P b → (∀ i < n + 1, Hits tr img i b → i = n ∨ SHb tr img i n) ∧ ∀ j, ∀ s ∈ pend j, ¬ Hits tr img s b) →
      (∀ l b, W.Of l b → ¬ P b) →
      Does B n { B with own := handed B.own P (some k), pend := pend }
  /-- A crash: everything begins again, with one thread. -/
  | crash {s : SState} (B' : Book) : tr[n]? = some (s, .crash) → B'.Fresh W → Does B n B'
  /-- The bytes `P` become nobody's, and no buffer holds a store of them: memory a thread gave back. -/
  | lose (P : Nat → Prop) (pend : Nat → List Nat) : NoLock tr img n → (∀ s, tr[n]? ≠ some (s, SEv.crash)) →
      (∀ j, ∀ s ∈ pend j, ∀ b, P b → ¬ Hits tr img s b) →
      Does B n { B with own := handed B.own P none, pend := pend }

/-- The books of the run: fresh at the start; each step but the last goes on with them. -/
structure Books (G : Nat → Book) : Prop where
  fresh : (G 0).Fresh W
  uses : ∀ n < tr.length, Uses tr img W (G n) n
  goes : ∀ n, n + 1 < tr.length → Does tr img W (G n) n (G (n + 1)) ∧ Buffers tr img (G n) (G (n + 1)) n

end

end Gabbro.Core.S.Ledger
