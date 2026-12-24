module

public import Core.Trusted.Platform.S.Legs

/-
  The books of a run of S with several threads and locks: who owns each byte, who stands in the queue of each lock,
  which stores are still in a buffer, which threads run and where the others ended. A text brings such books for each
  of its runs (`Books`): at each step it says what the step may touch (`Uses`) and how the books go on (`Does`).
  Everything here is about the trace alone, for any text; that the books of a run order its accesses is shown in
  `Legs`.

  A lock is a queue: one word `tail`, and a node for each thread that stands in it. A thread enters with a locked
  exchange of the tail, which gives it the node before its own; its turn has come when that node holds zero, which it
  sees with a locked access; and it leaves with a locked exchange of its own node. The node before is then its own.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

/-- The byte `b` lies in the word `w`. -/
def InWord (w b : Nat) : Prop := 8 * w ≤ b ∧ b < 8 * w + 8

/-- Where the locks are: the word of the tail, the words that may be nodes, the bytes the lock keeps, and its rank. -/
structure Sites where
  tail : Nat → Nat
  node : Nat → Nat → Prop
  keeps : Nat → Nat → Prop
  rank : Nat → Nat
  tail_one : ∀ l l', tail l = tail l' → l = l'
  node_one : ∀ l l' w, node l w → node l' w → l = l'
  node_tail : ∀ l l', ¬ node l (tail l')
  keeps_one : ∀ l l' b, keeps l b → keeps l' b → l = l'
  keeps_tail : ∀ l l' b, keeps l b → ¬ InWord (tail l') b
  keeps_node : ∀ l l' w b, keeps l b → node l' w → ¬ InWord w b

/-- The queue of a lock: whether the threads share it yet, the free node at its front, the threads in it with their
    nodes, whether the first holds the lock, and the step at which the lock was left last. -/
structure Ring where
  shared : Bool
  front : Nat
  line : List (Nat × Nat)
  held : Bool
  left : Option Nat

/-- The nodes of the queue, from its front. -/
def Ring.nodes (g : Ring) : List Nat := g.front :: g.line.map Prod.snd

/-- No thread shares the lock yet, and none ever stood in its queue. -/
def Ring.Unused (g : Ring) : Prop := g.shared = false ∧ g.line = [] ∧ g.held = false ∧ g.left = none

/-- Thread `k` with its node `m` is the first in the queue. -/
def Ring.First (g : Ring) (k m : Nat) : Prop := ∃ l, g.line = (k, m) :: l

/-- Thread `k` stands in the queue right behind the node `p`. -/
def Ring.Behind (g : Ring) (k p : Nat) : Prop :=
  ∃ l₁ m l₂, g.line = l₁ ++ (k, m) :: l₂ ∧ (g.front :: l₁.map Prod.snd).getLast? = some p

/-- The books before a step: the owner of each byte, the queue of each lock, the steps whose stores each thread still
    buffers, the threads that run, and the step at which a thread ended. -/
structure Book where
  own : Nat → Option Nat
  ring : Nat → Ring
  pend : Nat → List Nat
  live : Nat → Prop
  done : Nat → Option Nat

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
    locked, the tail of a shared lock, the node before its own, or its own node when it leaves. -/
def Allowed (B : Book) (n : Nat) (x : STouch) : Prop :=
  x.outside = false ∧ B.live x.who ∧
  (x.atomic = false → ∀ b, x.addr ≤ b → b < x.addr + x.len → B.own b = some x.who) ∧
  (x.atomic = true → x.len = 8 ∧ ∃ l w, (B.ring l).shared = true ∧ x.addr = 8 * w ∧ LocksAt tr img n x.who w ∧
    (w = W.tail l ∨ (B.ring l).Behind x.who w ∨ (B.ring l).First x.who w ∧ tr.op img n = some (.release l)))

/-- What the step at `n` may do with the books `B` before it. -/
structure Uses (B : Book) (n : Nat) : Prop where
  touch : ∀ x ∈ tr.touches img n, Allowed tr img W B n x
  live : ∀ k, tr.thread n = some k → B.live k
  /-- An arrival is that of the oldest store in the buffer of its thread. -/
  drain : ∀ s k p, tr[n]? = some (s, .drain k p) → ∃ m ∈ B.pend k, SHb tr img m n ∧
    ∀ b, p.addr ≤ b → b < p.addr + p.bytes.length → Hits tr img m b
  acquire : ∀ l r, tr.op img n = some (.acquire l r) → r = W.rank l ∧ ∃ k m, tr.thread n = some k ∧
    (B.ring l).First k m ∧ (B.ring l).held = false ∧ (B.ring l).shared = true ∧
    (∀ e, (B.ring l).left = some e → ∃ j, e < j ∧ j < n ∧ LocksAt tr img j k (B.ring l).front) ∧
    ∀ l' m', (B.ring l').First k m' → (B.ring l').held = true → W.rank l' < W.rank l
  release : ∀ l, tr.op img n = some (.release l) → ∃ k m, tr.thread n = some k ∧ (B.ring l).First k m ∧
    (B.ring l).held = true ∧ (B.ring l).shared = true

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

/-- The byte `b` is one of the locks `Q`: of the tail, of the free node `f l`, or of what the lock keeps. -/
def OfLocks (W : Sites) (Q : Nat → Prop) (f : Nat → Nat) (b : Nat) : Prop :=
  ∃ l, Q l ∧ (InWord (W.tail l) b ∨ InWord (f l) b ∨ W.keeps l b)

open Classical in
/-- The threads share the locks `Q` from now on, and their bytes are nobody's. -/
noncomputable def Book.opened (B : Book) (W : Sites) (Q : Nat → Prop) (pend : Nat → List Nat) : Book :=
  ⟨handed B.own (OfLocks W Q fun l => (B.ring l).front) none,
    fun l => if Q l then { B.ring l with shared := true } else B.ring l, pend, B.live, B.done⟩

/-- How the books go on at the step `n`. -/
inductive Does (B : Book) (n : Nat) : Book → Prop where
  | rest (pend : Nat → List Nat) : NoLock tr img n → (∀ s, tr[n]? ≠ some (s, SEv.crash)) →
      Does B n { B with pend := pend }
  /-- The thread gives its node to the queue and stands in it. -/
  | enter {l k m : Nat} (pend : Nat → List Nat) : NoLock tr img n → Quits tr n k → LocksAt tr img n k (W.tail l) →
      (B.ring l).shared = true → W.node l m → (∀ b, InWord m b → B.own b = some k) →
      (∀ e ∈ (B.ring l).line, e.1 ≠ k) → pend k = [] →
      Does B n (B.turn l { B.ring l with line := (B.ring l).line ++ [(k, m)] } (handed B.own (InWord m) none) pend)
  /-- The first in the queue takes the lock and what it keeps. -/
  | take {l k m : Nat} (pend : Nat → List Nat) : tr.op img n = some (.acquire l (W.rank l)) → tr.thread n = some k →
      (B.ring l).First k m →
      Does B n (B.turn l { B.ring l with held := true } (handed B.own (W.keeps l) (some k)) pend)
  /-- The holder leaves: its node is the new front, and the front was before is its own. The premise `emptied` is the
      one that a locked exchange meets and a plain store would not. -/
  | leave {l k m : Nat} (pend : Nat → List Nat) : tr.op img n = some (.release l) → (emptied : Quits tr n k) →
      LocksAt tr img n k m → (B.ring l).First k m → (∀ b, W.keeps l b → B.own b = some k) → pend k = [] →
      Does B n (B.turn l ⟨true, m, (B.ring l).line.tail, false, some n⟩
        (handed (handed B.own (W.keeps l) none) (InWord (B.ring l).front) (some k)) pend)
  /-- The only thread shares the locks `Q` it has made ready. -/
  | share {k : Nat} (Q : Nat → Prop) (pend : Nat → List Nat) : NoLock tr img n → Quits tr n k →
      (∀ j, B.live j ↔ j = k) → (∀ l, Q l → (B.ring l).Unused ∧ W.node l (B.ring l).front) →
      (∀ b, OfLocks W Q (fun l => (B.ring l).front) b → B.own b = some k) → pend k = [] →
      Does B n (B.opened W Q pend)
  /-- A new thread starts, and the bytes `P` go to it. -/
  | start {k t : Nat} (P : Nat → Prop) (pend : Nat → List Nat) : NoLock tr img n → Quits tr n k → tr.starts n t →
      ¬ B.live t → (∀ b, P b → B.own b = some k) → (∀ b, B.own b ≠ some t) → pend k = [] → pend t = [] →
      Does B n { B with own := handed B.own P (some t), pend := pend, live := fun j => B.live j ∨ j = t }
  /-- A thread ends outside every queue. -/
  | finish {k : Nat} (pend : Nat → List Nat) : NoLock tr img n → Quits tr n k → (∀ l, ∀ e ∈ (B.ring l).line, e.1 ≠ k) →
      pend k = [] →
      Does B n ⟨B.own, B.ring, pend, fun j => B.live j ∧ j ≠ k, fun j => if j = k then some n else B.done j⟩
  /-- A thread waited for the end of another, and what that one owned is its own. -/
  | join {k t e : Nat} (pend : Nat → List Nat) : NoLock tr img n → tr.thread n = some k → B.done t = some e →
      ¬ B.live t → SHb tr img e n →
      Does B n { B with own := handed B.own (fun b => B.own b = some t) (some k), pend := pend }
  /-- The bytes `P`, no part of a shared lock, become those of a thread that comes after every access of them: memory it
      has mapped. -/
  | gain {k : Nat} (P : Nat → Prop) (pend : Nat → List Nat) : NoLock tr img n → tr.thread n = some k →
      (∀ b, P b → (∀ i < n + 1, Hits tr img i b → i = n ∨ SHb tr img i n) ∧ ∀ j, ∀ s ∈ pend j, ¬ Hits tr img s b) →
      (∀ l b, (B.ring l).shared = true →
        (∃ w ∈ (B.ring l).nodes, InWord w b) ∨ InWord (W.tail l) b ∨ W.keeps l b → ¬ P b) →
      Does B n { B with own := handed B.own P (some k), pend := pend }
  /-- A crash: everything begins again, with one thread. -/
  | crash {s : SState} (B' : Book) : tr[n]? = some (s, .crash) → (∀ l, (B'.ring l).shared = false) →
      (∀ k, B'.pend k = []) → (∀ k, B'.done k = none) → (∀ b k, B'.own b = some k → B'.live k) → Does B n B'
  /-- The bytes `P` become nobody's, and no buffer holds a store of them: memory a thread gave back. -/
  | lose (P : Nat → Prop) (pend : Nat → List Nat) : NoLock tr img n → (∀ s, tr[n]? ≠ some (s, SEv.crash)) →
      (∀ j, ∀ s ∈ pend j, ∀ b, P b → ¬ Hits tr img s b) →
      Does B n { B with own := handed B.own P none, pend := pend }

/-- The books of the run: at the start nothing is buffered, no lock is shared and no thread has ended; each step but the
    last goes on with them. -/
structure Books (G : Nat → Book) : Prop where
  shared : ∀ l, ((G 0).ring l).shared = false
  pend : ∀ k, (G 0).pend k = []
  done : ∀ k, (G 0).done k = none
  own : ∀ b k, (G 0).own b = some k → (G 0).live k
  uses : ∀ n < tr.length, Uses tr img W (G n) n
  goes : ∀ n, n + 1 < tr.length → Does tr img W (G n) n (G (n + 1)) ∧ Buffers tr img (G n) (G (n + 1)) n

end

end Gabbro.Core.S.Ledger
