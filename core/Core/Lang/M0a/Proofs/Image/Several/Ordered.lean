module

public import Core.Lang.M0a.Proofs.Image.Several.Book
public import Core.Trusted.Proofs.Platform.Order.Heard

/-
  What the books of a run keep from step to step (`Ordered`): whoever may touch a byte plainly comes after everything
  that touched it before. A byte that is owned: its owner knows every earlier access, or made it. A byte a free lock
  keeps: every earlier access came before the step at which the lock was left last. A node: the thread behind it knows
  every earlier access, and where nobody is behind it, every earlier access came before a locked step on the tail.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

section
variable (tr : STrace) (img : SImage) (W : Sites)

/-- Every step of thread `k` from `n` on comes after the step `i`. -/
def Knows (n k i : Nat) : Prop := ∀ j, n ≤ j → tr.thread j = some k → SHb tr img i j

/-- Every running thread knows the step `i`, from the last step before `n` on, unless that is `i` itself. -/
def Common (B : Book) (n i : Nat) : Prop :=
  ∀ k, B.live k → ∀ j, n ≤ j + 1 → tr.thread j = some k → i = j ∨ SHb tr img i j

/-- The step `i` is a locked step before `n` on the tail of the lock `l`, or comes before one. -/
def Posted (l n i : Nat) : Prop := ∃ e < n, (∃ k, LocksAt tr img e k (W.tail l)) ∧ (i = e ∨ SHb tr img i e)

/-- What holds of the queue of a shared lock before the step `n`. The step `x` is one at which the first in the queue is
    about to leave: its access of its own node is not yet booked. -/
structure Queued (n : Nat) (B : Book) (x : Option Nat) (l : Nat) (g : Ring) : Prop where
  node : ∀ w ∈ g.nodes, W.node l w ∧ ∀ b, InWord w b → B.own b = none
  once : g.nodes.Nodup
  one : (g.line.map Prod.fst).Nodup
  live : ∀ e ∈ g.line, B.live e.1
  used : g.held = true → g.line ≠ []
  free : ∀ b, W.keeps l b → g.held = false → B.own b = none ∧
    ∀ i < n, Hits tr img i b → Common tr img B n i ∨ ∃ r, g.left = some r ∧ (i = r ∨ SHb tr img i r)
  tail : ∀ b, InWord (W.tail l) b → B.own b = none ∧
    ∀ i < n, Hits tr img i b → (∃ k, LocksAt tr img i k (W.tail l)) ∨ Common tr img B n i
  mine : ∀ e ∈ g.line, ∀ b, InWord e.2 b → ∀ i < n, HitsPlain tr img i b →
    tr.actor i = some e.1 ∨ Knows tr img n e.1 i
  before : ∀ k p, g.Behind k p → ∀ b, InWord p b → ∀ i < n, Hits tr img i b →
    tr.actor i = some k ∨ Knows tr img n k i ∨ p = g.front ∧ g.left = some i ∨ x = some i ∧ ∃ j, g.First j p
  last : ∀ p, g.nodes.getLast? = some p → ∀ b, InWord p b → ∀ i < n, Hits tr img i b →
    Posted tr img W l n i ∨ Common tr img B n i ∨ p = g.front ∧ g.left = some i ∨ x = some i ∧ ∃ j, g.First j p
  left : ∀ r, g.left = some r → r < n ∧ (∃ k, LocksAt tr img r k g.front) ∧
    (g.held = true → ∀ k m, g.First k m → Knows tr img n k r)

/-- What the books keep, before the step `n`. -/
structure Ordered (n : Nat) (B : Book) (x : Nat → Option Nat) : Prop where
  own : ∀ b k, B.own b = some k → B.live k → ∀ i < n, Hits tr img i b →
    tr.actor i = some k ∨ Knows tr img n k i ∧ ∀ s ∈ B.pend k, Hits tr img s b → SHb tr img i s
  owner : ∀ b k, B.own b = some k → B.live k ∨ ∃ e, B.done k = some e
  ended : ∀ b k e, B.own b = some k → ¬ B.live k → B.done k = some e → ∀ i < n, Hits tr img i b →
    i = e ∨ SHb tr img i e
  pend : ∀ k, ∀ s ∈ B.pend k, s < n ∧ tr.thread s = some k ∧ B.live k ∧ ∀ b, Hits tr img s b → B.own b = some k
  atom : ∀ i < n, ∀ y ∈ tr.touches img i, y.atomic = true → y.len = 8 ∧ ∃ w, y.addr = 8 * w
  ring : ∀ l, (B.ring l).shared = true → Queued tr img W n B (x l) l (B.ring l)

/-- What thread `k` owns when its step `n` leaves its buffer empty: every access of it so far comes before the step,
    or is of it. -/
def Settled (n k : Nat) (B : Book) : Prop :=
  ∀ b, B.own b = some k → ∀ i < n + 1, Hits tr img i b → i = n ∨ SHb tr img i n

end

variable {tr : STrace} {img : SImage} {W : Sites} {B : Book} {g : Ring} {b i j k l m n p w : Nat} {x : Nat → Option Nat}

/-- Of two steps of one thread the first comes before the second, over a crash too. -/
theorem steps_lt (h : i < j) (hi : tr.thread i = some k) (hj : tr.thread j = some k) : SHb tr img i j := by
  by_cases hu : tr.Unbroken i j
  · exact .po h hi hj (hu.quiet (Nat.le_refl i) (Nat.le_refl j))
  · exact (BareHb.broken h hu).full

theorem Knows.mono (h : Knows tr img n k i) : Knows tr img (n + 1) k i := fun j hj => h j (Nat.le_of_succ_le hj)

theorem Knows.of_before (h : SHb tr img i j) (hj : tr.thread j = some k) (hn : j < n) : Knows tr img n k i :=
  fun _ h1 h2 => h.trans (steps_lt (Nat.lt_of_lt_of_le hn h1) hj h2)

/-- A thread knows what its own step comes after, and the step itself. -/
theorem Knows.of_step (h : i = n ∨ SHb tr img i n) (hn : tr.thread n = some k) : Knows tr img (n + 1) k i := by
  rcases h with rfl | h
  · exact fun j h1 h2 => steps_lt h1 hn h2
  · exact .of_before h hn (Nat.lt_succ_self n)

theorem Common.mono (h : Common tr img B n i) : Common tr img B (n + 1) i := 
  fun k hk j hj => h k hk j (Nat.le_of_succ_le hj)

/-- What everyone knows, a thread knows. -/
theorem Common.knows (h : Common tr img B n i) (hk : B.live k) (hi : i < n) : Knows tr img n k i := fun j hj h1 =>
  (h k hk j (Nat.le_succ_of_le hj) h1).resolve_left (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hj))

theorem Posted.mono (h : Posted tr img W l n i) : Posted tr img W l (n + 1) i :=
  let ⟨e, h1, h2⟩ := h; ⟨e, Nat.lt_succ_of_lt h1, h2⟩

theorem HitsPlain.hits (h : HitsPlain tr img i b) : Hits tr img i b := let ⟨y, h1, h2, h3, _⟩ := h; ⟨y, h1, h2, h3⟩

theorem word_same (h1 : InWord w b) (h2 : InWord p b) : w = p := by
  have lt : ∀ {a c : Nat}, 8 * a ≤ b → b < 8 * c + 8 → a ≤ c := fun h3 h4 =>
    Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := 8) (Nat.lt_of_le_of_lt h3 h4))
  exact Nat.le_antisymm (lt h1.1 h2.2) (lt h2.1 h1.2)

theorem locks_thread (h : LocksAt tr img i k w) : tr.thread i = some k := by
  obtain ⟨a, h1, rfl, _⟩ := h
  exact access_thread h1

/-- A locked step makes one access, that of its word. -/
theorem locks_touch (h : LocksAt tr img i k w) :
    ∃ v, tr.touches img i = [⟨k, false, 8 * w, 8, v, true⟩] := by
  obtain ⟨a, h1, rfl, h2, _, h3⟩ := h
  refine ⟨a.writes && !tr.failed img i, ?_⟩
  have h7 := h1
  rw [STrace.access] at h7
  rw [STrace.touches]
  split at h7
  · rename_i h8
    rw [h8]
    show (tr.access img i).toList.map _ = _
    rw [h1, ← h2, ← h3]
    rfl
  · cases h7

theorem locks_plain {y : STouch} (h : LocksAt tr img i k w) (hy : y ∈ tr.touches img i) : y.atomic = true := by
  obtain ⟨v, h1⟩ := locks_touch h
  rw [h1] at hy
  rw [List.mem_singleton.mp hy]

/-- A locked step touches its word and nothing else. -/
theorem locks_hits (h : LocksAt tr img i k w) (hb : Hits tr img i b) : InWord w b := by
  obtain ⟨v, h1⟩ := locks_touch h
  obtain ⟨y, h3, h4, h5⟩ := hb
  rw [h1] at h3
  cases List.mem_singleton.mp h3
  exact ⟨h4, h5⟩

/-- Two locked steps on one word are ordered. -/
theorem locks_lt (h1 : LocksAt tr img i k w) (h2 : LocksAt tr img j m w) (h : i < j) : SHb tr img i j := by
  obtain ⟨a, a1, _, a3, a4, _⟩ := h1
  obtain ⟨c, c1, _, c3, c4, c5⟩ := h2
  exact .sync ⟨h, .inr (.inr (.inl ⟨a, c, a1, a4, c1, c5, c3.trans a3.symm, .inl c4⟩))⟩

/-- A step that leaves the buffer of its thread empty comes after every earlier step and arrival of the thread. -/
theorem quits_after (h : Quits tr n k) (hi : tr.actor i = some k) (hin : i < n) : SHb tr img i n := by
  rcases actor_some hi with hi | ⟨s, p, hi⟩
  · exact steps_lt hin hi h.1
  · obtain ⟨h1, t, h2, h3⟩ := h
    exact .sync ⟨hin, .inr (.inr (.inr (.inl ⟨s, k, p, hi, .inr ⟨t, h1, h2, h3⟩⟩)))⟩

/-- What thread `k` knew or did before the step `n` comes before the step. -/
theorem Quits.settles (h : Quits tr n k) (h1 : tr.actor i = some k ∨ Knows tr img n k i) (hin : i < n) :
    SHb tr img i n :=
  h1.elim (fun h1 => quits_after h h1 hin) fun h1 => h1 n (Nat.le_refl n) h.1

theorem Ordered.settled (h : Ordered tr img W n B x) (hq : Quits tr n k) (hk : B.live k) : Settled tr img n k B := by
  intro b hb i hi h1
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
  · exact .inr (hq.settles ((h.own b k hb hk i hi h1).imp id And.left) hi)
  · exact .inl hi

/-- A new thread knows what the step that starts it comes after. -/
theorem Knows.of_start (h : i = n ∨ SHb tr img i n) (hq : Quits tr n k) (ht : tr.starts n m) :
    Knows tr img (n + 1) m i := by
  intro j hj h1
  have h2 : SHb tr img n j := by
    by_cases hu : tr.Unbroken n j
    · obtain ⟨h3, t, h4, h5⟩ := hq
      exact .sync ⟨hj, .inr (.inr (.inr (.inr (.inl
        ⟨k, m, t, h3, h4, h5, ht, h1, hu.quiet (Nat.le_refl n) (Nat.le_refl j)⟩))))⟩
    · exact (BareHb.broken hj hu).full
  exact h.elim (fun h => h ▸ h2) fun h => h.trans h2

theorem first_one {k' m' : Nat} (h : g.First k m) (h' : g.First k' m') : k = k' ∧ m = m' := by
  obtain ⟨_, h1⟩ := h
  obtain ⟨_, h2⟩ := h'
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl⟩

theorem Ring.First.mem (h : g.First k m) : (k, m) ∈ g.line := let ⟨_, h⟩ := h; h ▸ List.mem_cons_self

/-- The first stands behind the front. -/
theorem Ring.First.behind (h : g.First k m) : g.Behind k g.front := let ⟨l, h⟩ := h; ⟨[], m, l, h, rfl⟩

theorem Ring.Behind.node (h : g.Behind k p) : p ∈ g.nodes := by
  obtain ⟨l₁, m, l₂, h1, h2⟩ := h
  rw [Ring.nodes, h1, List.map_append]
  exact List.mem_append_left (as := g.front :: l₁.map Prod.snd) _ (List.mem_of_getLast? h2)

theorem Ring.Behind.mem (h : g.Behind k p) : ∃ m, (k, m) ∈ g.line :=
  let ⟨_, m, _, h, _⟩ := h; ⟨m, h ▸ List.mem_append_right _ List.mem_cons_self⟩

theorem last_split {α : Type} {l : List α} {a : α} (h : l.getLast? = some a) : ∃ r, l = r ++ [a] :=
  List.getLast?_eq_some_iff.mp h

/-- One thread stands behind a node. -/
theorem behind_one {j : Nat} (h : g.nodes.Nodup) (h1 : g.Behind k p) (h2 : g.Behind j p) : k = j := by
  obtain ⟨l₁, m, l₂, a1, a2⟩ := h1
  obtain ⟨l₃, m', l₄, b1, b2⟩ := h2
  have ha := a1.symm.trans b1
  have hlen : l₁.length = l₃.length := by
    obtain ⟨r, a3⟩ := last_split a2
    obtain ⟨r', b3⟩ := last_split b2
    have a4 : g.nodes = r ++ p :: (m :: l₂.map Prod.snd) := by
      rw [Ring.nodes, a1, List.map_append, ← List.cons_append, a3, List.append_assoc]
      rfl
    have b4 : g.nodes = r' ++ p :: (m' :: l₄.map Prod.snd) := by
      rw [Ring.nodes, b1, List.map_append, ← List.cons_append, b3, List.append_assoc]
      rfl
    have h5 : r.length = r'.length := by
      have a5 : g.nodes[r.length]? = some p := by rw [a4, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have b5 : g.nodes[r'.length]? = some p := by
        rw [b4, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      exact (List.getElem?_inj (List.getElem?_eq_some_iff.mp a5).1 h).mp (a5.trans b5.symm)
    have a6 := congrArg List.length a3
    have b6 := congrArg List.length b3
    rw [List.length_cons, List.length_map, List.length_append, List.length_singleton] at a6 b6
    omega
  obtain ⟨_, h3⟩ := List.append_inj ha hlen
  cases h3
  rfl

/-- Nobody stands behind the last node. -/
theorem last_free (h : g.nodes.Nodup) (h1 : g.Behind k p) (h2 : g.nodes.getLast? = some p) : False := by
  obtain ⟨l₁, m, l₂, a1, a2⟩ := h1
  have a3 : g.nodes = (g.front :: l₁.map Prod.snd) ++ m :: l₂.map Prod.snd := by
    rw [Ring.nodes, a1, List.map_append]
    rfl
  rw [a3] at h h2
  rw [List.getLast?_append, List.getLast?_cons, Option.some_or] at h2
  have h3 := List.mem_of_getLast? (List.getLast?_cons.trans h2)
  exact (List.nodup_append.mp h).2.2 p (List.mem_of_getLast? a2) p h3 rfl

end Gabbro.Core.S.Ledger
