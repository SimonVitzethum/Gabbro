module

public import Core.Trusted.Proofs.AB.Several.Memory.Reuse
public import Core.Trusted.Proofs.AB.Several.Memory.Book

/-
  Happens-before of a tracked run is happens-before of the execution (`Track.hb`), and where the run is memory safe and
  without a race, the events that concern one word are ordered in the execution (`Track.orders`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {x : Execution} {k₀ n : Nat} {run : Run} {ix : List Nat}

/-- The step that makes a cell of `m` words at `b` is an allocation. -/
theorem alloc_of {a b m : Nat} (T : Track x k₀ n run ix) (h : (run[a]?).bind Step.allocExtent = some (b, m)) :
    ∃ c lb k p d ly ex shp, run[a]? = some (.alloc c b m lb k p d ly ex shp) := by
  cases h1 : run[a]? with
  | none => rw [h1] at h; cases h
  | some st =>
    rw [h1] at h
    have h2 := T.tracked h1
    cases st with
    | alloc => cases h; exact ⟨_, _, _, _, _, _, _, _, rfl⟩
    | allocFresh => cases h2
    | _ => cases h

/-- A free is handed over to a later allocation over the freed cell, as in A. -/
theorem Track.reused (T : Track x k₀ n run ix) (hP : ∀ i e, x.event i = some e → e.Shared) (hw : x.WellFormed)
    (N : Neat x n) {i j a : Nat} {α β c d shp b s asz : Nat} {cap : Cap} (ha : ix[i]? = some α) (hb : ix[j]? = some β)
    (hab : α < β) (h1 : run[i]? = some (.free c cap d shp)) (h2 : (run[j]?).bind Step.allocExtent = some (b, s))
    (h3 : a < i) (h4 : (run[a]?).bind Step.allocExtent = some (cap.loc, asz))
    (h5 : ∀ k, a < k → k < i → ∀ sz, (run[k]?).bind Step.allocExtent ≠ some (cap.loc, sz))
    (h6 : b < cap.loc + asz) (h7 : cap.loc < b + s) : canonicalHandoff x.event α β := by
  obtain ⟨_, _, _, _, _, _, _, _, h2⟩ := alloc_of T h2
  obtain ⟨_, _, _, _, _, _, _, _, h4⟩ := alloc_of T h4
  obtain ⟨_, h8, h9⟩ := T.does h1 ha id
  obtain ⟨_, h10, h11⟩ := T.does h2 hb id
  obtain ⟨γ, hγ⟩ := T.at h4
  obtain ⟨_, h12, h13⟩ := T.does h4 hγ id
  cases h9
  cases h11
  cases h13
  have hα := T.below α (List.mem_of_getElem? ha)
  -- the allocation the free ends, by the record of B
  obtain ⟨m, h14⟩ := N.named α _ _ hα h8 ⟨_, _, _, rfl⟩
  obtain ⟨δ, _, h15, h16, ⟨_, _, _, _, _, _, _, rfl⟩, h17⟩ := stands hP hw.domain α (Nat.le_of_lt (hw.lt_size h8))
      _ _ _ h14
  have h18 : γ < α := Nat.lt_of_le_of_ne (T.le hγ ha h3) fun h => by subst h; cases h12.symm.trans h8
  have h19 : m = asz := by
    rcases Nat.lt_trichotomy δ γ with h | rfl | h
    · exact (h17 γ _ h h18 h12 _ _ _ ⟨_, _, _, _, _, _, _, rfl⟩).elim
    · cases h12.symm.trans h16
      rfl
    · obtain ⟨q, _, h20, h21, h22⟩ := T.event δ _ (Nat.le_trans (T.above γ (List.mem_of_getElem? hγ)) (Nat.le_of_lt h))
        (Nat.lt_trans h15 hα) h16 rfl
      cases h22
      exact absurd (by rw [h20]; rfl) (h5 q (T.lt hγ h21 h) (T.lt h21 ha h15) m)
  subst h19
  refine ⟨hab, ?_⟩
  iterate 4 (apply Or.inr)
  refine .inl ⟨c, _, _, m, δ, shp, _, b, s, _, _, _, _, _, _, _, h8, h15, ⟨_, _, _, _, _, _, _, _, .inl h16,
    fun k _ _ _ _ _ _ _ _ _ h20 h21 => ⟨fun h => h17 k _ h20 h21 h _ _ _ ⟨_, _, _, _, _, _, _, rfl⟩,
      fun _ h => (hP _ _ h).elim⟩⟩, _, .inl h10, h6, h7⟩

/-- A synchronisation of the run is one of the execution, or lies inside one instruction. -/
theorem Track.sync (T : Track x k₀ n run ix) (hh : x.handoff = canonicalHandoff x.event) (hw : x.WellFormed)
    (N : Neat x n) (hP : ∀ i e, x.event i = some e → e.Shared) {i j a b : Nat} (h : stepSync run i j)
    (ha : ix[i]? = some a)
    (hb : ix[j]? = some b) : a = b ∨ Hb x a b := by
  obtain ⟨hij, h⟩ := h
  rcases Nat.lt_or_eq_of_le (T.le ha hb hij) with hab | hab
  swap
  · exact .inl hab
  refine .inr (.sw ?_)
  have none : ∀ {k : Nat} {st : Step}, run[k]? = some st → st.tracked = false → False := fun h1 h2 => by
    rw [T.tracked h1] at h2; cases h2
  rcases h with ⟨c, c', l, r, h1, h2, h3⟩ | ⟨c, c', d, s, h1, h2, h3⟩ | ⟨c, c', shp, h1, h2, -⟩ | ⟨-, h1 | h1⟩ |
    ⟨h1 | h1, -⟩ | ⟨c, q, m, h1, h2, h3⟩ | ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨c, c', l, h1, h2⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, h1, -, -, h2, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ |
    ⟨_, _, _, _, _, _, _, _, -, h1, -⟩ | ⟨_, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, _, -, h1, -⟩ |
    ⟨_, _, _, _, _, _, _, -, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ |
    ⟨c, c', cap, _, _, e, h1, h2, h3, h4⟩ | ⟨c, c', cap, _, e, h1, h2, h3, h4⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, h0, -, -, -, -, -, -, -, -, -, ⟨rfl, h2⟩ | ⟨-, h1⟩, -⟩
  -- a lock from a release to the next acquisition
  · obtain ⟨_, h4, h5⟩ := T.does h1 ha id
    obtain ⟨_, h6, h7⟩ := T.does h2 hb id
    cases h5
    cases h7
    refine .inr (.inl ?_)
    rw [hh]
    refine ⟨hab, .inl ⟨c, c', l, r, h4, h6, fun k h8 h9 c'' r' => ⟨fun h => ?_, fun h => ?_⟩⟩⟩ <;>
    · obtain ⟨k', _, h10, h11, h12⟩ := T.event k _ (Nat.le_trans (T.above a (List.mem_of_getElem? ha))
        (Nat.le_of_lt h8)) (Nat.lt_trans h9 (T.below b (List.mem_of_getElem? hb))) h rfl
      cases h12
      have h13 := h3 k' (T.lt ha h11 h8) (T.lt h11 hb h9) c'' r'
      first | exact h13.1 h10 | exact h13.2 h10
  -- a start to the steps of the started context
  · obtain ⟨_, h4, h5⟩ := T.does h1 ha id
    cases h5
    obtain ⟨e, h6, h7, -, h8, -⟩ := T.step j s b h2 hb
    exact .inr (.inr (.inl ⟨c, c', d, e, hab, h4, h6, h7.symm.trans h3, h8⟩))
  -- an end to a join
  · obtain ⟨_, h4, h5⟩ := T.does h1 ha id
    obtain ⟨_, h6, h7⟩ := T.does h2 hb id
    cases h5
    cases h7
    exact .inr (.inr (.inr (.inl ⟨c, c', shp, h4, h6, hab⟩)))
  · exact (none h1 rfl).elim
  · exact (none h1 rfl).elim
  · exact (none h1 rfl).elim
  · exact (none h1 rfl).elim
  -- a question to its answer
  · obtain ⟨_, h4, h5⟩ := T.does h1 ha id
    obtain ⟨_, h6, h7⟩ := T.does h2 hb id
    cases h5
    cases h7
    refine .inr (.inl ?_)
    rw [hh]
    exact ⟨hab, .inr (.inr (.inr (.inr (.inr (.inl ⟨c, q, _, h4, h6, h3⟩)))))⟩
  -- a free to an allocation over the freed cell
  · exact .inr (.inl (by rw [hh]; exact T.reused hP hw N ha hb hab h1 h2 h3 h4 h5 h6 h7))
  -- two waits for one lock
  · obtain ⟨_, h4, h5⟩ := T.does h1 ha id
    obtain ⟨_, h6, h7⟩ := T.does h2 hb id
    cases h5
    cases h7
    refine .inr (.inl ?_)
    rw [hh]
    exact ⟨hab, .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨c, c', l, h4, h6⟩))))))⟩
  -- a releasing write to an acquiring read: no access is atomic
  · obtain ⟨_, h4, h5⟩ := T.does h1 ha id
    cases h5 with
    | access _ _ _ _ h6 =>
      rcases (hP _ _ h4).1 with h7 | h7 <;> (rw [← h6, h7] at h2; cases h2)
  iterate 9 exact (none h1 rfl).elim
  -- a handle to the steps of the context it is granted to or shared with
  · obtain ⟨_, h5, h6⟩ := T.does h1 ha id
    cases h6
    obtain ⟨e', h7, h8, -, h9, -⟩ := T.step j e b h2 hb
    refine .inr (.inl ?_)
    rw [hh]
    exact ⟨hab, .inr (.inl ⟨c, c', _, _, _, e', h5, h7, h8.symm.trans h3, h9⟩)⟩
  · obtain ⟨_, h5, h6⟩ := T.does h1 ha id
    obtain ⟨e', h7, h8, -, h9, -⟩ := T.step j e b h2 hb
    refine .inr (.inl ?_)
    rw [hh]
    cases h6 with
    | share => exact ⟨hab, .inr (.inr (.inr (.inl ⟨c, c', _, _, e', h5, h7, h8.symm.trans h3, h9⟩)))⟩
    | lend => exact ⟨hab, .inr (.inl ⟨c, c', _, _, _, e', h5, h7, h8.symm.trans h3, h9⟩)⟩
  -- no order goes through device memory
  · obtain ⟨_, h4, h5⟩ := T.does h0 ha id
    cases h5 with
    | access _ _ _ _ c1 =>
      rcases (hP _ _ h4).1 with h6 | h6 <;> cases h2.symm.trans (c1.symm.trans h6)
  · exact (none h1 rfl).elim

/-- Happens-before of the run is happens-before of the execution. -/
theorem Track.hb (T : Track x k₀ n run ix) (hw : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event)
    (N : Neat x n) (hP : ∀ i e, x.event i = some e → e.Shared) {i j : Nat} (h : StepHb run i j) :
    ∀ {a b : Nat}, ix[i]? = some a → ix[j]? = some b → a = b ∨ Hb x a b := by
  induction h with
  | @po i j s t h1 h2 h3 h4 h5 h6 =>
    intro a b ha hb
    rcases Nat.lt_or_eq_of_le (T.le ha hb h1) with hab | hab
    · obtain ⟨e, h7, h8, -, h9, -⟩ := T.step i s a h2 ha
      obtain ⟨e', h10, h11, -, h12, -⟩ := T.step j t b h3 hb
      exact .inr (hw.hbSame h7 h10 (h8.symm.trans (h4.trans h11)) h9 h12 hab)
    · exact .inl hab
  | sync h1 => exact fun ha hb => T.sync hh hw N hP h1 ha hb
  | @trans i j k h1 h2 ih1 ih2 =>
    intro a b ha hb
    have hk : k < ix.length := (List.getElem?_eq_some_iff.mp hb).1
    have hj := List.getElem?_eq_getElem (l := ix) (Nat.lt_trans (stepHb_lt h2) hk)
    rcases ih1 ha hj with rfl | h3
    · exact ih2 hj hb
    · rcases ih2 hj hb with h4 | h4
      · rw [← h4]
        exact .inr h3
      · exact .inr (.trans h3 h4)

/-- The event reads or writes the word `l`, or makes a cell that covers it. -/
def Ev.On (l : Nat) : Ev → Prop
  | .access _ e _ _ => e.loc = l
  | .alloc _ b m .. => b ≤ l ∧ l < b + m
  | _ => False

/-- The event leaves the value `v` in the word `l`: it writes it, or zeroes it with a new cell. -/
def Ev.Sets (l v : Nat) : Ev → Prop
  | .access _ e _ _ => e.kind.writes = true ∧ e.loc = l ∧ e.value = v
  | .alloc _ b m .. => (b ≤ l ∧ l < b + m) ∧ v = 0
  | _ => False

/-- The event is a plain access or makes a cell. The other events that concern a word are the relaxed accesses of
    outside
    parties, which are not ordered among themselves. -/
def Ev.Sharp : Ev → Prop
  | .access _ e _ _ => e.order = .na
  | .alloc .. => True
  | _ => False

/-- From event `k` on and before event `n` the events that concern a word are ordered as their indices, where one of
    them changes it and one is sharp. -/
def Execution.OrderedFrom (x : Execution) (k n : Nat) : Prop :=
  ∀ a b e e' l, k ≤ a → a < b → b < n → x.event a = some e → x.event b = some e' → e.On l → e'.On l →
    (e.Sharp ∨ e'.Sharp) → ((∃ v, e.Sets l v) ∨ ∃ v, e'.Sets l v) → Hb x a b

abbrev Execution.Ordered (x : Execution) (n : Nat) : Prop := x.OrderedFrom 0 n

theorem Does.on {st : Step} {e : Ev} (h : Does st e) {l : Nat} (h1 : e.On l) : st.On l ∧ (e.Sharp → st.Sharp) ∧
    ((∃ v, e.Sets l v) → st.Alters l) := by
  cases h with
  | access _ _ h2 h3 h5 => exact ⟨h3.symm.trans h1, h5.symm.trans, fun ⟨_, h4⟩ => ⟨h3.symm.trans h1, h2 ▸ h4.1⟩⟩
  | alloc => exact ⟨h1, id, fun ⟨_, h4⟩ => h4.1⟩
  | _ => exact h1.elim

/-- Where the run is memory safe and has no race, the events beside it that concern one word are ordered. -/
theorem Track.orders (T : Track x k₀ n run ix) (hw : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event)
    (N : Neat x n) (hP : ∀ i e, x.event i = some e → e.Shared) {s₀ : State} (h₀ : Fallow s₀)
    (hS : MemorySafe s₀ run) (hr : ∀ i j, ¬ StepRace s₀ run i j) : x.OrderedFrom k₀ n := by
  intro a b e e' l hka hab hbn ha hb h1 h2 h0 h3
  have busy : ∀ {e : Ev}, e.On l → e.idle = false := fun {e} h => by cases e <;> first | rfl | exact h.elim
  obtain ⟨i, st, h4, h5, h6⟩ := T.event a _ hka (Nat.lt_trans hab hbn) ha (busy h1)
  obtain ⟨j, st', h7, h8, h9⟩ := T.event b _ (Nat.le_trans hka (Nat.le_of_lt hab)) hbn hb (busy h2)
  have h10 : StepHb run i j := by
    refine ordered (fun _ _ => T.tracked) hS h₀ hr (fun k c v ev au d h => ?_) (T.lt h5 h8 hab) h4 h7 (h6.on h1).1
      (h9.on h2).1 (h0.imp (h6.on h1).2.1 (h9.on h2).2.1) (h3.imp (h6.on h1).2.2 (h9.on h2).2.2)
    obtain ⟨κ, hκ⟩ := T.at h
    obtain ⟨_, h10, h11⟩ := T.does h hκ id
    cases h11 with
    | access c1 _ _ _ _ c2 => exact ⟨c1, c2.symm.trans (hP _ _ h10).2.2.2.1⟩
  rcases T.hb hw hh N hP h10 h5 h8 with h11 | h11
  · exact absurd hab (by rw [h11]; exact Nat.lt_irrefl _)
  · exact h11

/-- Events with a crash between are ordered by it. -/
theorem Execution.OrderedFrom.whole (h1 : x.OrderedFrom k₀ n) (h2 : x.Ordered k₀) (hw : x.WellFormed)
    (h3 : ∀ a b, a < k₀ → k₀ ≤ b → b < x.size → Hb x a b) (hn : n ≤ x.size) : x.Ordered n := by
  intro a b e e' l _ hab hbn ha hb
  rcases Nat.lt_or_ge a k₀ with h4 | h4
  · rcases Nat.lt_or_ge b k₀ with h5 | h5
    · exact h2 a b e e' l (Nat.zero_le _) hab h5 ha hb
    · exact fun _ _ _ _ => h3 a b h4 h5 (Nat.lt_of_lt_of_le hbn hn)
  · exact h1 a b e e' l h4 hab hbn ha hb

end Gabbro.Core.Axiomatic
