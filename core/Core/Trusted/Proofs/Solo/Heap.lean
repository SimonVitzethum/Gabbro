module

public import Core.Trusted.Proofs.Solo.Reads

/-
  The arrays behind the handle registers of the program context, read off its events: `Cells x z n cap arr` says that
  from the start at `z` on to event `n` the arrays `arr` are those of the cells the handles `cap` name, word by word,
  and that no other cell of the program context is left. One lemma per event that changes a cell.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {hw : Hw}

/-- The handle `h` names the cell created at `a` in the start at `z`, not freed before `n`, and the words of the cell
    are `ws`. -/
structure Execution.Has (x : Execution) (z n : Nat) (h : Handle) (a : Nat) (ws : List Nat) : Prop where
  from_ : z ≤ a
  lt : a < n
  write : h.write = true
  mine : x.Mine a h.base ws.length h.gen
  kept : ∀ f, f < n → ¬ x.Frees f h.base h.gen
  word : ∀ i v, ws[i]? = some v → ∃ w, x.Newest a (h.base + i) n w v

/-- The arrays behind the handle registers from the start at `z` on to event `n`. -/
structure Execution.Cells (x : Execution) (z n : Nat) (cap : Reg → Handle) (arr : Nat → Option (List Nat)) : Prop where
  start : z ≤ n
  has : ∀ k ws, arr k = some ws → ∃ a, x.Has z n (cap k) a ws
  one : ∀ k k', arr k ≠ none → arr k' ≠ none → (cap k).base = (cap k').base → (cap k).gen = (cap k').gen → k = k'
  all : ∀ a b m g, x.Mine a b m g → z ≤ a → a < n → (∀ f, f < n → ¬ x.Frees f b g) →
    ∃ k, arr k ≠ none ∧ (cap k).base = b ∧ (cap k).gen = g
  up : ∀ k, z ≤ k → k < n → ¬ x.Down k
  tidy : x.Tidy n

/-- Event `k` changes no cell of the program context. -/
structure Execution.Still (x : Execution) (k : Nat) : Prop where
  up : ¬ x.Down k
  mine : ∀ b m g, ¬ x.Mine k b m g
  puts : ∀ l v, ¬ x.Puts k l v
  free : ∀ h d sh, x.event k ≠ some (.free 0 h d sh)

theorem Execution.Still.of_none {k : Nat} (h : x.event k = none) : x.Still k where
  up := by rintro (h' | h') <;> cases h.symm.trans h'
  mine := by rintro _ _ _ ⟨_, _, _, h'⟩; cases h.symm.trans h'
  puts := by rintro _ _ ⟨_, _, _, h'⟩; cases h.symm.trans h'
  free _ _ _ h' := by cases h.symm.trans h'

/-- An event of an outside party or of the hardware that is no crash changes no cell of the program context. -/
theorem Execution.Still.of_other {k : Nat} {e : Ev} (h : x.event k = some e) (ho : ¬ e.Of 0) : x.Still k where
  up := by rintro (h' | h') <;> cases h.symm.trans h' <;>
    exact ho (by first | exact .inr (.inl rfl) | exact .inr (.inr rfl))
  mine := by rintro _ _ _ ⟨_, _, _, h'⟩; cases h.symm.trans h'; exact ho (.inl ⟨rfl, rfl⟩)
  puts := by rintro _ _ ⟨_, _, _, h'⟩; cases h.symm.trans h'; exact ho (.inl ⟨rfl, rfl⟩)
  free _ _ _ h' := by cases h.symm.trans h'; exact ho (.inl ⟨rfl, rfl⟩)

variable {z n m : Nat} {cap : Reg → Handle} {arr : Nat → Option (List Nat)}

theorem Execution.Newest.mono {a l w v : Nat} (h : x.Newest a l n w v) (hn : n ≤ m)
    (hq : ∀ k, n ≤ k → k < m → ∀ v', ¬ x.Puts k l v') : x.Newest a l m w v where
  is := h.is.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, Nat.lt_of_lt_of_le h3 hn⟩)
    fun ⟨h1, h2, h3⟩ => ⟨h1, Nat.lt_of_lt_of_le h2 hn, h3⟩
  last u v' h1 h2 := by
    rcases Nat.lt_or_ge u n with h3 | h3
    · exact h.last u v' h1 h3
    · exact hq u h3 h2 v'

variable (S : Solo x hw)
include S

theorem Execution.Cells.still (C : x.Cells z n cap arr) (hn : n ≤ m) (hq : ∀ k, n ≤ k → k < m → x.Still k) :
    x.Cells z m cap arr := by
  have hf : ∀ {b g}, (∀ f, f < n → ¬ x.Frees f b g) → ∀ f, f < m → ¬ x.Frees f b g := fun h f hf h' => by
    rcases Nat.lt_or_ge f n with h3 | h3
    · exact h f h3 h'
    · obtain ⟨h1, d, sh, he, -⟩ := S.frees h'
      exact (hq f h3 hf).free _ _ _ he
  refine ⟨Nat.le_trans C.start hn, fun k ws h => ?_, C.one, fun a b s g h1 h2 h3 h4 => ?_, fun k h1 h2 => ?_,
    fun f h1 h d sh h2 => ?_⟩
  · obtain ⟨a, h1⟩ := C.has k ws h
    refine ⟨a, h1.from_, Nat.lt_of_lt_of_le h1.lt hn, h1.write, h1.mine, hf h1.kept, fun i v h2 => ?_⟩
    obtain ⟨w, h3⟩ := h1.word i v h2
    exact ⟨w, h3.mono hn fun k h4 h5 v' => (hq k h4 h5).puts _ _⟩
  · rcases Nat.lt_or_ge a n with h5 | h5
    · exact C.all a b s g h1 h2 h5 fun f hf => h4 f (Nat.lt_of_lt_of_le hf hn)
    · exact ((hq a h5 h3).mine _ _ _ h1).elim
  · rcases Nat.lt_or_ge k n with h5 | h5
    · exact C.up k h1 h5
    · exact (hq k h5 h2).up
  · rcases Nat.lt_or_ge f n with h5 | h5
    · exact C.tidy f h5 h d sh h2
    · exact ((hq f h5 h1).free _ _ _ h2).elim

theorem Execution.Has.alive {h : Handle} {a : Nat} {ws : List Nat} (H : x.Has z n h a ws)
    (hu : ∀ k, z ≤ k → k < n → ¬ x.Down k) : x.Alive a h.base h.gen n :=
  ⟨H.lt, fun k h1 h2 => hu k (Nat.le_trans H.from_ (Nat.le_of_lt h1)) h2, H.kept⟩

/-- The cells of two handles that name two cells share no word. -/
theorem Execution.Has.apart {h h' : Handle} {a a' : Nat} {ws ws' : List Nat} (H : x.Has z n h a ws)
    (H' : x.Has z n h' a' ws') (hu : ∀ k, z ≤ k → k < n → ¬ x.Down k) (ht : x.Tidy n)
    (hne : ¬ (h.base = h'.base ∧ h.gen = h'.gen)) {i j : Nat} (hi : i < ws.length) (hj : j < ws'.length) :
    h.base + i ≠ h'.base + j := by
  intro he
  have hneq : a' ≠ a := by
    rintro rfl
    obtain ⟨_, _, _, h1⟩ := H.mine
    obtain ⟨_, _, _, h2⟩ := H'.mine
    injection Option.some.inj (h1.symm.trans h2) with _ h3 _ h4
    exact hne ⟨h3, h4⟩
  obtain ⟨_, hc⟩ := H'.mine.created S
  rcases S.apart ht H.mine (H.alive S hu) H'.lt hc hneq
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ i) (he ▸ Nat.add_lt_add_left hj _))
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ j) (he ▸ Nat.add_lt_add_left hi _)) with ⟨f, h1, -, -, h2⟩ | ⟨k, h1, h2, h3⟩
  · exact H'.kept f (Nat.lt_trans h1 H.lt) h2
  · exact hu k (Nat.le_trans H'.from_ (Nat.le_of_lt h1)) (Nat.lt_trans h2 H.lt) h3

/-- An allocation puts a cell of zeros behind an empty handle register. -/
theorem Execution.Cells.alloc (C : x.Cells z n cap arr) {k b s g : Nat} (hk : arr k = none) (hm : x.Mine n b s g) :
    x.Cells z (n + 1) (fun q => if q = k then ⟨b, g, true⟩ else cap q)
      (fun q => if q = k then some (List.replicate s 0) else arr q) := by
  obtain ⟨o, d, sh, he⟩ := id hm
  obtain ⟨o', hc⟩ := hm.created S
  have nof : ∀ {b' g'}, ¬ x.Frees n b' g' := fun h' => by
    obtain ⟨_, _, _, h1, -⟩ := S.frees h'
    cases he.symm.trans h1
  have hf : ∀ {b' g'}, (∀ f, f < n → ¬ x.Frees f b' g') → ∀ f, f < n + 1 → ¬ x.Frees f b' g' := fun h f hf => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hf with h3 | rfl
    · exact h f h3
    · exact nof
  have new : ∀ {k' ws}, arr k' = some ws → ¬ ((cap k').base = b ∧ (cap k').gen = g) := fun {k' ws} h ⟨h1, h2⟩ => by
    obtain ⟨a, h3⟩ := C.has k' ws h
    obtain ⟨_, h4⟩ := h3.mine.created S
    rw [h1, h2] at h4
    exact Nat.lt_irrefl _ (S.same h4 hc ▸ h3.lt)
  refine ⟨Nat.le_succ_of_le C.start, fun k' ws h => ?_, fun k1 k2 h1 h2 h3 h4 => ?_, fun a b' s' g' h1 h2 h3 h4 => ?_,
    fun k' h1 h2 => ?_, fun f h1 h d sh h2 => ?_⟩
  · by_cases hq : k' = k
    · rw [if_pos hq] at h ⊢
      cases h
      refine ⟨n, C.start, Nat.lt_succ_self n, rfl, by rw [List.length_replicate]; exact hm, hf fun f hf h' => ?_,
        fun i v h => ⟨n, .inl ⟨rfl, List.eq_of_mem_replicate (List.mem_of_getElem? h), Nat.lt_succ_self n⟩,
          fun u v' h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩⟩
      obtain ⟨h1, d', sh', h2, h3, h4⟩ := S.frees h'
      obtain ⟨a, s', h5, h6, -⟩ := C.tidy f hf _ _ _ h2
      obtain ⟨_, h6⟩ := h6.created S
      rw [h3, h4] at h6
      exact Nat.lt_irrefl _ (Nat.lt_trans (S.same h6 hc ▸ h5) hf)
    · rw [if_neg hq] at h ⊢
      obtain ⟨a, h1⟩ := C.has k' ws h
      refine ⟨a, h1.from_, Nat.lt_succ_of_lt h1.lt, h1.write, h1.mine, hf h1.kept, fun i v h2 => ?_⟩
      obtain ⟨w, h3⟩ := h1.word i v h2
      refine ⟨w, h3.mono (Nat.le_succ n) fun u h4 h5 v' h6 => ?_⟩
      cases Nat.le_antisymm h4 (Nat.le_of_lt_succ h5)
      obtain ⟨_, _, _, h6⟩ := h6
      cases he.symm.trans h6
  · by_cases hq1 : k1 = k
    · by_cases hq2 : k2 = k
      · exact hq1.trans hq2.symm
      · rw [if_pos hq1, if_neg hq2] at h3 h4
        rw [if_neg hq2] at h2
        obtain ⟨ws, h2⟩ := Option.ne_none_iff_exists'.mp h2
        exact (new h2 ⟨h3.symm, h4.symm⟩).elim
    · rw [if_neg hq1] at h1 h3 h4
      by_cases hq2 : k2 = k
      · rw [if_pos hq2] at h3 h4
        obtain ⟨ws, h1⟩ := Option.ne_none_iff_exists'.mp h1
        exact (new h1 ⟨h3, h4⟩).elim
      · rw [if_neg hq2] at h2 h3 h4
        exact C.one k1 k2 h1 h2 h3 h4
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h3 with h5 | rfl
    · obtain ⟨k', h6, h7⟩ := C.all a b' s' g' h1 h2 h5 fun f hf => h4 f (Nat.lt_succ_of_lt hf)
      have hq : k' ≠ k := fun hq => h6 (hq ▸ hk)
      exact ⟨k', by rw [if_neg hq]; exact h6, by rw [if_neg hq]; exact h7⟩
    · obtain ⟨_, _, _, h1⟩ := h1
      injection Option.some.inj (he.symm.trans h1) with _ h5 _ h6
      refine ⟨k, ?_⟩
      rw [if_pos rfl, if_pos rfl]
      exact ⟨Option.some_ne_none _, h5, h6⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h5 | rfl
    · exact C.up k' h1 h5
    · exact S.not_down he rfl
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h5 | rfl
    · exact C.tidy f h5 h d sh h2
    · cases he.symm.trans h2

end Gabbro.Core.Axiomatic
