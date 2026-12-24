module

public import Core.Trusted.Proofs.Solo.Heap

/-
  What a free, a store, a load and an allocation of the program context mean for the arrays behind its handle registers
  (`Execution.Cells`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {hw : Hw} {z n : Nat} {cap : Reg → Handle} {arr : Nat → Option (List Nat)}

/-- A new start: no cell of the program context is in use. -/
theorem Execution.Cells.new (h : ∀ k, arr k = none) (ht : x.Tidy z) : x.Cells z z cap arr where
  start := Nat.le_refl z
  has k ws h' := by cases (h k).symm.trans h'
  one k _ h' := absurd (h k) h'
  all _ _ _ _ _ h1 h2 := absurd h2 (Nat.not_lt.mpr h1)
  up _ h1 h2 := absurd h2 (Nat.not_lt.mpr h1)
  tidy := ht

/-- Registers without an array may hold any handle. -/
theorem Execution.Cells.other {cap' : Reg → Handle} {arr' : Nat → Option (List Nat)} (C : x.Cells z n cap arr)
    (h : ∀ k, arr' k = arr k) (h' : ∀ k, arr k ≠ none → cap' k = cap k) : x.Cells z n cap' arr' where
  start := C.start
  has k ws hk := by
    rw [h k] at hk
    rw [h' k (by rw [hk]; exact Option.some_ne_none _)]
    exact C.has k ws hk
  one k k' h1 h2 := by
    rw [h k] at h1
    rw [h k'] at h2
    rw [h' k h1, h' k' h2]
    exact C.one k k' h1 h2
  all a b m g h1 h2 h3 h4 := by
    obtain ⟨k, h5, h6⟩ := C.all a b m g h1 h2 h3 h4
    exact ⟨k, by rw [h k]; exact h5, by rw [h' k h5]; exact h6⟩
  up := C.up
  tidy := C.tidy

variable (S : Solo x hw)
include S

theorem Execution.Cells.tidy_succ (C : x.Cells z n cap arr) (h : ∀ h d sh, x.event n = some (.free 0 h d sh) →
    ∃ a m, a < n ∧ x.Mine a h.base m h.gen ∧ x.Alive a h.base h.gen n) : x.Tidy (n + 1) := fun f h1 h' d sh h2 => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h5 | rfl
  · exact C.tidy f h5 h' d sh h2
  · exact h _ _ _ h2

theorem Execution.Cells.up_succ (C : x.Cells z n cap arr) (h : ¬ x.Down n) :
    ∀ k, z ≤ k → k < n + 1 → ¬ x.Down k := fun k h1 h2 => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h5 | rfl
  · exact C.up k h1 h5
  · exact h

/-- A free empties the handle register. -/
theorem Execution.Cells.free (C : x.Cells z n cap arr) {k d sh : Nat} {ws : List Nat} (hk : arr k = some ws)
    (he : x.event n = some (.free 0 (cap k) d sh)) :
    x.Cells z (n + 1) cap (fun q => if q = k then none else arr q) := by
  obtain ⟨a, H⟩ := C.has k ws hk
  have hkn : arr k ≠ none := by rw [hk]; exact Option.some_ne_none _
  refine ⟨Nat.le_succ_of_le C.start, fun k' ws h => ?_, fun k1 k2 h1 h2 h3 h4 => ?_, fun a b' s' g' h1 h2 h3 h4 => ?_,
    C.up_succ S (S.not_down he rfl), C.tidy_succ S fun h d sh h2 => ?_⟩
  · by_cases hq : k' = k
    · rw [if_pos hq] at h; cases h
    · rw [if_neg hq] at h
      obtain ⟨a, h1⟩ := C.has k' ws h
      refine ⟨a, h1.from_, Nat.lt_succ_of_lt h1.lt, h1.write, h1.mine, fun f hf h' => ?_, fun i v h2 => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hf with h3 | rfl
        · exact h1.kept f h3 h'
        · obtain ⟨_, _, _, h4, h5, h6⟩ := S.frees h'
          cases he.symm.trans h4
          exact hq (C.one k' k (by rw [h]; exact Option.some_ne_none _) hkn h5.symm h6.symm)
      · obtain ⟨w, h3⟩ := h1.word i v h2
        refine ⟨w, h3.mono (Nat.le_succ n) fun u h4 h5 v' h6 => ?_⟩
        cases Nat.le_antisymm h4 (Nat.le_of_lt_succ h5)
        obtain ⟨_, _, _, h6⟩ := h6
        cases he.symm.trans h6
  · by_cases hq1 : k1 = k
    · rw [if_pos hq1] at h1; exact absurd rfl h1
    · by_cases hq2 : k2 = k
      · rw [if_pos hq2] at h2; exact absurd rfl h2
      · rw [if_neg hq1] at h1
        rw [if_neg hq2] at h2
        exact C.one k1 k2 h1 h2 h3 h4
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h3 with h5 | rfl
    · obtain ⟨k', h6, h7⟩ := C.all a b' s' g' h1 h2 h5 fun f hf => h4 f (Nat.lt_succ_of_lt hf)
      by_cases hq : k' = k
      · subst hq
        exact (h4 n (Nat.lt_succ_self n) ⟨_, _, _, _, he, h7⟩).elim
      · exact ⟨k', by rw [if_neg hq]; exact h6, h7⟩
    · obtain ⟨_, _, _, h1⟩ := h1
      cases he.symm.trans h1
  · cases he.symm.trans h2
    exact ⟨a, _, H.lt, H.mine, H.alive S C.up⟩

/-- A store changes one word of one array. -/
theorem Execution.Cells.store (C : x.Cells z n cap arr) {k i v lb d : Nat} {ws : List Nat} (hk : arr k = some ws)
    (hi : i < ws.length)
    (he : x.event n = some (.access (cap k) ⟨0, .write, (cap k).base + i, .na, v, none, 1, 0, lb, {}, none, none⟩
        none d)) :
    x.Cells z (n + 1) cap (fun q => if q = k then some (ws.set i v) else arr q) := by
  obtain ⟨a, H⟩ := C.has k ws hk
  have hkn : arr k ≠ none := by rw [hk]; exact Option.some_ne_none _
  have hsame : ∀ q, (if q = k then some (ws.set i v) else arr q) ≠ none → arr q ≠ none := fun q h => by
    by_cases hq : q = k
    · rw [hq]; exact hkn
    · rwa [if_neg hq] at h
  have hf : ∀ {b' g'}, (∀ f, f < n → ¬ x.Frees f b' g') → ∀ f, f < n + 1 → ¬ x.Frees f b' g' := fun h f hf => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hf with h3 | rfl
    · exact h f h3
    · intro h'
      obtain ⟨_, _, _, h1, -⟩ := S.frees h'
      cases he.symm.trans h1
  have old : ∀ {l w v' a'}, x.Newest a' l n w v' → l ≠ (cap k).base + i → x.Newest a' l (n + 1) w v' :=
    fun h hl => h.mono (Nat.le_succ n) fun u h4 h5 v' h6 => by
      cases Nat.le_antisymm h4 (Nat.le_of_lt_succ h5)
      obtain ⟨_, _, _, h6⟩ := h6
      cases he.symm.trans h6
      exact hl rfl
  refine ⟨Nat.le_succ_of_le C.start, fun k' ws' h => ?_, fun k1 k2 h1 h2 => C.one k1 k2 (hsame _ h1) (hsame _ h2),
    fun a b' s' g' h1 h2 h3 h4 => ?_, C.up_succ S (S.not_down he rfl), C.tidy_succ S fun h d sh h2 => ?_⟩
  · by_cases hq : k' = k
    · rw [if_pos hq] at h
      cases h
      subst hq
      refine ⟨a, H.from_, Nat.lt_succ_of_lt H.lt, H.write, by rw [List.length_set]; exact H.mine, hf H.kept,
        fun j v' h2 => ?_⟩
      by_cases hj : j = i
      · subst hj
        rw [List.getElem?_set_self hi] at h2
        cases h2
        exact ⟨n, .inr ⟨H.lt, Nat.lt_succ_self n, _, _, _, he⟩, fun u v' h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
      · rw [List.getElem?_set_ne (Ne.symm hj)] at h2
        obtain ⟨w, h3⟩ := H.word j v' h2
        exact ⟨w, old h3 fun h => hj (Nat.add_left_cancel h)⟩
    · rw [if_neg hq] at h
      obtain ⟨a', h1⟩ := C.has k' ws' h
      refine ⟨a', h1.from_, Nat.lt_succ_of_lt h1.lt, h1.write, h1.mine, hf h1.kept, fun j v' h2 => ?_⟩
      obtain ⟨w, h3⟩ := h1.word j v' h2
      refine ⟨w, old h3 ?_⟩
      exact h1.apart S H C.up C.tidy
        (fun h4 => hq (C.one k' k (by rw [h]; exact Option.some_ne_none _) hkn h4.1 h4.2))
        (List.getElem?_eq_some_iff.mp h2).1 hi
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h3 with h5 | rfl
    · obtain ⟨k', h6, h7⟩ := C.all a b' s' g' h1 h2 h5 fun f hf => h4 f (Nat.lt_succ_of_lt hf)
      refine ⟨k', ?_, h7⟩
      by_cases hq : k' = k
      · rw [if_pos hq]; exact Option.some_ne_none _
      · rw [if_neg hq]; exact h6
    · obtain ⟨_, _, _, h1⟩ := h1
      cases he.symm.trans h1
  · cases he.symm.trans h2

/-- A load returns the word of the array. -/
theorem Execution.Cells.load (C : x.Cells z n cap arr) {k i v d : Nat} {rf : Option Nat} {ws : List Nat}
    (hk : arr k = some ws) (hi : i < ws.length) (hr : ∀ w, rf = some w → w < n)
    (hv : ReadValue x ((cap k).base + i) rf v)
    (he : x.event n = some (.access (cap k) ⟨0, .read, (cap k).base + i, .na, v, rf, 1, 0, 0, {}, none, none⟩ none d)) :
    ws[i]? = some v := by
  obtain ⟨a, H⟩ := C.has k ws hk
  rw [List.getElem?_eq_getElem hi]
  obtain ⟨w, h⟩ := H.word i _ (List.getElem?_eq_getElem hi)
  exact congrArg some (S.reads C.tidy H.mine (H.alive S C.up) (Nat.le_add_right _ i) (Nat.add_lt_add_left hi _) h he rfl
    rfl rfl rfl hv hr).1.symm

/-- The cell behind a handle register lies in memory. -/
theorem Execution.Cells.inside (C : x.Cells z n cap arr) {k : Nat} {ws : List Nat} (hk : arr k = some ws) :
    (cap k).base + ws.length ≤ 2 ^ 64 := by
  obtain ⟨a, H⟩ := C.has k ws hk
  obtain ⟨_, h⟩ := H.mine.created S
  exact (S.rt.disjoint.1 _ _ _ _ _ _ _ _ h).2

/-- The recorded cell at the base of a live cell of the program context is that cell. -/
theorem Solo.recorded {a b m g : Nat} (hm : x.Mine a b m g) : ∀ {n : Nat}, x.Tidy n → x.Alive a b g n →
    x.cellsAt n b = some (m, g, .live) := by
  obtain ⟨o, d, sh, he⟩ := id hm
  obtain ⟨o', hc⟩ := hm.created S
  have hpos := (S.rt.disjoint.1 _ _ _ _ _ _ _ _ hc).1
  intro n
  induction n with
  | zero => exact fun _ ha => absurd ha.lt (Nat.not_lt_zero _)
  | succ n ih =>
    intro ht ha
    rw [Execution.cellsAt]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha.lt with h1 | rfl
    · have ha' : x.Alive a b g n := ⟨h1, fun k h2 h3 => ha.up k h2 (Nat.lt_succ_of_lt h3),
        fun f h2 => ha.kept f (Nat.lt_succ_of_lt h2)⟩
      have ih := ih (fun f hf => ht f (Nat.lt_succ_of_lt hf)) ha'
      have hdn := ha.up n h1 (Nat.lt_succ_self n)
      have fresh : ∀ {u s g' o l k pu}, a < u → u < n + 1 → ¬ x.Created u b s g' o l k pu := fun h2 h3 h4 => by
        have hpos' := (S.rt.disjoint.1 _ _ _ _ _ _ _ _ h4).1
        rcases S.apart ht hm ha h3 h4 (Nat.ne_of_gt h2) (Nat.lt_add_of_pos_right hpos')
          (Nat.lt_add_of_pos_right hpos) with ⟨f, h5, -, h6, -⟩ | ⟨k, h5, h6, -⟩ <;> omega
      cases hev : x.event n with
      | none => exact ih
      | some e =>
        rcases S.ev _ _ hev with h' | h' | h'
        · cases h' with
          | alloc b' n' g' o' d' sh' =>
            show (if b = b' then _ else _) = _
            by_cases hb : b = b'
            · subst hb
              exact (fresh h1 (Nat.lt_succ_self n) (.inl ⟨_, _, _, _, hev⟩)).elim
            · rw [if_neg hb]; exact ih
          | free h _ _ =>
            show (if b = h.base then _ else _) = _
            by_cases hb : b = h.base
            · subst hb
              obtain ⟨a', m', h2, h3, h4⟩ := ht n (Nat.lt_succ_self n) _ _ _ hev
              refine absurd ?_ (ha.kept n (Nat.lt_succ_self n))
              have : a' = a := by
                obtain ⟨_, h5⟩ := h3.created S
                refine Classical.byContradiction fun hne => ?_
                rcases Nat.lt_or_gt_of_ne hne with h6 | h6
                · have hpos' := (S.rt.disjoint.1 _ _ _ _ _ _ _ _ h5).1
                  rcases S.apart ht hm ha (Nat.lt_succ_of_lt h2) h5 hne (Nat.lt_add_of_pos_right hpos')
                    (Nat.lt_add_of_pos_right hpos) with ⟨f, h7, -, -, h8⟩ | ⟨k, h7, h8, h9⟩
                  · exact h4.kept f (Nat.lt_trans h7 h1) h8
                  · exact h4.up k h7 (Nat.lt_trans h8 h1) h9
                · exact fresh h6 (Nat.lt_succ_of_lt h2) h5
              subst this
              obtain ⟨_, _, _, h3⟩ := h3
              injection Option.some.inj (h3.symm.trans he) with _ _ _ h5
              exact ⟨_, _, _, _, hev, rfl, h5⟩
            · rw [if_neg hb]; exact ih
          | _ => exact ih
        · cases h' with
          | alloc c b' n' g' _ _ =>
            show (if b = b' then _ else _) = _
            by_cases hb : b = b'
            · subst hb
              exact (fresh h1 (Nat.lt_succ_self n) (.inl ⟨_, _, _, _, hev⟩)).elim
            · rw [if_neg hb]; exact ih
          | _ => exact ih
        · cases h' with
          | crash => exact (hdn (.inl hev)).elim
          | _ => exact ih
    · rw [he]
      exact if_pos rfl

/-- The label of a live cell of the program context is zero. -/
theorem Solo.label {a m n lb : Nat} {h : Handle} (hm : x.Mine a h.base m h.gen) (ht : x.Tidy n)
    (ha : x.Alive a h.base h.gen n) (hl : x.CellLabel n h lb) : lb = 0 := by
  have hr := S.recorded hm ht ha
  obtain ⟨o', hc⟩ := id (hm.created S)
  rcases hl with ⟨a', s, o, k, pu, st, h1, h2, -⟩ | ⟨h1, -⟩
  · cases S.same hc h2
    obtain ⟨_, _, _, he⟩ := hm
    rcases h2 with ⟨_, _, _, _, h2⟩ | ⟨_, _, _, _, _, h2⟩ <;> cases he.symm.trans h2
    rfl
  · exact (h1 a m _ _ _ _ _ ⟨ha.lt, hc, hr, fun h => by cases h⟩).elim

/-- Without an array behind a register every cell of the start has been freed. -/
theorem Execution.Cells.ended (C : x.Cells z n cap arr) (h : ∀ k, arr k = none) {a b m g : Nat} (hm : x.Mine a b m g)
    (hz : z ≤ a) (hn : a < n) : ∃ f, f < n ∧ x.Frees f b g := by
  refine Classical.byContradiction fun hc => ?_
  obtain ⟨k, h1, -⟩ := C.all a b m g hm hz hn fun f h1 h2 => hc ⟨f, h1, h2⟩
  exact h1 (h k)

/-- The cells of the start in use take no more room than the arrays behind the registers. -/
theorem Execution.Cells.room (C : x.Cells z n cap arr) {B : Nat}
    (h : ∀ l : List Nat, l.Nodup → (l.map fun k => ((arr k).map List.length).getD 0).sum ≤ B) (cs : List Nat)
    (hd : cs.Nodup) (hc : ∀ a ∈ cs, z ≤ a ∧ ∃ b m g, x.Mine a b m g ∧ x.Alive a b g n) :
    (cs.map x.allocSize).sum ≤ B := by
  have key : ∀ a, ∃ k, a ∈ cs → ∃ ws, arr k = some ws ∧ ws.length = x.allocSize a ∧
      ∃ m, x.Mine a (cap k).base m (cap k).gen := fun a => by
    by_cases ha : a ∈ cs
    · obtain ⟨h1, b, m, g, h2, h3⟩ := hc a ha
      obtain ⟨k, h4, rfl, rfl⟩ := C.all a b m g h2 h1 h3.lt h3.kept
      obtain ⟨ws, h5⟩ := Option.ne_none_iff_exists'.mp h4
      obtain ⟨a', H⟩ := C.has k ws h5
      obtain ⟨_, h6⟩ := H.mine.created S
      obtain ⟨_, h7⟩ := h2.created S
      cases S.same h6 h7
      obtain ⟨_, _, _, h8⟩ := H.mine
      refine ⟨k, fun _ => ⟨ws, h5, ?_, m, h2⟩⟩
      rw [Execution.allocSize, h8]
    · exact ⟨0, fun h => absurd h ha⟩
  refine Nat.le_trans (Nat.le_of_eq ?_) (h (cs.map fun a => (key a).choose) ?_)
  · rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
    obtain ⟨ws, h1, h2, -⟩ := (key a).choose_spec ha
    rw [Function.comp_apply, h1, ← h2]
    rfl
  · refine List.Pairwise.map _ (fun a b hab => hab) (List.Pairwise.imp_of_mem (fun {a b} ha hb hab he => hab ?_) hd)
    obtain ⟨_, -, -, m, h1⟩ := (key a).choose_spec ha
    obtain ⟨_, -, -, m', h2⟩ := (key b).choose_spec hb
    rw [← he] at h2
    obtain ⟨_, h1⟩ := h1.created S
    obtain ⟨_, h2⟩ := h2.created S
    exact S.same h1 h2

end Gabbro.Core.Axiomatic
