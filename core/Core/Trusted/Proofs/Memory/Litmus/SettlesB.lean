module
public import Core.Trusted.Proofs.Memory.Litmus.Build
public import Core.Trusted.Axiomatic.Liveness
import Init.Omega

/-
  The order in which updates reach the contexts (`Settles`): it holds in every chain that reads the newest update of a
  word, and a fair chain of two counters and a reader has it.
-/

public section

namespace Gabbro.Core.Axiomatic.Litmus
open Gabbro.Core.Ref

theorem canonical_below {f g : Nat → Option Ev} {n : Nat} (h : ∀ k, k < n → g k = f k) {i j : Nat} (hj : j < n)
    (H : canonicalHandoff f i j) : canonicalHandoff g i j := by
  obtain ⟨hij, H⟩ := H
  refine ⟨hij, ?_⟩
  rw [h i (Nat.lt_trans hij hj), h j hj]
  rcases H with ⟨c, c', l, rk, h1, h2, h3⟩ | H | H | H | ⟨c, hd, d, sz, a, shp, c2, b, s, g', o, l, k, p, du, ly, h1,
      h2,
    ⟨c', o', l', k', p', d', shp', ly', h3, h4⟩, h5⟩ | H | H | H
  · exact Or.inl ⟨c, c', l, rk, h1, h2, fun k k1 k2 => by rw [h k (Nat.lt_trans k2 hj)]; exact h3 k k1 k2⟩
  · exact Or.inr (Or.inl H)
  · exact Or.inr (Or.inr (Or.inl H))
  · exact Or.inr (Or.inr (Or.inr (Or.inl H)))
  · have hi := Nat.lt_trans hij hj
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hd, d, sz, a, shp, c2, b, s, g', o, l, k, p, du, ly, h1, h2,
      ⟨c', o', l', k', p', d', shp', ly', ?_, fun a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' a1 a2 => ?_⟩, h5⟩))))
    · rw [h a (Nat.lt_trans h2 hi)]; exact h3
    · rw [h a' (Nat.lt_trans a2 hi)]; exact h4 a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' a1 a2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl H)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl H))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr H))))))

/-- A list of events goes on in every longer one. -/
theorem ofList_goesOn {L : List Ev} {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} {img ua : Nat → Nat} (M : List Ev) :
    (Execution.ofList L dom0 dur img ua).Extends (Execution.ofList (L ++ M) dom0 dur img ua) := by
  have h : ∀ i, i < L.length → (L ++ M)[i]? = L[i]? := fun i hi => List.getElem?_append_left hi
  refine ⟨by show L.length ≤ (L ++ M).length; rw [List.length_append]; exact Nat.le_add_right _ _, rfl, h,
    fun i j hi hj => ⟨?_, ⟨canonical_below (fun k hk => (h k hk).symm) hj, canonical_below h hj⟩⟩⟩
  show (_ ∧ _) ↔ (_ ∧ _)
  rw [h i hi, h j hj]

variable {dur : Option (Nat × Nat)} {img : Nat → Nat} {c d d' : Ctx} {F : Loc} {k k' : AccessKind} {q q' : Option Nat}
  {f : Nat → Nat} {v : Nat → Nat}

/-- Two updates of the word `F` by `d` and `d'`, then `c` looks at it again and again: at look `i` it reads update
    `f i`. All of them relaxed. -/
@[expose] def loop (c d d' : Ctx) (F : Loc) (k k' : AccessKind) (q q' : Option Nat) (f v : Nat → Nat) (n : Nat) :
    List Ev :=
  acc d k F .rlx (v 0) q :: acc d' k' F .rlx (v 1) q' ::
    (List.range n).map fun i => acc c .read F .rlx (v (f i)) (some (f i))

theorem loop_later {n j : Nat} {e : Ev} (h : (loop c d d' F k k' q q' f v n)[j + 2]? = some e) :
    j < n ∧ e = acc c .read F .rlx (v (f j)) (some (f j)) := by
  have h' : ((List.range n).map fun i => acc c .read F .rlx (v (f i)) (some (f i)))[j]? = some e := h
  rw [List.getElem?_map] at h'
  by_cases hj : j < n
  · rw [List.getElem?_range hj] at h'
    cases h'
    exact ⟨hj, rfl⟩
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega)] at h'
    cases h'

theorem loop_at {n j : Nat} (hj : j < n) :
    (loop c d d' F k k' q q' f v n)[j + 2]? = some (acc c .read F .rlx (v (f j)) (some (f j))) := by
  show ((List.range n).map fun i => acc c .read F .rlx (v (f i)) (some (f i)))[j]? = _
  rw [List.getElem?_map, List.getElem?_range hj]
  rfl

theorem loop_small (hq : k = .write → q = none) (hq' : k' = .write → q' = none) (n : Nat) :
    Small (loop c d d' F k k' q q' f v n) := by
  intro i e h
  match i, h with
  | 0, h =>
    cases h
    exact .inl ⟨_, _, _, _, _, _, rfl, hq⟩
  | 1, h =>
    cases h
    exact .inl ⟨_, _, _, _, _, _, rfl, hq'⟩
  | i + 2, h =>
    cases (loop_later h).2
    exact .inl ⟨_, _, _, _, _, _, rfl, nofun⟩

theorem loop_hb (hq : k = .write → q = none) (hq' : k' = .write → q' = none) (h1 : d ≠ d') (h2 : d ≠ c) (h3 : d' ≠ c)
    {n i j : Nat} (hb : Hb (run (loop c d d' F k k' q q' f v n) dur img) i j) : i < j ∧ 2 ≤ i := by
  refine (loop_small hq hq' n).hb (P := fun i j => i < j ∧ 2 ≤ i) (fun i j k h1 h2 => by omega) ?_ ?_ hb
  · intro i j a b hl ha hb hab
    refine ⟨hl, ?_⟩
    match i, j, ha, hb with
    | i + 2, _, _, _ => omega
    | 0, 0, _, _ | 1, 0, _, _ | 1, 1, _, _ => omega
    | 0, 1, ha, hb =>
      cases ha
      cases hb
      exact (h1 hab).elim
    | 0, j + 2, ha, hb =>
      cases ha
      cases (loop_later hb).2
      exact (h2 hab).elim
    | 1, j + 2, ha, hb =>
      cases ha
      cases (loop_later hb).2
      exact (h3 hab).elim
  · rintro i j ⟨_, _, _, o₁, _, _, _, _, o₂, _, hl, ha, hb, -, ho⟩
    have hr : o₂ = .rlx := by
      match j, hb with
      | 0, hb | 1, hb => cases hb; rfl
      | j + 2, hb => cases (loop_later hb).2; rfl
    subst hr
    rcases ho with ⟨-, h, -⟩ | ⟨-, h⟩ <;> cases h

/-- Whatever `c` reads of the two, B allows it for ever. -/
theorem loop_memory (hk : k.writes = true) (hk' : k'.writes = true) (hq : q = none) (hq' : k' = .write ∧ q' = none ∨
    k' = .rmw ∧ q' = some 0) (h1 : d ≠ d') (h2 : d ≠ c) (h3 : d' ≠ c) (hf : ∀ i, f i ≤ 1) (n : Nat) :
    Memory (run (loop c d d' F k k' q q' f v n) dur img) := by
  have hn : k' = .write → q' = none := fun h => hq'.elim (·.2) fun h' => by rw [h] at h'; cases h'.1
  refine memory_of (loop_small (fun _ => hq) hn n) (fun j c' k₁ l o₁ v₁ rf hj hr => ?_)
    fun j c' k₁ l o₁ v₁ rf hj hr ho u hu hl => ?_
  · match j, hj with
    | 0, hj =>
      cases hj
      subst hq
      refine ⟨fun h => ?_, fun u _ h => ?_⟩
      · rw [h] at hk
        cases hk
      · have := loop_hb (fun _ => rfl) hn h1 h2 h3 h
        omega
    | 1, hj =>
      cases hj
      rcases hq' with ⟨h, -⟩ | ⟨h, rfl⟩
      · exact (hr h).elim
      · refine ⟨by omega, ⟨_, _, _, _, _, rfl, hk, fun h' => ?_⟩, fun u _ h => ?_⟩
        · rw [h] at h'
          cases h'
        · have := loop_hb (fun _ => hq) hn h1 h2 h3 h
          omega
    | j + 2, hj =>
      cases (loop_later hj).2
      have hj' := hf j
      refine ⟨by omega, ?_, fun u _ h => ?_⟩
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj' with h | h <;> rw [h]
        · exact ⟨_, _, _, _, _, rfl, hk, fun _ => rfl⟩
        · exact ⟨_, _, _, _, _, rfl, hk', fun _ => rfl⟩
      · have := loop_hb (fun _ => hq) hn h1 h2 h3 h
        omega
  · match j, hj with
    | 0, _ => omega
    | 1, hj =>
      cases hj
      rcases hq' with ⟨h, -⟩ | ⟨h, rfl⟩
      · exact (hr h).elim
      · exact ⟨0, rfl, by omega⟩
    | j + 2, hj =>
      cases (loop_later hj).2
      rcases ho with ho | ho <;> cases ho

theorem loop_length (n : Nat) : (loop c d d' F k k' q q' f v n).length = n + 2 := by
  show ((List.range n).map _).length + 1 + 1 = _
  rw [List.length_map, List.length_range]

/-- The chain in which `c` looks once more at each step. -/
@[expose] def looks (dur : Option (Nat × Nat)) (img : Nat → Nat) (c d d' : Ctx) (F : Loc) (k k' : AccessKind)
    (q q' : Option Nat) (f v : Nat → Nat) (n : Nat) : Execution := run (loop c d d' F k k' q q' f v n) dur img

theorem looks_event (m : Nat) : chainEvent (looks dur img c d d' F k k' q q' f v) m =
    some (acc c .read F .rlx (v (f m)) (some (f m))) := by
  show (loop c d d' F k k' q q' f v (m + 1))[(loop c d d' F k k' q q' f v m).length]? = _
  rw [loop_length]
  exact loop_at (Nat.lt_succ_self m)

theorem looks_updates (hk : k.writes = true) (hk' : k'.writes = true) (n : Nat) :
    (looks dur img c d d' F k k' q q' f v n).Updates 0 F ∧ (looks dur img c d d' F k k' q q' f v n).Updates 1 F :=
  ⟨.inl (.inl ⟨_, _, _, _, rfl, hk, rfl⟩), .inl (.inl ⟨_, _, _, _, rfl, hk', rfl⟩)⟩

/-- **The condition can be met.** In a chain without a crash and without a write of a part of a word, where every event
    reads the newest update of the word, the order of the events is an order of the updates as they reach memory. -/
theorem settles_of_newest {xs : Nat → Execution} (hc : ∀ n i, (xs n).event i ≠ some .crash ∧
      (xs n).event i ≠ some .crashWarm) (hf : ∀ n (i j : Nat), Hb (xs n) i j → i < j)
    (hw : ∀ n i h e a r, (xs n).event i = some (.access h e a r) → e.part = {})
    (hr : ∀ n i e l p s, (xs n).event i = some e → (l, p, s) ∈ e.looks →
      (∀ w, s = some w → w < i ∧ (xs n).Updates w l) ∧ ∀ u, u < i → (xs n).Updates u l → ∃ w, s = some w ∧ u ≤ w)
    (hm : ∀ n i l, (xs n).Updates i l → (xs (n + 1)).Updates i l)
    (hs : ∀ n i l, (xs n).Updates i l → i < (xs n).size) : Settles xs := by
  refine ⟨fun _ (i j : Nat) => i < j, fun n => ⟨fun _ i => Nat.lt_irrefl i, fun _ _ _ _ => Nat.lt_trans, fun _ i j _ _ h
      =>
    Nat.lt_or_gt_of_ne h, ?_, ?_, fun j h e a r he _ hp => (hp (hw n j h e a r he)).elim⟩, fun u => ⟨0, ?_⟩⟩
  · intro l i j p q u s hi hj hb _ _ ho
    have hij := hf n i j hb
    have hu : u ≤ i ∧ (xs n).Updates u l := by
      rcases hi with ⟨e, he, hl⟩ | ⟨h', -, h⟩
      · have := (hr n i e l p _ he hl).1 u rfl
        exact ⟨Nat.le_of_lt this.1, this.2⟩
      · cases h
        exact ⟨Nat.le_refl i, h'⟩
    rcases hj with ⟨e, he, hl⟩ | ⟨-, -, rfl⟩
    · obtain ⟨w, rfl, hw⟩ := (hr n j e l q s he hl).2 u (Nat.lt_of_le_of_lt hu.1 hij) hu.2
      exact Nat.not_lt.mpr hw ho
    · have ho : j < u := ho
      omega
  · intro j h e a r he hk
    have hl : (e.loc, e.part, e.rf) ∈ (Ev.access h e a r).looks := by
      show _ ∈ if e.kind = .write then [] else [(e.loc, e.part, e.rf)]
      rw [hk, if_neg nofun]
      exact List.mem_singleton.mpr rfl
    have h1 := hr n j _ _ _ _ he hl
    refine ⟨?_, fun u hu _ ho hl => ?_⟩
    · cases hs : e.rf with
      | none => trivial
      | some w => exact (h1.1 w hs).1
    · obtain ⟨w, hw, h2⟩ := h1.2 u hl hu
      rw [hw] at ho
      exact (Nat.not_lt.mpr h2 ho).elim
  · rintro m - ⟨-, e, l, p, s, he, hl, hu, -, ho⟩
    obtain ⟨w, rfl, hw⟩ := (hr (m + 1) _ e l p s he hl).2 u (hs m u l hu) (hm m u l hu)
    exact Nat.not_lt.mpr hw ho

theorem newest_two {n u l : Nat} (S : Small (loop c d d' F .rmw .rmw none (some 0) f v n))
    (h : (looks dur img c d d' F .rmw .rmw none (some 0) f v n).Updates u l) : u ≤ 1 := by
  match u, S.updates h with
  | 0, _ | 1, _ => omega
  | u + 2, .inl ⟨_, _, _, _, _, h, hk⟩ =>
    cases (loop_later h).2
    cases hk
  | u + 2, .inr ⟨_, h⟩ => cases (loop_later h).2

theorem newest_word {n u l : Nat} (S : Small (loop c d d' F .rmw .rmw none (some 0) f v n))
    (h : (looks dur img c d d' F .rmw .rmw none (some 0) f v n).Updates u l) : l = F := by
  match u, S.updates h with
  | 0, .inl ⟨_, _, _, _, _, h, _⟩ | 1, .inl ⟨_, _, _, _, _, h, _⟩ => cases h; rfl
  | 0, .inr ⟨_, h⟩ | 1, .inr ⟨_, h⟩ => cases h
  | u + 2, .inl ⟨_, _, _, _, _, h, hk⟩ =>
    cases (loop_later h).2
    cases hk
  | u + 2, .inr ⟨_, h⟩ => cases (loop_later h).2

theorem newest_read {n i l : Nat} {e : Ev} {p : Bytes} {s : Option Nat}
    (S : Small (loop c d d' F .rmw .rmw none (some 0) (fun _ => 1) v n))
    (he : (looks dur img c d d' F .rmw .rmw none (some 0) (fun _ => 1) v n).event i = some e) (hl : (l, p, s) ∈ e.looks)
        :
    (∀ w, s = some w → w < i ∧ (looks dur img c d d' F .rmw .rmw none (some 0) (fun _ => 1) v n).Updates w l) ∧
      ∀ u, u < i → (looks dur img c d d' F .rmw .rmw none (some 0) (fun _ => 1) v n).Updates u l →
        ∃ w, s = some w ∧ u ≤ w := by
  have hu := looks_updates (dur := dur) (img := img) (c := c) (d := d) (d' := d') (F := F) (k := .rmw) (k' := .rmw)
    (q := none) (q' := some 0) (f := fun _ => 1) (v := v) rfl rfl n
  match i, he with
  | 0, he =>
    cases he
    cases List.mem_singleton.mp hl
    exact ⟨nofun, nofun⟩
  | 1, he =>
    cases he
    cases List.mem_singleton.mp hl
    exact ⟨fun w h => by cases h; exact ⟨Nat.zero_lt_one, hu.1⟩, fun u hu _ => ⟨0, rfl, Nat.le_of_lt_succ hu⟩⟩
  | i + 2, he =>
    cases (loop_later he).2
    cases List.mem_singleton.mp hl
    exact ⟨fun w h => by cases h; exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 i), hu.2⟩,
      fun u _ h => ⟨1, rfl, newest_two S h⟩⟩

theorem newest_stays {n i l : Nat} (S : Small (loop c d d' F .rmw .rmw none (some 0) f v n))
    (h : (looks dur img c d d' F .rmw .rmw none (some 0) f v n).Updates i l) :
    (looks dur img c d d' F .rmw .rmw none (some 0) f v (n + 1)).Updates i l := by
  have hu := looks_updates (dur := dur) (img := img) (c := c) (d := d) (d' := d') (F := F) (k := .rmw) (k' := .rmw)
    (q := none) (q' := some 0) (f := f) (v := v) rfl rfl (n + 1)
  rw [newest_word S h]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (newest_two S h) with h | h
  · rw [h]
    exact hu.1
  · rw [h]
    exact hu.2

theorem fair_alone {xs : Nat → Execution} (hz : ∀ n, (xs n).size = n + 2) (c : Ctx)
    (he : ∀ n, ∃ m, n ≤ m ∧ EnabledB (fun x => ∃ n, x = xs n) (xs m) c) (n : Nat) :
    ∃ m e, n ≤ m ∧ chainEvent xs m = some e ∧ e.ctx = c ∧ (e.acts = true ∨ ∃ cell w, e = .touch c cell w) := by
  obtain ⟨m, hm, y, e, ⟨k, rfl⟩, -, hy, hev, hc, ha⟩ := he n
  rw [hz, hz] at hy
  have hk : k = m + 1 := by omega
  subst hk
  exact ⟨m, e, hm, hev, hc, ha⟩

/-- A chain that is fair in this sense: `d` counts, `d'` counts after it, and `c` looks and finds 2, again and again. -/
theorem fair_erfuellbar (h1 : d ≠ d') (h2 : d ≠ c) (h3 : d' ≠ c) :
    let xs := looks dur img c d d' F .rmw .rmw none (some 0) (fun _ => 1) (· + 1)
    (∀ n, Memory (xs n)) ∧ ChainB (fun x => ∃ n, x = xs n) xs ∧ FairChainB (fun x => ∃ n, x = xs n) xs := by
  have hS := fun n => loop_small (c := c) (d := d) (d' := d') (F := F) (k := .rmw) (k' := .rmw) (q := none)
    (q' := some 0) (f := fun _ => 1) (v := (· + 1)) nofun nofun n
  have hx : ∀ n, (looks dur img c d d' F .rmw .rmw none (some 0) (fun _ => 1) (· + 1) n).Extends
      (looks dur img c d d' F .rmw .rmw none (some 0) (fun _ => 1) (· + 1) (n + 1)) := fun n => by
    have h := ofList_goesOn (L := loop c d d' F .rmw .rmw none (some 0) (fun _ => 1) (· + 1) n) (dom0 := fun _ => 0)
      (dur := dur) (img := img) (ua := fun _ => 0) [acc c .read F .rlx 2 (some 1)]
    have e : loop c d d' F .rmw .rmw none (some 0) (fun _ => 1) (· + 1) n ++ [acc c .read F .rlx 2 (some 1)] =
        loop c d d' F .rmw .rmw none (some 0) (fun _ => 1) (· + 1) (n + 1) := by
      show _ :: _ :: _ = _ :: _ :: _
      rw [List.range_succ, List.map_append]
      rfl
    rw [e] at h
    exact h
  have hz : ∀ n, (looks dur img c d d' F .rmw .rmw none (some 0) (fun _ => 1) (· + 1) n).size = n + 2 := fun n =>
    loop_length (c := c) (d := d) (d' := d') (F := F) (k := .rmw) (k' := .rmw) (q := none) (q' := some 0) n
  refine ⟨loop_memory rfl rfl rfl (.inr ⟨rfl, rfl⟩) h1 h2 h3 fun _ => Nat.le_refl 1,
    fun n => ⟨⟨n, rfl⟩, hx n, by rw [hz, hz]⟩, (by intro _ _ _ _ _ _ h; cases h), settles_of_newest
      (fun n i => ⟨fun h => (hS n).noCrash (dur := dur) (img := img) i (.inl h), fun h =>
        (hS n).noCrash (dur := dur) (img := img) i (.inr h)⟩) (fun n i j h => (loop_hb (k := .rmw) (k' := .rmw) nofun
            nofun h1 h2 h3 h).1)
      (fun n i h e a r he => ((hS n).accessR he).2.1) (fun n i e l p s he hl => newest_read (hS n) he hl)
      (fun n i l h => newest_stays (hS n) h)
      fun n i l h => ?_, fun c' _ => fair_alone hz c'⟩
  · exact Nat.lt_of_le_of_lt (newest_two (hS n) h) (hz n ▸ Nat.lt_add_left n (Nat.lt_succ_self 1))
end Gabbro.Core.Axiomatic.Litmus
