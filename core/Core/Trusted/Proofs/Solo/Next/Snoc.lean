module
public import Core.Trusted.Proofs.Runs.Flow.Same.Extend

/-
  An execution of B with one event of a context added at its end (`Execution.snoc`), after every event of that context
  in program order: it is well formed, and below the new event it is the execution it goes on after.
-/
@[expose] public section
namespace Gabbro.Core.Axiomatic
open Gabbro.Core.Ref

/-- `x` with the event `e` of context `c` at its end. -/
def Execution.snoc (x : Execution) (c : Ctx) (e : Ev) : Execution :=
  { x with
    size := x.size + 1
    event := fun k => if k = x.size then some e else x.event k
    po := fun i j => x.po i j ∨ (j = x.size ∧ ∃ d, x.event i = some d ∧ d.ctx = c ∧ d.ofHw = false)
    handoff := canonicalHandoff fun k => if k = x.size then some e else x.event k
    free := fun _ => none }

section
variable {x : Execution} {c : Ctx} {e : Ev}

theorem snoc_last : (x.snoc c e).event x.size = some e := if_pos rfl

theorem snoc_event {k : Nat} (hk : k < x.size) : (x.snoc c e).event k = x.event k := if_neg (Nat.ne_of_lt hk)

/-- A shorter execution is extended by one with one more event. -/
theorem snoc_extends (hh : x.handoff = canonicalHandoff x.event) : x.Extends (x.snoc c e) :=
  ⟨Nat.le_succ _, rfl, fun _ hi => snoc_event hi, fun i j _ hj =>
    ⟨⟨fun h => h.resolve_right fun h => Nat.lt_irrefl _ (h.1 ▸ hj), .inl⟩, by
      rw [hh]
      exact ⟨canonical_below (f := (x.snoc c e).event) (g := x.event) (fun k hk => (snoc_event hk).symm) hj,
        canonical_below (f := x.event) (g := (x.snoc c e).event) (fun k hk => snoc_event hk) hj⟩⟩⟩

variable (hx : x.WellFormed)
include hx

theorem Execution.WellFormed.lt {k : Nat} {d : Ev} (h : x.event k = some d) : k < x.size :=
  (hx.domain k).mp (by rw [h]; rfl)

theorem Execution.WellFormed.end_ {k : Nat} (hk : x.size ≤ k) : x.event k = none := by
  cases h : x.event k with
  | none => rfl
  | some d => exact absurd (hx.lt h) (Nat.not_lt.mpr hk)

theorem snoc_cases {k : Nat} {d : Ev} (h : (x.snoc c e).event k = some d) :
    (k < x.size ∧ x.event k = some d) ∨ (k = x.size ∧ d = e) := by
  by_cases hk : k = x.size
  · subst hk
    rw [snoc_last] at h
    exact Or.inr ⟨rfl, (Option.some.inj h).symm⟩
  · rw [show (x.snoc c e).event k = x.event k from if_neg hk] at h
    exact Or.inl ⟨hx.lt h, h⟩

theorem snoc_po {i j : Nat} (h : (x.snoc c e).po i j) : i < j := by
  rcases h with h | ⟨rfl, _, h, _⟩
  · exact hx.hbForward _ _ (.po h)
  · exact hx.lt h

theorem snoc_forward {i j : Nat} (h : Hb (x.snoc c e) i j) : i < j := by
  induction h with
  | po h => exact snoc_po hx h
  | sw h => exact (h.forth (fun _ _ => snoc_po hx) rfl).1
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

variable (hh : x.handoff = canonicalHandoff x.event)
include hh

theorem snoc_hb {i j : Nat} (hj : j < x.size) : Hb (x.snoc c e) i j ↔ Hb x i j := by
  constructor
  · intro h
    induction h with
    | po h =>
      rcases h with h | ⟨h, _⟩
      · exact .po h
      · exact absurd hj (h ▸ Nat.lt_irrefl _)
    | sw h => exact .sw (Sw.below (x := x.snoc c e) (fun _ _ => snoc_po hx)
        (fun _ _ hb h => h.resolve_right fun h => Nat.lt_irrefl _ (h.1 ▸ hb)) rfl hh (fun k hk => (snoc_event hk).symm)
            hj h)
    | trans _ h2 ih1 ih2 => exact .trans (ih1 (Nat.lt_trans (snoc_forward hx h2) hj)) (ih2 hj)
  · intro h
    induction h with
    | po h => exact .po (Or.inl h)
    | sw h =>
        exact .sw (Sw.below (fun _ _ h => hx.hbForward _ _ (.po h)) (fun _ _ _ => Or.inl) hh rfl (fun k hk =>
            snoc_event hk) hj h)
    | trans _ h2 ih1 ih2 => exact .trans (ih1 (Nat.lt_trans (hx.hbForward _ _ h2) hj)) (ih2 hj)

/-- Below the new event nothing has changed. -/
theorem snoc_below : Below x (x.snoc c e) x.size where
  img0 := rfl
  ua0 := rfl
  domain0 := rfl
  durRegion := rfl
  event _ hk := snoc_event hk
  po j k _ hk := ⟨fun h => h.resolve_right fun h => Nat.lt_irrefl _ (h.1 ▸ hk), Or.inl⟩
  hb _ _ hk := snoc_hb hx hh hk

theorem snoc_wellFormed (hc : e.ctx = c) (ho : e.ofHw = false) : (x.snoc c e).WellFormed := by
  have old : ∀ {i j d}, x.po i j → (x.snoc c e).event i = some d → x.event i = some d := fun h h1 => by
    rw [← h1, snoc_event (hx.poIn _ _ h).1]
  have old' : ∀ {i j d}, x.po i j → (x.snoc c e).event j = some d → x.event j = some d := fun h h1 => by
    rw [← h1, snoc_event (hx.poIn _ _ h).2]
  have down : ∀ {k}, ((x.snoc c e).event k = some .crash ∨ (x.snoc c e).event k = some .crashWarm) →
      k < x.size ∧ (x.event k = some .crash ∨ x.event k = some .crashWarm) := by
    intro k h
    rcases h with h | h <;> rcases snoc_cases hx h with ⟨h1, h2⟩ | ⟨_, rfl⟩
    · exact ⟨h1, Or.inl h2⟩
    · cases ho
    · exact ⟨h1, Or.inr h2⟩
    · cases ho
  refine ⟨fun i => ?_, fun i j e1 e2 h h1 h2 => ?_, fun i h => ?_, fun i j k h1 h2 => ?_,
    fun i j e1 e2 hne h1 h2 h3 h4 h5 => ?_, fun i j e1 e2 h h1 h2 => ?_, fun i j h => canonical_shape h,
    fun k i hk hik => ?_, fun k j hk hj hkj => ?_, fun i j => snoc_forward hx, fun i j h => ?_⟩
  · change _ ↔ i < x.size + 1
    constructor
    · intro h
      obtain ⟨d, h⟩ := Option.isSome_iff_exists.mp h
      rcases snoc_cases hx h with ⟨h, _⟩ | ⟨h, _⟩
      · exact Nat.lt_succ_of_lt h
      · exact h ▸ Nat.lt_succ_self _
    · intro h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | rfl
      · rw [snoc_event h]; exact (hx.domain i).mpr h
      · rw [snoc_last]; rfl
  · rcases h with h | ⟨rfl, d, h3, h4, _⟩
    · exact hx.poSameCtx _ _ _ _ h (old h h1) (old' h h2)
    · rw [snoc_last] at h2
      rw [snoc_event (hx.lt h3), h3] at h1
      cases h1; cases h2
      exact h4.trans hc.symm
  · rcases h with h | ⟨rfl, d, h, _⟩
    · exact hx.poIrrefl _ h
    · exact Nat.lt_irrefl _ (hx.lt h)
  · rcases h1 with h1 | ⟨rfl, _⟩
    · rcases h2 with h2 | ⟨rfl, d, h3, h4, h5⟩
      · exact Or.inl (hx.poTrans _ _ _ h1 h2)
      · obtain ⟨d', h6⟩ := Option.isSome_iff_exists.mp ((hx.domain i).mpr (hx.poIn _ _ h1).1)
        exact Or.inr ⟨rfl, d', h6, (hx.poSameCtx _ _ _ _ h1 h6 h3).trans h4, (hx.poProgram _ _ _ _ h1 h6 h3).1⟩
    · rcases h2 with h2 | ⟨_, _, h2, _⟩
      · exact absurd (hx.poIn _ _ h2).1 (Nat.lt_irrefl _)
      · exact absurd (hx.lt h2) (Nat.lt_irrefl _)
  · rcases snoc_cases hx h1 with ⟨h6, h7⟩ | ⟨rfl, rfl⟩ <;> rcases snoc_cases hx h2 with ⟨h8, h9⟩ | ⟨rfl, rfl⟩
    · exact (hx.poTotal i j e1 e2 hne h7 h9 h3 h4 h5).imp Or.inl Or.inl
    · exact Or.inl (Or.inr ⟨rfl, e1, h7, h3.trans hc, h4⟩)
    · exact Or.inr (Or.inr ⟨rfl, e2, h9, h3.symm.trans hc, h5⟩)
    · exact absurd rfl hne
  · rcases h with h | ⟨rfl, d, h3, _, h5⟩
    · exact hx.poProgram _ _ _ _ h (old h h1) (old' h h2)
    · rw [snoc_last] at h2
      rw [snoc_event (hx.lt h3), h3] at h1
      cases h1; cases h2
      exact ⟨h5, ho⟩
  · obtain ⟨h1, h2⟩ := down hk
    exact (snoc_hb hx hh h1).mpr (hx.crashIn k i h2 hik)
  · obtain ⟨d, hj⟩ := hj
    obtain ⟨h1, h2⟩ := down hk
    rcases snoc_cases hx hj with ⟨h3, h4⟩ | ⟨rfl, rfl⟩
    · exact (snoc_hb hx hh h3).mpr (hx.crashOut k j h2 ⟨d, h4⟩ hkj)
    · exact .sw (Or.inr (Or.inl ⟨hkj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hk, d, snoc_last (c := c)⟩))))))⟩))
  · change i < x.size + 1 ∧ j < x.size + 1
    rcases h with h | ⟨rfl, d, h, _⟩
    · exact ⟨Nat.lt_succ_of_lt (hx.poIn _ _ h).1, Nat.lt_succ_of_lt (hx.poIn _ _ h).2⟩
    · exact ⟨Nat.lt_succ_of_lt (hx.lt h), Nat.lt_succ_self _⟩
end

section
variable {x : Execution} (hx : x.WellFormed)
include hx

theorem upTo_past {j : Nat} (hj : x.size ≤ j) : x.upTo j = x.upTo x.size := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h1 : (List.map (x.size + ·) (List.range k)).filterMap x.event = [] := by
    refine List.filterMap_eq_nil_iff.mpr fun a ha => ?_
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact hx.end_ (Nat.le_add_right _ _)
  rw [Execution.upTo, Execution.upTo, List.range_add, List.filterMap_append, h1, List.append_nil]

theorem heldList_past (c : Ctx) {j : Nat} (hj : x.size ≤ j) : x.heldList c j = x.heldList c x.size := by
  have h := upTo_past hx hj
  rw [Execution.upTo, Execution.upTo] at h
  rw [Execution.heldList, Execution.heldList, h]

theorem shapeAt_past {j : Nat} (hj : x.size ≤ j) : x.shapeAt j = x.shapeAt x.size := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, Execution.shapeAt, hx.end_ (Nat.le_add_right _ _)]
    exact ih (Nat.le_add_right _ _)

theorem not_past (hh : x.handoff = canonicalHandoff x.event) {i j : Nat} (h : Hb x i j) : j < x.size := by
  induction h with
  | po h => exact (hx.poIn _ _ h).2
  | sw h =>
    refine Nat.lt_of_not_le fun hj => ?_
    obtain ⟨d, h1⟩ := (h.forth (fun _ _ h => hx.hbForward _ _ (.po h)) hh).2
    cases (hx.end_ hj).symm.trans h1
  | trans _ _ _ ih => exact ih
end

end Gabbro.Core.Axiomatic
