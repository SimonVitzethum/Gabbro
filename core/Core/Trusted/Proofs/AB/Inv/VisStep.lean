module

public import Core.Trusted.Proofs.AB.Inv.Visible

/-
  Every step of A keeps `VisInv` and `CovInv` between its state and the events read so far: a step that touches no
  word leaves both; a write moves the update its word shows; an allocation or erasure sets its words to zero in
  memory and in their durable contents; a persist makes the shown updates of its cell durable; a crash makes the
  durable updates the shown ones. An erasure or persist needs the extent of its cell among the events read so far
  (`hcell`), which memory safety provides.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The extent A erases or persists through a handle. -/
def capSize (s : State) (via : Cap) : Nat := (s.cells via.loc).elim 1 fun cell => cell.size

theorem vis_keep {s s' : State} {evs : List Ev} {e : Ev} (hv : VisInv s evs) (hcov : CovInv evs) {l : Loc}
    (hw : s'.word l = s.word l) (hd : s'.durable l = s.durable l)
    (hu : updatesIn (evs ++ [e]) l (some e) = false) (hp : persistsIn (evs ++ [e]) l (some e) = false)
    (hc : isCrash (some e) = false) :
    s'.word l = valueIn (evs ++ [e]) (visibleUpdate (evs ++ [e]) l) ∧
      s'.durable l = valueIn (evs ++ [e]) (durableUpdate (evs ++ [e]) l) := by
  obtain ⟨h1, h2⟩ := snoc_neutral hcov hu hp hc
  rw [h1, h2, hw, hd, valueIn_snoc (fun u h => visibleUpdate_lt h), valueIn_snoc (fun u h => durableUpdate_lt h)]
  exact ⟨hv.word l, hv.durable l⟩

theorem vis_zero {s' : State} {evs : List Ev} {e : Ev} {l : Loc}
    (hw : s'.word l = 0) (hd : s'.durable l = 0)
    (hu : updatesIn (evs ++ [e]) l (some e) = true) (hz : zeroesIn (evs ++ [e]) l (some e) = true)
    (hval : valueIn (evs ++ [e]) (some evs.length) = 0) :
    s'.word l = valueIn (evs ++ [e]) (visibleUpdate (evs ++ [e]) l) ∧
      s'.durable l = valueIn (evs ++ [e]) (durableUpdate (evs ++ [e]) l) := by
  rw [snoc_update_visible hu, snoc_zero_durable hu (by unfold setsIn; rw [hz]; rfl), hw, hd, hval]
  exact ⟨rfl, rfl⟩

theorem coversIn_cap {evs : List Ev} {s : State} {via : Cap}
    (h : cellSizeIn evs (toHandle via) = some (capSize s via)) (l : Loc) :
    coversIn evs (toHandle via) l = (decide (via.loc ≤ l) && decide (l < via.loc + capSize s via)) := by
  unfold coversIn
  rw [h]
  rfl

theorem decide_range (a b l : Nat) :
    (decide (a ≤ l) && decide (l < a + b)) = decide (a ≤ l ∧ l < a + b) := by
  cases h1 : decide (a ≤ l) <;> cases h2 : decide (l < a + b)
  · exact (decide_eq_false fun h => by rw [decide_eq_true h.1] at h1; cases h1).symm
  · exact (decide_eq_false fun h => by rw [decide_eq_true h.1] at h1; cases h1).symm
  · exact (decide_eq_false fun h => by rw [decide_eq_true h.2] at h2; cases h2).symm
  · exact (decide_eq_true ⟨decide_eq_true_iff.mp h1, decide_eq_true_iff.mp h2⟩).symm

/-- The word and durable contents of `l` after a step of A follow the updates of the events read so far. -/
theorem visInv_point {s : State} {evs : List Ev} (r : Step) (hv : VisInv s evs) (hcov : CovInv evs)
    (hcell : ∀ c via, (r = .erase c via ∨ r = .persist c via) →
      cellSizeIn evs (toHandle via) = some (capSize s via)) (l : Loc) :
    (Step.apply s r).word l = valueIn (evs ++ [readStep s evs r]) (visibleUpdate (evs ++ [readStep s evs r]) l) ∧
      (Step.apply s r).durable l =
        valueIn (evs ++ [readStep s evs r]) (durableUpdate (evs ++ [readStep s evs r]) l) := by
  cases r with
  | access c via ev a d =>
    by_cases hw : ev.kind.writes = true ∧ ev.loc = l
    · have hu : updatesIn (evs ++ [readStep s evs (.access c via ev a d)]) l
          (some (readStep s evs (.access c via ev a d))) = true := by
        show (ev.kind.writes && decide (ev.loc = l)) = true
        rw [hw.1, decide_eq_true hw.2]
        rfl
      rw [snoc_update_visible hu, snoc_write_durable hcov rfl rfl]
      refine ⟨?_, ?_⟩
      · show (if ev.kind.writes = true then upd s.word ev.loc ev.value else s.word) l = _
        rw [if_pos hw.1]
        simp only [valueIn, get_snoc_eq]
        show (if l = ev.loc then ev.value else s.word l) = ev.value
        rw [if_pos hw.2.symm]
      · show s.durable l = _
        rw [valueIn_snoc (fun u h => durableUpdate_lt h)]
        exact hv.durable l
    · refine vis_keep hv hcov ?_ rfl ?_ rfl rfl
      · show (if ev.kind.writes = true then upd s.word ev.loc ev.value else s.word) l = s.word l
        split
        · next hk =>
          show (if l = ev.loc then ev.value else s.word l) = s.word l
          rw [if_neg (fun he => hw ⟨hk, he.symm⟩)]
        · rfl
      · show (ev.kind.writes && decide (ev.loc = l)) = false
        cases hk : ev.kind.writes
        · rfl
        · rw [decide_eq_false (fun he => hw ⟨hk, he⟩)]
          rfl
  | alloc c base size label kind purpose dur layout exec =>
    by_cases hin : base ≤ l ∧ l < base + size
    · have hz : zeroesIn (evs ++ [readStep s evs (.alloc c base size label kind purpose dur layout exec)]) l
          (some (readStep s evs (.alloc c base size label kind purpose dur layout exec))) = true := by
        show (decide (base ≤ l) && decide (l < base + size)) = true
        rw [decide_eq_true hin.1, decide_eq_true hin.2]
        rfl
      refine vis_zero ?_ ?_ (by show setsIn _ l _ = true; unfold setsIn; rw [hz]; rfl) hz ?_
      · show (if base ≤ l ∧ l < base + size then 0 else s.word l) = 0
        rw [if_pos hin]
      · show (if base ≤ l ∧ l < base + size then 0 else s.durable l) = 0
        rw [if_pos hin]
      · show valueIn (evs ++ [_]) (some evs.length) = 0
        simp only [valueIn, get_snoc_eq] <;> rfl
    · have hz : zeroesIn (evs ++ [readStep s evs (.alloc c base size label kind purpose dur layout exec)]) l
          (some (readStep s evs (.alloc c base size label kind purpose dur layout exec))) = false := by
        show (decide (base ≤ l) && decide (l < base + size)) = false
        rw [decide_range]
        exact decide_eq_false hin
      refine vis_keep hv hcov ?_ ?_ (by show setsIn _ l _ = false; unfold setsIn; rw [hz]; rfl) rfl rfl
      · show (if base ≤ l ∧ l < base + size then 0 else s.word l) = s.word l
        rw [if_neg hin]
      · show (if base ≤ l ∧ l < base + size then 0 else s.durable l) = s.durable l
        rw [if_neg hin]
  | erase c via =>
    have hs := hcell c via (Or.inl rfl)
    have hcov' : coversIn (evs ++ [readStep s evs (.erase c via)]) (toHandle via) l =
        decide (via.loc ≤ l ∧ l < via.loc + capSize s via) := by
      rw [coversIn_snoc (by rw [hs]; rfl), coversIn_cap hs, decide_range]
    by_cases hin : via.loc ≤ l ∧ l < via.loc + capSize s via
    · have hz : zeroesIn (evs ++ [readStep s evs (.erase c via)]) l (some (readStep s evs (.erase c via))) = true := by
        show coversIn (evs ++ [readStep s evs (.erase c via)]) (toHandle via) l = true
        rw [hcov']
        exact decide_eq_true hin
      refine vis_zero ?_ ?_ (by show setsIn _ l _ = true; unfold setsIn; rw [hz]; rfl) hz ?_
      · show (if via.loc ≤ l ∧ l < via.loc + capSize s via then 0 else s.word l) = 0
        rw [if_pos hin]
      · show (if via.loc ≤ l ∧ l < via.loc + capSize s via then 0 else s.durable l) = 0
        rw [if_pos hin]
      · show valueIn (evs ++ [_]) (some evs.length) = 0
        simp only [valueIn, get_snoc_eq] <;> rfl
    · have hz : zeroesIn (evs ++ [readStep s evs (.erase c via)]) l (some (readStep s evs (.erase c via))) = false := by
        show coversIn (evs ++ [readStep s evs (.erase c via)]) (toHandle via) l = false
        rw [hcov']
        exact decide_eq_false hin
      refine vis_keep hv hcov ?_ ?_ (by show setsIn _ l _ = false; unfold setsIn; rw [hz]; rfl) rfl rfl
      · show (if via.loc ≤ l ∧ l < via.loc + capSize s via then 0 else s.word l) = s.word l
        rw [if_neg hin]
      · show (if via.loc ≤ l ∧ l < via.loc + capSize s via then 0 else s.durable l) = s.durable l
        rw [if_neg hin]
  | persist c via =>
    have hs := hcell c via (Or.inr rfl)
    have hcov' : coversIn (evs ++ [readStep s evs (.persist c via)]) (toHandle via) l =
        decide (via.loc ≤ l ∧ l < via.loc + capSize s via) := by
      rw [coversIn_snoc (by rw [hs]; rfl), coversIn_cap hs, decide_range]
    by_cases hin : via.loc ≤ l ∧ l < via.loc + capSize s via
    · have hp : persistsIn (evs ++ [readStep s evs (.persist c via)]) l (some (readStep s evs (.persist c via))) = true := by
        show coversIn (evs ++ [readStep s evs (.persist c via)]) (toHandle via) l = true
        rw [hcov']
        exact decide_eq_true hin
      have hv' := snoc_visible_keep (e := readStep s evs (.persist c via)) hcov (l := l) rfl rfl
      rw [hv', snoc_persist hcov rfl hp rfl, valueIn_snoc (fun u h => visibleUpdate_lt h)]
      refine ⟨hv.word l, ?_⟩
      show (if via.loc ≤ l ∧ l < via.loc + capSize s via then s.word l else s.durable l) = _
      rw [if_pos hin]
      exact hv.word l
    · have hp : persistsIn (evs ++ [readStep s evs (.persist c via)]) l (some (readStep s evs (.persist c via))) = false := by
        show coversIn (evs ++ [readStep s evs (.persist c via)]) (toHandle via) l = false
        rw [hcov']
        exact decide_eq_false hin
      refine vis_keep hv hcov rfl ?_ rfl hp rfl
      show (if via.loc ≤ l ∧ l < via.loc + capSize s via then s.word l else s.durable l) = s.durable l
      rw [if_neg hin]
  | crash =>
    show s.durable l = valueIn (evs ++ [Ev.crash]) (visibleUpdate (evs ++ [Ev.crash]) l) ∧
      s.durable l = valueIn (evs ++ [Ev.crash]) (durableUpdate (evs ++ [Ev.crash]) l)
    rw [snoc_crash_visible hcov, snoc_crash_durable hcov, valueIn_snoc (fun u h => durableUpdate_lt h)]
    exact ⟨hv.durable l, hv.durable l⟩
  | fault l' v =>
    by_cases hl : l' = l
    · subst hl
      have hu : updatesIn (evs ++ [readStep s evs (.fault l' v)]) l' (some (readStep s evs (.fault l' v))) = true := by
        show (zeroesIn (evs ++ [Ev.fault l' v]) l' (some (Ev.fault l' v)) || decide (l' = l')) = true
        rw [decide_eq_true rfl, Bool.or_true]
      rw [snoc_update_visible hu, snoc_zero_durable hu hu]
      refine ⟨?_, ?_⟩
      · show (if l' = l' then v else s.word l') = valueIn (evs ++ [Ev.fault l' v]) (some evs.length)
        rw [if_pos rfl]
        simp only [valueIn, get_snoc_eq]
      · show (if l' = l' then v else s.durable l') = valueIn (evs ++ [Ev.fault l' v]) (some evs.length)
        rw [if_pos rfl]
        simp only [valueIn, get_snoc_eq]
    · refine vis_keep hv hcov ?_ ?_ ?_ rfl rfl
      · show (if l = l' then v else s.word l) = s.word l
        rw [if_neg (fun h => hl h.symm)]
      · show (if l = l' then v else s.durable l) = s.durable l
        rw [if_neg (fun h => hl h.symm)]
      · show (zeroesIn (evs ++ [Ev.fault l' v]) l (some (Ev.fault l' v)) || decide (l' = l)) = false
        rw [decide_eq_false hl]
        rfl
  | writeBack l' =>
    by_cases hl : l' = l
    · subst hl
      have hp : persistsIn (evs ++ [readStep s evs (.writeBack l')]) l' (some (readStep s evs (.writeBack l'))) =
          true := by
        show decide (l' = l') = true
        exact decide_eq_true rfl
      have hv' := snoc_visible_keep (e := readStep s evs (.writeBack l')) hcov (l := l') rfl rfl
      rw [hv', snoc_persist hcov rfl hp rfl, valueIn_snoc (fun u h => visibleUpdate_lt h)]
      refine ⟨hv.word l', ?_⟩
      show (if l' = l' then s.word l' else s.durable l') = _
      rw [if_pos rfl]
      exact hv.word l'
    · have hp : persistsIn (evs ++ [readStep s evs (.writeBack l')]) l (some (readStep s evs (.writeBack l'))) =
          false := by
        show decide (l' = l) = false
        exact decide_eq_false hl
      refine vis_keep hv hcov rfl ?_ rfl hp rfl
      show (if l = l' then s.word l' else s.durable l) = s.durable l
      rw [if_neg (fun h => hl h.symm)]
  | _ => exact vis_keep hv hcov rfl rfl rfl rfl rfl

/-- A step of A keeps `VisInv`. -/
theorem visInv_step {s : State} {evs : List Ev} (r : Step) (hv : VisInv s evs) (hcov : CovInv evs)
    (hcell : ∀ c via, (r = .erase c via ∨ r = .persist c via) →
      cellSizeIn evs (toHandle via) = some (capSize s via)) :
    VisInv (Step.apply s r) (evs ++ [readStep s evs r]) :=
  ⟨fun l => (visInv_point r hv hcov hcell l).1, fun l => (visInv_point r hv hcov hcell l).2⟩

/-- A step of A keeps `CovInv`. -/
theorem covInv_step {s : State} {evs : List Ev} (r : Step) (hcov : CovInv evs)
    (hcell : ∀ c via, (r = .erase c via ∨ r = .persist c via) →
      cellSizeIn evs (toHandle via) = some (capSize s via)) :
    CovInv (evs ++ [readStep s evs r]) := by
  intro u c h hu
  by_cases hul : u < evs.length
  · rw [get_snoc_lt hul] at hu
    cases hs : cellSizeIn evs h with
    | none => have := hcov u c h hu; rw [hs] at this; cases this
    | some n => rw [cellSizeIn_snoc hs]; rfl
  · have hlen : u < evs.length + 1 := by
      rcases hu with hu | hu <;>
        exact (by rw [← length_snoc evs (readStep s evs r)]; exact (List.getElem?_eq_some_iff.mp hu).1)
    have hue : u = evs.length := by omega
    subst hue
    rw [get_snoc_eq] at hu
    cases r with
    | erase c' via =>
      rcases hu with hu | hu <;> cases hu
      rw [cellSizeIn_snoc (hcell _ via (Or.inl rfl))]
      rfl
    | persist c' via =>
      rcases hu with hu | hu <;> cases hu
      rw [cellSizeIn_snoc (hcell _ via (Or.inr rfl))]
      rfl
    | _ => rcases hu with hu | hu <;> cases hu

end Gabbro.Core.AB
