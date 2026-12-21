module

public import Core.Trusted.Proofs.AB.Inv.VisStep

/- A step of A keeps `VisInv` and `CovInv`, continued: the step case and the coverage case,
   split out of `VisStep` for size. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem visInv_step {s : State} {evs : List Ev} (r : Step) (hv : VisInv s evs) (hcov : CovInv evs)
    (hcell : ∀ c via, (r = .erase c via ∨ r = .persist c via) →
      cellSizeIn evs (toHandle via) = some (capSize s via))
    (hdev : ∀ l, r = .drainDev l → ∃ c via ev, (c, via, ev) ∈ s.devPending ∧ ev.loc = l)
    (hdevw : ∀ c via ev, r = .devWrite c via ev → ev.kind = .write)
    (hdto : ∀ c via ev v, r = .drainDevTo c via ev v → ∃ w, evs[w]? = some (.devWrite (toHandle via) ev) ∧
      ev.kind.writes = true ∧
      ∀ k, w < k → k < evs.length → evs[k]? ≠ some (.drainDev ev.loc) ∧ evs[k]? ≠ some .crash ∧
        (∀ d, evs[k]? ≠ some (.resetDev d)) ∧
        ∀ h' e' v', evs[k]? ≠ some (.drainDevTo h' e' v') ∨ e'.loc ≠ ev.loc)
    (hres : ∀ snap : Snap, r ≠ .restore snap)
    (huw : ∀ l v, r ≠ .undWrite l v) :
    VisInv (Step.apply s r) (evs ++ [readStep s evs r]) := by
  refine ⟨fun l => ?_, fun l => ?_, fun b => ?_, fun b => ?_, ?_⟩
  · rw [apply_durRegion hres]
    exact (visInv_point r hv hcov hcell hdev hdto hres huw l).1
  · rw [apply_durRegion hres]
    exact (visInv_point r hv hcov hcell hdev hdto hres huw l).2
  · rw [length_snoc, lastKeyAt_last, ← hv.labels b]
    exact labels_step s evs r hres b
  · rw [creator_step s evs r hres b, length_snoc]
    cases hread : readStep s evs r with
    | alloc c b' size _ _ _ _ _ _ _ _ =>
      by_cases hb : b' = b
      · subst hb
        simp only [lastCreationAt, get_snoc_eq, hread, ↓reduceIte]
      · simp only [lastCreationAt, get_snoc_eq, hread, hb, ↓reduceIte]
        rw [lastCreationAt_snoc (Nat.le_refl _), ← hv.creator b]
    | allocFresh c b' size _ _ _ _ _ _ _ _ _ =>
      by_cases hb : b' = b
      · subst hb
        simp only [lastCreationAt, get_snoc_eq, hread, ↓reduceIte]
      · simp only [lastCreationAt, get_snoc_eq, hread, hb, ↓reduceIte]
        rw [lastCreationAt_snoc (Nat.le_refl _), ← hv.creator b]
    | _ =>
      simp only [lastCreationAt, get_snoc_eq, hread]
      rw [lastCreationAt_snoc (Nat.le_refl _), ← hv.creator b]
  · intro l c via0 E hf
    cases r with
    | devWrite c0 via ev =>
      by_cases hl : ev.loc = l
      · have hf1 : ((c0, via, ev) :: s.devPending).find? (fun p => p.2.2.loc = l) =
            some (c0, via, ev) := by
          rw [List.find?_cons, decide_eq_true hl]
        change ((c0, via, ev) :: s.devPending).find? (fun p => p.2.2.loc = l) = some (c, via0, E) at hf
        rw [hf1] at hf
        cases hf
        refine ⟨evs.length, toHandle via0, E, ?_, by rw [hdevw c via0 E rfl]; rfl, hl, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · rw [get_snoc_eq]
          rfl
        · intro w' h' e' hw' hev
          have h2 := (List.getElem?_eq_some_iff.mp hev).1
          rw [length_snoc] at h2
          omega
        · intro k hk1 hk2 _
          rw [length_snoc] at hk2
          omega
        · intro k hk1 hk2 _
          rw [length_snoc] at hk2
          omega
        · intro k hk1 hk2 d _
          rw [length_snoc] at hk2
          omega
        · intro k hk1 hk2 _ _ _
          rw [length_snoc] at hk2
          omega
      · have hf' : s.devPending.find? (fun p => p.2.2.loc = l) = some (c, via0, E) := by
          change ((c0, via, ev) :: s.devPending).find? (fun p => p.2.2.loc = l) =
            some (c, via0, E) at hf
          rw [List.find?_cons, decide_eq_false hl] at hf
          exact hf
        obtain ⟨w, _hh, e, hw, hkind, hloc, hval, hmax, hnod, hnoc, hnoR, hnodTo⟩ := hv.pending l c via0 E hf'
        refine ⟨w, _hh, e, ?_, hkind, hloc, hval, ?_, ?_, ?_, ?_, ?_⟩
        · rw [get_snoc_lt (List.getElem?_eq_some_iff.mp hw).1]
          exact hw
        · intro w' h' e' hw' hev
          by_cases hlt : w' < evs.length
          · exact hmax w' h' e' hw' (by rw [get_snoc_lt hlt] at hev; exact hev)
          · have hlen : w' = evs.length := by
              have h2 := (List.getElem?_eq_some_iff.mp hev).1
              rw [length_snoc] at h2
              omega
            subst hlen
            rw [get_snoc_eq] at hev
            cases hev
            exact Or.inl hl
        · intro k hk1 hk2 hkEv
          by_cases hkn : k < evs.length
          · exact hnod k hk1 hkn (by rw [get_snoc_lt hkn] at hkEv; exact hkEv)
          · have hkeq : k = evs.length := by
              have h2 := (List.getElem?_eq_some_iff.mp hkEv).1
              rw [length_snoc] at h2
              omega
            subst hkeq
            rw [get_snoc_eq] at hkEv
            simp only [readStep] at hkEv
            cases hkEv
        · intro k hk1 hk2 hkEv
          by_cases hkn : k < evs.length
          · exact hnoc k hk1 hkn (by rw [get_snoc_lt hkn] at hkEv; exact hkEv)
          · have hkeq : k = evs.length := by
              have h2 := (List.getElem?_eq_some_iff.mp hkEv).1
              rw [length_snoc] at h2
              omega
            subst hkeq
            rw [get_snoc_eq] at hkEv
            simp only [readStep] at hkEv
            cases hkEv
        · intro k hk1 hk2 d hkEv
          by_cases hkn : k < evs.length
          · exact hnoR k hk1 hkn d (by rw [get_snoc_lt hkn] at hkEv; exact hkEv)
          · have hkeq : k = evs.length := by
              have h2 := (List.getElem?_eq_some_iff.mp hkEv).1
              rw [length_snoc] at h2
              omega
            subst hkeq
            rw [get_snoc_eq] at hkEv
            simp only [readStep] at hkEv
            cases hkEv
        · intro k hk1 hk2 h' e' v'
          by_cases hkn : k < evs.length
          · rcases hnodTo k hk1 hkn h' e' v' with hh | hh
            · exact Or.inl (fun hkEv => hh (by rw [get_snoc_lt hkn] at hkEv; exact hkEv))
            · exact Or.inr hh
          · have hkeq : k = evs.length := by rw [length_snoc] at hk2; omega
            subst hkeq
            rw [get_snoc_eq]
            by_cases hloc2 : e'.loc = l
            · refine Or.inl (fun hh => ?_)
              simp only [readStep] at hh
              cases hh
            · exact Or.inr hloc2
    | drainDevTo c1 via1 ev0 v0 =>
      by_cases hl : ev0.loc = l
      · obtain rfl : l = ev0.loc := hl.symm
        exfalso
        change (s.devPending.filter (fun p => p.2.2.loc ≠ ev0.loc)).find? (fun p => p.2.2.loc = ev0.loc) =
          some (c, via0, E) at hf
        have hmem : (c, via0, E) ∈ s.devPending.filter (fun p => p.2.2.loc ≠ ev0.loc) :=
          List.mem_of_find?_eq_some hf
        rw [List.mem_filter] at hmem
        have h2 := decide_eq_true_iff.mp hmem.2
        have h3 := decide_eq_true_iff.mp (List.find?_some (p := fun p : Ctx × Cap × Event => decide (p.2.2.loc = ev0.loc)) hf)
        exact h2 h3
      · have hfind : (s.devPending.filter (fun p => p.2.2.loc ≠ ev0.loc)).find? (fun p => p.2.2.loc = l) =
            s.devPending.find? (fun p => p.2.2.loc = l) := by
          induction s.devPending with
          | nil => rfl
          | cons x xs ih =>
            by_cases hx : x.2.2.loc = l
            · by_cases hx0 : x.2.2.loc = ev0.loc
              · exact (hl (hx0.symm.trans hx)).elim
              · rw [List.filter_cons, decide_eq_true hx0, if_pos rfl, List.find?_cons, List.find?_cons, decide_eq_true hx]
            · by_cases hx0 : x.2.2.loc = ev0.loc
              · rw [List.filter_cons, decide_eq_false (p := x.2.2.loc ≠ ev0.loc) (fun h => h hx0), if_neg Bool.false_ne_true,
                  List.find?_cons, decide_eq_false hx, ih]
              · rw [List.filter_cons, decide_eq_true hx0, if_pos rfl, List.find?_cons, List.find?_cons, decide_eq_false hx, ih]
        have hf' : s.devPending.find? (fun p => p.2.2.loc = l) = some (c, via0, E) := by
          change (s.devPending.filter (fun p => p.2.2.loc ≠ ev0.loc)).find? (fun p => p.2.2.loc = l) =
            some (c, via0, E) at hf
          rw [hfind] at hf
          exact hf
        obtain ⟨w, _hh, e, hw, hkind, hloc, hval, hmax, hnod, hnoc, hnoR, hnodTo⟩ := hv.pending l c via0 E hf'
        refine ⟨w, _hh, e, ?_, hkind, hloc, hval, ?_, ?_, ?_, ?_, ?_⟩
        · rw [get_snoc_lt (List.getElem?_eq_some_iff.mp hw).1]
          exact hw
        · intro w' h' e' hw' hev
          by_cases hlt : w' < evs.length
          · exact hmax w' h' e' hw' (by rw [get_snoc_lt hlt] at hev; exact hev)
          · have hlen : w' = evs.length := by
              have h2 := (List.getElem?_eq_some_iff.mp hev).1
              rw [length_snoc] at h2
              omega
            subst hlen
            rw [get_snoc_eq] at hev
            cases hev
        · intro k hk1 hk2 hkEv
          by_cases hkn : k < evs.length
          · exact hnod k hk1 hkn (by rw [get_snoc_lt hkn] at hkEv; exact hkEv)
          · have hkeq : k = evs.length := by
              have h2 := (List.getElem?_eq_some_iff.mp hkEv).1
              rw [length_snoc] at h2
              omega
            subst hkeq
            rw [get_snoc_eq] at hkEv
            simp only [readStep] at hkEv
            cases hkEv
        · intro k hk1 hk2 hkEv
          by_cases hkn : k < evs.length
          · exact hnoc k hk1 hkn (by rw [get_snoc_lt hkn] at hkEv; exact hkEv)
          · have hkeq : k = evs.length := by
              have h2 := (List.getElem?_eq_some_iff.mp hkEv).1
              rw [length_snoc] at h2
              omega
            subst hkeq
            rw [get_snoc_eq] at hkEv
            simp only [readStep] at hkEv
            cases hkEv
        · intro k hk1 hk2 d hkEv
          by_cases hkn : k < evs.length
          · exact hnoR k hk1 hkn d (by rw [get_snoc_lt hkn] at hkEv; exact hkEv)
          · have hkeq : k = evs.length := by
              have h2 := (List.getElem?_eq_some_iff.mp hkEv).1
              rw [length_snoc] at h2
              omega
            subst hkeq
            rw [get_snoc_eq] at hkEv
            simp only [readStep] at hkEv
            cases hkEv
        · intro k hk1 hk2 h' e' v'
          by_cases hkn : k < evs.length
          · rcases hnodTo k hk1 hkn h' e' v' with hh | hh
            · exact Or.inl (fun hkEv => hh (by rw [get_snoc_lt hkn] at hkEv; exact hkEv))
            · exact Or.inr hh
          · have hkeq : k = evs.length := by rw [length_snoc] at hk2; omega
            subst hkeq
            rw [get_snoc_eq]
            by_cases hloc2 : e'.loc = l
            · refine Or.inl (fun hh => ?_)
              simp only [readStep] at hh
              cases hh
              exact hl hloc2
            · exact Or.inr hloc2
    | drainDev l0 =>
      by_cases hl : l0 = l
      · obtain rfl : l = l0 := hl.symm
        exfalso
        change (s.devPending.filter (fun p => p.2.2.loc ≠ l)).find? (fun p => p.2.2.loc = l) =
          some (c, via0, E) at hf
        have hmem : (c, via0, E) ∈ s.devPending.filter (fun p => p.2.2.loc ≠ l) :=
          List.mem_of_find?_eq_some hf
        rw [List.mem_filter] at hmem
        have h2 := decide_eq_true_iff.mp hmem.2
        have h3 := decide_eq_true_iff.mp (List.find?_some (p := fun p : Ctx × Cap × Event => decide (p.2.2.loc = l)) hf)
        exact h2 h3
      · have hfind : (s.devPending.filter (fun p => p.2.2.loc ≠ l0)).find? (fun p => p.2.2.loc = l) =
            s.devPending.find? (fun p => p.2.2.loc = l) := by
          induction s.devPending with
          | nil => rfl
          | cons x xs ih =>
            by_cases hx : x.2.2.loc = l
            · by_cases hx0 : x.2.2.loc = l0
              · exact (hl (hx0.symm.trans hx)).elim
              · rw [List.filter_cons, decide_eq_true hx0, if_pos rfl, List.find?_cons, List.find?_cons, decide_eq_true hx]
            · by_cases hx0 : x.2.2.loc = l0
              · rw [List.filter_cons, decide_eq_false (p := x.2.2.loc ≠ l0) (fun h => h hx0), if_neg Bool.false_ne_true,
                  List.find?_cons, decide_eq_false hx, ih]
              · rw [List.filter_cons, decide_eq_true hx0, if_pos rfl, List.find?_cons, List.find?_cons, decide_eq_false hx, ih]
        have hf' : s.devPending.find? (fun p => p.2.2.loc = l) = some (c, via0, E) := by
          change (s.devPending.filter (fun p => p.2.2.loc ≠ l0)).find? (fun p => p.2.2.loc = l) =
            some (c, via0, E) at hf
          rw [hfind] at hf
          exact hf
        obtain ⟨w, _hh, e, hw, hkind, hloc, hval, hmax, hnod, hnoc, hnoR, hnodTo⟩ := hv.pending l c via0 E hf'
        refine ⟨w, _hh, e, ?_, hkind, hloc, hval, ?_, ?_, ?_, ?_, ?_⟩
        · rw [get_snoc_lt (List.getElem?_eq_some_iff.mp hw).1]
          exact hw
        · intro w' h' e' hw' hev
          by_cases hlt : w' < evs.length
          · exact hmax w' h' e' hw' (by rw [get_snoc_lt hlt] at hev; exact hev)
          · have hlen : w' = evs.length := by
              have h2 := (List.getElem?_eq_some_iff.mp hev).1
              rw [length_snoc] at h2
              omega
            subst hlen
            rw [get_snoc_eq] at hev
            cases hev
        · intro k hk1 hk2 hkEv
          by_cases hkn : k < evs.length
          · exact hnod k hk1 hkn (by rw [get_snoc_lt hkn] at hkEv; exact hkEv)
          · have hkeq : k = evs.length := by
              have h2 := (List.getElem?_eq_some_iff.mp hkEv).1
              rw [length_snoc] at h2
              omega
            subst hkeq
            rw [get_snoc_eq] at hkEv
            simp only [readStep] at hkEv
            exact absurd (Ev.drainDev.inj (Option.some.inj hkEv)) hl
        · intro k hk1 hk2 hkEv
          by_cases hkn : k < evs.length
          · exact hnoc k hk1 hkn (by rw [get_snoc_lt hkn] at hkEv; exact hkEv)
          · have hkeq : k = evs.length := by
              have h2 := (List.getElem?_eq_some_iff.mp hkEv).1
              rw [length_snoc] at h2
              omega
            subst hkeq
            rw [get_snoc_eq] at hkEv
            simp only [readStep] at hkEv
            cases hkEv
        · intro k hk1 hk2 d hkEv
          by_cases hkn : k < evs.length
          · exact hnoR k hk1 hkn d (by rw [get_snoc_lt hkn] at hkEv; exact hkEv)
          · have hkeq : k = evs.length := by
              have h2 := (List.getElem?_eq_some_iff.mp hkEv).1
              rw [length_snoc] at h2
              omega
            subst hkeq
            rw [get_snoc_eq] at hkEv
            simp only [readStep] at hkEv
            cases hkEv
        · intro k hk1 hk2 h' e' v'
          by_cases hkn : k < evs.length
          · rcases hnodTo k hk1 hkn h' e' v' with hh | hh
            · exact Or.inl (fun hkEv => hh (by rw [get_snoc_lt hkn] at hkEv; exact hkEv))
            · exact Or.inr hh
          · have hkeq : k = evs.length := by rw [length_snoc] at hk2; omega
            subst hkeq
            rw [get_snoc_eq]
            by_cases hloc2 : e'.loc = l
            · refine Or.inl (fun hh => ?_)
              simp only [readStep] at hh
              cases hh
            · exact Or.inr hloc2
    | resetDev d =>
      cases hf
    | crash =>
      cases hf
    | _ =>
      have hf' : s.devPending.find? (fun p => p.2.2.loc = l) = some (c, via0, E) := hf
      obtain ⟨w, _hh, e, hw, hkind, hloc, hval, hmax, hnod, hnoc, hnoR, hnodTo⟩ := hv.pending l c via0 E hf'
      refine ⟨w, _hh, e, ?_, hkind, hloc, hval, ?_, ?_, ?_, ?_, ?_⟩
      · rw [get_snoc_lt (List.getElem?_eq_some_iff.mp hw).1]
        exact hw
      · intro w' h' e' hw' hev
        by_cases hlt : w' < evs.length
        · exact hmax w' h' e' hw' (by rw [get_snoc_lt hlt] at hev; exact hev)
        · have hlen : w' = evs.length := by
            have h2 := (List.getElem?_eq_some_iff.mp hev).1
            rw [length_snoc] at h2
            omega
          subst hlen
          rw [get_snoc_eq] at hev
          cases hev
      · intro k hk1 hk2 hkEv
        by_cases hkn : k < evs.length
        · exact hnod k hk1 hkn (by rw [get_snoc_lt hkn] at hkEv; exact hkEv)
        · have hkeq : k = evs.length := by
            have h2 := (List.getElem?_eq_some_iff.mp hkEv).1
            rw [length_snoc] at h2
            omega
          subst hkeq
          rw [get_snoc_eq] at hkEv
          simp only [readStep] at hkEv
          cases hkEv
      · intro k hk1 hk2 hkEv
        by_cases hkn : k < evs.length
        · exact hnoc k hk1 hkn (by rw [get_snoc_lt hkn] at hkEv; exact hkEv)
        · have hkeq : k = evs.length := by
            have h2 := (List.getElem?_eq_some_iff.mp hkEv).1
            rw [length_snoc] at h2
            omega
          subst hkeq
          rw [get_snoc_eq] at hkEv
          simp only [readStep] at hkEv
          cases hkEv
      · intro k hk1 hk2 d hkEv
        by_cases hkn : k < evs.length
        · exact hnoR k hk1 hkn d (by rw [get_snoc_lt hkn] at hkEv; exact hkEv)
        · have hkeq : k = evs.length := by
            have h2 := (List.getElem?_eq_some_iff.mp hkEv).1
            rw [length_snoc] at h2
            omega
          subst hkeq
          rw [get_snoc_eq] at hkEv
          simp only [readStep] at hkEv
          cases hkEv

      · intro k hk1 hk2 h' e' v'
        by_cases hkn : k < evs.length
        · rcases hnodTo k hk1 hkn h' e' v' with hh | hh
          · exact Or.inl (fun hkEv => hh (by rw [get_snoc_lt hkn] at hkEv; exact hkEv))
          · exact Or.inr hh
        · have hkeq : k = evs.length := by rw [length_snoc] at hk2; omega
          subst hkeq
          rw [get_snoc_eq]
          by_cases hloc2 : e'.loc = l
          · refine Or.inl (fun hh => ?_)
            simp only [readStep] at hh
            cases hh
          · exact Or.inr hloc2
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
