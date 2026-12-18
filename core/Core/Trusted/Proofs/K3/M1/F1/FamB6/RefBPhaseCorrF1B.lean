module

public import Core.Trusted.Proofs.K3.M1.F1.FamB6.RefBTrimF1B
public import Core.Trusted.Proofs.K3.BR.PhaseCorrB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB6

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.IdealRun

/-!
  The phase the trimmed derivation reaches at a cut is the phase of the prefix list
  itself, at a family program (assignment K3-W1e): both fold the same context-`0`
  events below the cut, and the events in between (answers already counted there,
  transient runs, faults, noise and write-backs) do not move the phase. The `p0`
  original is `Proofs/K3/BR/PhaseCorrB.lean`; the list lemmas there are generic and
  reused.
  -/

/-- The phase the trimmed derivation reaches at the cut `s.length` is the phase of
    the list `s` itself, for every execution of a family program starting with `s`. -/
theorem f1_phaseAfter_eq_phaseOf {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {x : Execution} (hxB : ∃ w, M.execsB p {h with isolated := fun _ => false, wall := w} x)
    {s : List Ev} {evs : List (Nat × Ev)}
    (hstart : x.StartsWithUntimed s) (hEv : x.EventsOf 0 evs)
    (hsorted : evs.Pairwise (fun a b => a.1 < b.1)) :
    phaseAfter .p0 (evs.filter (fun p => decide (p.1 < s.length))) = phaseOf s := by
  obtain ⟨w, hx⟩ := hxB
  have hclass : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e :=
    f1_b_class (h := {h with isolated := fun _ => false, wall := w}) hInstr hentry hout
      hlabel hcpu hx
  set U : List Ev := (List.range s.length).filterMap
    (fun i => (x.event i).map Ev.untimed) with hUdef
  have hall : ∀ i ∈ List.range s.length,
      (x.event i).map Ev.untimed =
        some (((x.event i).map Ev.untimed).getD .crash) := by
    intro i hi
    have hi' : i < s.length := List.mem_range.mp hi
    rw [hstart i hi', List.getElem?_eq_getElem hi']
    rfl
  have hUmap : U = (List.range s.length).map
      (fun i => ((x.event i).map Ev.untimed).getD .crash) :=
    filterMap_eq_map_of_all_some (List.range s.length) hall
  have hsU : s.map Ev.untimed = U := by
    rw [hUmap]
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range]
    · intro i hi1 _
      rw [List.length_map] at hi1
      have hi' : i < s.length := hi1
      rw [List.getElem_map, List.getElem_map, List.getElem_range]
      show (s[i]'hi1).untimed = ((x.event i).map Ev.untimed).getD .crash
      rw [hstart i hi', List.getElem?_eq_getElem hi']
      rfl
  have hphaseU : phaseOf s = U.foldl phaseStep .p0 := by
    show s.foldl phaseStep .p0 = U.foldl phaseStep .p0
    rw [← hsU, foldl_phaseStep_map_untimed]
  have hstayU : ∀ e ∈ U, ctxCondB e = false → ∀ φ, phaseStep φ e = φ := by
    intro e he hcond φ
    obtain ⟨i, hi, hfi⟩ := List.mem_filterMap.mp he
    obtain ⟨ev, hev⟩ : ∃ ev, x.event i = some ev := by
      cases hxi : x.event i with
      | none =>
        rw [hxi] at hfi
        cases hfi
      | some ev => exact ⟨ev, rfl⟩
    have hee : e = ev.untimed := by
      rw [hev] at hfi
      exact (Option.some.inj hfi).symm
    have hcondEv : ctxCondB ev = false := by
      rw [← ctxCondB_untimed ev, ← hee]
      exact hcond
    have hform := hclass i ev hev
    rcases hform with rfl | ⟨d, rd, rfl⟩ | ⟨cell, wv, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
      ⟨pc, nw, cell, wv, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, wv, rfl⟩ | ⟨lv, rfl⟩ | ⟨l, rfl⟩
    · have htrue : ctxCondB (.send 0 ⟨0, lbl, 0⟩ ch false none) = true := rfl
      rw [hcondEv] at htrue
      cases htrue
    · have htrue : ctxCondB (.tick 0 d rd) = true := rfl
      rw [hcondEv] at htrue
      cases htrue
    · have htrue : ctxCondB (.touch 0 cell wv) = true := rfl
      rw [hcondEv] at htrue
      cases htrue
    · have htrue : ctxCondB (.recv 0 m) = true := rfl
      rw [hcondEv] at htrue
      cases htrue
    · have htrue : ctxCondB (Ev.crash) = true := rfl
      rw [hcondEv] at htrue
      cases htrue
    · have htrue : ctxCondB (.spec 0 pc nw cell wv sc ds) = true := rfl
      rw [hcondEv] at htrue
      cases htrue
    · rw [hee]
      cases φ <;> rfl
    · rw [hee]
      cases φ <;> rfl
    · rw [hee]
      cases φ <;> rfl
    · rw [hee]
      cases φ <;> rfl
  set P : List (Nat × Ev) := (List.range s.length).filterMap
    (fun i => (x.event i).bind (fun ev => if ctxCondB ev then some (i, ev) else none)) with hPdef
  have hmemP : ∀ p, p ∈ P ↔ p.1 < s.length ∧ x.event p.1 = some p.2 ∧ ctxCondB p.2 = true := by
    intro p
    constructor
    · intro hp
      obtain ⟨i, hi, hfi⟩ := List.mem_filterMap.mp hp
      have hi' : i < s.length := List.mem_range.mp hi
      cases hevi : x.event i with
      | none =>
        rw [hevi] at hfi
        cases hfi
      | some ev =>
        cases hcond : ctxCondB ev with
        | false =>
          simp only [hevi, Option.bind_some, hcond, ↓reduceIte] at hfi
          cases hfi
        | true =>
          have hpe : p = (i, ev) := by
            have h : (some ev).bind (fun ev => if ctxCondB ev then some (i, ev) else none) =
                some p := by
              rwa [hevi] at hfi
            simp only [Option.bind_some, hcond, ↓reduceIte] at h
            exact (Option.some.inj h).symm
          subst hpe
          exact ⟨hi', hevi, hcond⟩
    · intro hpp
      obtain ⟨hlt, hev, hcond⟩ := hpp
      refine List.mem_filterMap.mpr ⟨p.1, List.mem_range.mpr hlt, ?_⟩
      rw [hev]
      simp only [Option.bind_some, hcond, ↓reduceIte]
  have hpair_eq : evs.filter (fun p => decide (p.1 < s.length)) = P := by
    refine eq_of_pairwise_index (l₁ := evs.filter (fun p => decide (p.1 < s.length)))
      (l₂ := P) ?_ ?_ ?_ ?_ ?_
    · exact hsorted.filter _
    · refine pairwise_filterMap_index (l := List.range s.length) ?_ (pairwise_range_lt _)
      intro i p hp
      cases hevi : x.event i with
      | none =>
        rw [hevi] at hp
        cases hp
      | some ev =>
        cases hcond : ctxCondB ev with
        | false =>
          simp only [hevi, Option.bind_some, hcond, ↓reduceIte] at hp
          cases hp
        | true =>
          have h : (some ev).bind (fun ev => if ctxCondB ev then some (i, ev) else none) =
              some p := by
            rwa [hevi] at hp
          simp only [Option.bind_some, hcond, ↓reduceIte] at h
          have hpe : p = (i, ev) := (Option.some.inj h).symm
          rw [hpe]
    · intro p
      constructor
      · intro hp
        obtain ⟨hpmem, hpdec⟩ := List.mem_filter.mp hp
        have hplt : p.1 < s.length := by
          have hd := hpdec
          simp only [decide_eq_true_eq] at hd
          exact hd
        obtain ⟨hev, hcond'⟩ := hEv.2.1 p hpmem
        refine (hmemP p).mpr ⟨hplt, hev, ?_⟩
        exact (ctxCondB_eq_true_iff p.2).mpr hcond'
      · intro hp
        obtain ⟨hplt, hev, hcond⟩ := (hmemP p).mp hp
        have hpmem : p ∈ evs := by
          have hcond' : (p.2.ctx = 0 ∧ p.2.ofHw = false) ∨ p.2 = .crash :=
            (ctxCondB_eq_true_iff p.2).mp hcond
          exact hEv.1 p.1 p.2 hev hcond'
        exact List.mem_filter.mpr ⟨hpmem, decide_eq_true hplt⟩
    · intro p hp q hq hpq
      obtain ⟨hpmem, -⟩ := List.mem_filter.mp hp
      obtain ⟨hqmem, -⟩ := List.mem_filter.mp hq
      have hp2 := (hEv.2.1 p hpmem).1
      have hq2 := (hEv.2.1 q hqmem).1
      rw [hpq] at hp2
      have h22 : p.2 = q.2 := Option.some.inj (hp2.symm.trans hq2)
      exact Prod.ext hpq h22
    · intro p hp q hq hpq
      obtain ⟨-, hp2, -⟩ := (hmemP p).mp hp
      obtain ⟨-, hq2, -⟩ := (hmemP q).mp hq
      rw [hpq] at hp2
      have h22 : p.2 = q.2 := Option.some.inj (hp2.symm.trans hq2)
      exact Prod.ext hpq h22
  set T : List Ev := (List.range s.length).filterMap
    (fun i => (x.event i).bind (fun ev => if ctxCondB ev then some ev else none)) with hTdef
  have hTmap : (evs.filter (fun p => decide (p.1 < s.length))).map Prod.snd = T := by
    rw [hpair_eq, map_filterMap]
    refine filterMap_ext _ (fun i _ => ?_)
    cases hevi : x.event i with
    | none => rfl
    | some ev =>
      cases hcond : ctxCondB ev with
      | false => simp only [hevi, hcond, Option.bind_some, Option.map_none, Bool.false_eq_true,
          if_false, ↓reduceIte]
      | true => simp only [hevi, hcond, Option.bind_some, Option.map_some, ↓reduceIte]
  have hTuntimed : T.map Ev.untimed =
      (List.range s.length).filterMap
        (fun i => (x.event i).bind (fun ev => if ctxCondB ev then some ev.untimed else none)) := by
    rw [map_filterMap]
    refine filterMap_ext _ (fun i _ => ?_)
    cases hevi : x.event i with
    | none => rfl
    | some ev =>
      cases hcond : ctxCondB ev with
      | false => simp only [hevi, hcond, Option.bind_some, Option.map_some, Option.map_none,
          Bool.false_eq_true, if_false, ↓reduceIte]
      | true => simp only [hevi, hcond, Option.bind_some, Option.map_some, ↓reduceIte]
  have hUfilter : U.filter ctxCondB =
      (List.range s.length).filterMap
        (fun i => (x.event i).bind (fun ev => if ctxCondB ev then some ev.untimed else none)) := by
    show ((List.range s.length).filterMap (fun i => (x.event i).map Ev.untimed)).filter
        ctxCondB = _
    rw [filter_filterMap_bind]
    refine filterMap_ext _ (fun i _ => ?_)
    cases hevi : x.event i with
    | none => rfl
    | some ev =>
      cases hcond : ctxCondB ev with
      | false =>
        simp only [hevi, Option.map_some, Option.bind_some, ctxCondB_untimed, hcond, ↓reduceIte]
      | true =>
        simp only [hevi, Option.map_some, Option.bind_some, ctxCondB_untimed, hcond, ↓reduceIte]
  rw [phaseAfter_map_snd, hTmap, ← foldl_phaseStep_map_untimed T .p0, hTuntimed,
    ← hUfilter, ← foldl_phaseStep_filter_stay U hstayU .p0, ← hphaseU]

end Gabbro.Core.Goal.M1.FamB6
