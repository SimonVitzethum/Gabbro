module

public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.ResidMarkLock
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-- The lock release-or-crash clause of `PBigRunOkResid` over a reachable
    run. -/
theorem pBig_lock_release_or_crash {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    {u0 : CSys} (hu0 : PBigInvR u0)
    {es : List (Option CEv)} {u : CSys} (hr : ReachesBy (M.step p_big h) u0 es u) :
    ∀ (i j : Nat) (c c' : Ctx) (l r r' : Nat), i < j →
      (emitted CEv.emit es)[i]? = some (.lockAcquire c l r) →
      (emitted CEv.emit es)[j]? = some (.lockAcquire c' l r') →
      (∃ t, i < t ∧ t < j ∧ (emitted CEv.emit es)[t]? = some (.lockRelease c l)) ∨
      (∃ k, i < k ∧ k < j ∧ (emitted CEv.emit es)[k]? = some .crash) := by
  intro i j c c' l r r' hij hi hj
  have hilen : i < (emitted CEv.emit es).length :=
    (List.getElem?_eq_some_iff.mp hi).1
  have hjlen : j < (emitted CEv.emit es).length :=
    (List.getElem?_eq_some_iff.mp hj).1
  have hfxi := pBig_run_stepR (pBigStepClassR_of_extra hM hc hf hpw) hu0 hr hi
  have hcj : c = 0 ∧ l = 0 ∧ r = 0 := by
    rcases hfxi with ⟨d, rd, h1⟩ | ⟨cell, w, h1⟩ | hfX
    · cases h1
    · cases h1
    · exact pBigForm_lockAcq00 hfX.1
  obtain ⟨rfl, rfl, rfl⟩ := hcj
  have hfxj := pBig_run_stepR (pBigStepClassR_of_extra hM hc hf hpw) hu0 hr hj
  have hcj' : c' = 0 ∧ r' = 0 := by
    rcases hfxj with ⟨d, rd, h1⟩ | ⟨cell, w, h1⟩ | hfX
    · cases h1
    · cases h1
    · obtain ⟨h1, -, h2⟩ := pBigForm_lockAcq00 hfX.1
      exact ⟨h1, h2⟩
  obtain ⟨rfl, rfl⟩ := hcj'
  obtain ⟨t1, u1, u1m, e1, off1, he1, hr1, hu1, hstep1, hoff1, hlen1, hlen2, hkoff1⟩ :=
    pBig_step_eventR hM hc hf hpw hu0 hr hi
  obtain ⟨t2, u2, u2m, e2, off2, he2, hr2, hu2, hstep2, hoff2, hlen3, hlen4, hkoff2⟩ :=
    pBig_step_eventR hM hc hf hpw hu0 hr hj
  have hoff01 : off1 = 0 := by
    have hle : ∀ o : Option Step, o.toList.length ≤ 1 := fun o => by cases o <;> simp
    have hoff3 : off1 < 3 := by
      have h2 := List.getElem?_eq_some_iff.mp hoff1
      obtain ⟨hlt, -⟩ := h2
      cases e1 with
      | none => simp only [CEv.emit, Option.toList_none, List.length_nil] at hlt; omega
      | some ev =>
        cases ev with
        | act c r _ d cell w rd =>
          have hr2 := hle r
          simp only [CEv.emit, Option.toList_some, List.length_append,
            List.length_cons, List.length_nil] at hlt
          omega
        | env r0 => simp only [CEv.emit, List.length_cons, List.length_nil] at hlt; omega
        | spec c2 pc n cell w sc ds =>
          simp only [CEv.emit, List.length_cons, List.length_nil] at hlt; omega
        | noise cell w => simp only [CEv.emit, List.length_cons, List.length_nil] at hlt; omega
        | glitch c2 pc r0 v cap =>
          simp only [CEv.emit, List.length_cons, List.length_nil] at hlt; omega
    interval_cases off1
    · rfl
    · cases e1 with
      | none => simp only [CEv.emit, Option.toList_none, List.getElem?_nil, reduceCtorEq] at hoff1
      | some ev =>
        cases ev with
        | act c r _ d cell w rd =>
          cases r <;> simp only [CEv.emit, Option.toList_some, Option.toList_none,
            List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
            List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hoff1
        | env r0 => simp only [CEv.emit, List.getElem?_cons_succ, List.getElem?_nil,
            reduceCtorEq] at hoff1
        | spec c2 pc n cell w sc ds => simp only [CEv.emit, List.getElem?_cons_succ,
            List.getElem?_nil, reduceCtorEq] at hoff1
        | noise cell w => simp only [CEv.emit, List.getElem?_cons_succ,
            List.getElem?_nil, reduceCtorEq] at hoff1
        | glitch c2 pc r0 v cap => simp only [CEv.emit, List.getElem?_cons_succ,
            List.getElem?_nil, reduceCtorEq] at hoff1
    · cases e1 with
      | none => simp only [CEv.emit, Option.toList_none, List.getElem?_nil, reduceCtorEq] at hoff1
      | some ev =>
        cases ev with
        | act c r _ d cell w rd =>
          cases r <;> simp only [CEv.emit, Option.toList_some, Option.toList_none,
            List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
            List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hoff1
        | env r0 => simp only [CEv.emit, List.getElem?_cons_succ, List.getElem?_nil,
            reduceCtorEq] at hoff1
        | spec c2 pc n cell w sc ds => simp only [CEv.emit, List.getElem?_cons_succ,
            List.getElem?_nil, reduceCtorEq] at hoff1
        | noise cell w => simp only [CEv.emit, List.getElem?_cons_succ,
            List.getElem?_nil, reduceCtorEq] at hoff1
        | glitch c2 pc r0 v cap => simp only [CEv.emit, List.getElem?_cons_succ,
            List.getElem?_nil, reduceCtorEq] at hoff1
  have hoff02 : off2 = 0 := by
    have hle : ∀ o : Option Step, o.toList.length ≤ 1 := fun o => by cases o <;> simp
    have hoff3 : off2 < 3 := by
      have h2 := List.getElem?_eq_some_iff.mp hoff2
      obtain ⟨hlt, -⟩ := h2
      cases e2 with
      | none => simp only [CEv.emit, Option.toList_none, List.length_nil] at hlt; omega
      | some ev =>
        cases ev with
        | act c r _ d cell w rd =>
          have hr2 := hle r
          simp only [CEv.emit, Option.toList_some, List.length_append,
            List.length_cons, List.length_nil] at hlt
          omega
        | env r0 => simp only [CEv.emit, List.length_cons, List.length_nil] at hlt; omega
        | spec c2 pc n cell w sc ds =>
          simp only [CEv.emit, List.length_cons, List.length_nil] at hlt; omega
        | noise cell w => simp only [CEv.emit, List.length_cons, List.length_nil] at hlt; omega
        | glitch c2 pc r0 v cap =>
          simp only [CEv.emit, List.length_cons, List.length_nil] at hlt; omega
    interval_cases off2
    · rfl
    · cases e2 with
      | none => simp only [CEv.emit, Option.toList_none, List.getElem?_nil, reduceCtorEq] at hoff2
      | some ev =>
        cases ev with
        | act c r _ d cell w rd =>
          cases r <;> simp only [CEv.emit, Option.toList_some, Option.toList_none,
            List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
            List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hoff2
        | env r0 => simp only [CEv.emit, List.getElem?_cons_succ, List.getElem?_nil,
            reduceCtorEq] at hoff2
        | spec c2 pc n cell w sc ds => simp only [CEv.emit, List.getElem?_cons_succ,
            List.getElem?_nil, reduceCtorEq] at hoff2
        | noise cell w => simp only [CEv.emit, List.getElem?_cons_succ,
            List.getElem?_nil, reduceCtorEq] at hoff2
        | glitch c2 pc r0 v cap => simp only [CEv.emit, List.getElem?_cons_succ,
            List.getElem?_nil, reduceCtorEq] at hoff2
    · cases e2 with
      | none => simp only [CEv.emit, Option.toList_none, List.getElem?_nil, reduceCtorEq] at hoff2
      | some ev =>
        cases ev with
        | act c r _ d cell w rd =>
          cases r <;> simp only [CEv.emit, Option.toList_some, Option.toList_none,
            List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
            List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hoff2
        | env r0 => simp only [CEv.emit, List.getElem?_cons_succ, List.getElem?_nil,
            reduceCtorEq] at hoff2
        | spec c2 pc n cell w sc ds => simp only [CEv.emit, List.getElem?_cons_succ,
            List.getElem?_nil, reduceCtorEq] at hoff2
        | noise cell w => simp only [CEv.emit, List.getElem?_cons_succ,
            List.getElem?_nil, reduceCtorEq] at hoff2
        | glitch c2 pc r0 v cap => simp only [CEv.emit, List.getElem?_cons_succ,
            List.getElem?_nil, reduceCtorEq] at hoff2
  have hstate1 : u0.ref.after ((emitted CEv.emit es).take i) = u1.ref := by
    have hsplit : emitted CEv.emit es =
        emitted CEv.emit (es.take t1) ++ emitted CEv.emit (es.drop t1) := by
      nth_rewrite 1 [← List.take_append_drop t1 es]
      simp only [emitted, List.flatMap_append]
    have hi_eq : i = (emitted CEv.emit (es.take t1)).length := by omega
    rw [hsplit, hi_eq, List.take_left]
    exact (pBig_ref_after_emitted hr1).symm
  have hstate2 : u0.ref.after ((emitted CEv.emit es).take j) = u2.ref := by
    have hsplit : emitted CEv.emit es =
        emitted CEv.emit (es.take t2) ++ emitted CEv.emit (es.drop t2) := by
      nth_rewrite 1 [← List.take_append_drop t2 es]
      simp only [emitted, List.flatMap_append]
    have hj_eq : j = (emitted CEv.emit (es.take t2)).length := by omega
    rw [hsplit, hj_eq, List.take_left]
    exact (pBig_ref_after_emitted hr2).symm
  have hlocks1 : (u0.ref.after ((emitted CEv.emit es).take (i + 1))).locks 0 =
      some (0, 0) := by
    have htake : (emitted CEv.emit es).take (i + 1) =
        (emitted CEv.emit es).take i ++ [.lockAcquire 0 0 0] := by
      rw [List.take_succ, hi]
      simp only [Option.toList_some]
    rw [htake, pBig_after_append, hstate1]
    show (Step.apply u1.ref (.lockAcquire 0 0 0)).locks 0 = some (0, 0)
    simp only [Step.apply, updAtSelf]
  have hlocks2 : (u0.ref.after ((emitted CEv.emit es).take j)).locks 0 = none := by
    rw [hstate2]
    cases hstep2 with
    | act hfin hout hstarted hended hinstr hexec =>
      have hc0 := pBig_ctx_eq_zero hu2.inv hstarted
      subst hc0
      cases hexec with
      | lock _ _ hpn1 _ => exact hpn1
      | _ =>
        have hoff3 : off2 < 3 := by
          have h2 := List.getElem?_eq_some_iff.mp hoff2
          obtain ⟨hlt, -⟩ := h2
          simp only [CEv.emit, Option.toList_some, List.length_append, List.length_cons,
            List.length_nil] at hlt
          omega
        subst hoff02
        simp only [CEv.emit, Option.toList_some, List.getElem?_cons_zero,
          Option.some.injEq] at hoff2
        cases hoff2
    | env houtStep =>
      simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq] at hoff2
      subst hoff2
      simp only [OutsideStep] at houtStep
    | spec hfin hout hstarted hended hpcEq hwin htrans =>
      simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq] at hoff2
      cases hoff2
    | noise htouches =>
      simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq] at hoff2
      cases hoff2
    | glitch hfin hcpu hout hstarted hended =>
      rw [hc] at hcpu
      cases hcpu
  have hseg : (u0.ref.after ((emitted CEv.emit es).take (i + 1))).after
        (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1))) =
      u0.ref.after ((emitted CEv.emit es).take j) := by
    have htake : (emitted CEv.emit es).take (i + 1) ++
        (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1))) =
        (emitted CEv.emit es).take j := by
      have h1 : (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1))) =
          ((emitted CEv.emit es).take j).drop (i + 1) := by
        rw [List.drop_take]
        congr 1
        omega
      rw [h1]
      have h2 : (emitted CEv.emit es).take (i + 1) =
          ((emitted CEv.emit es).take j).take (i + 1) := by
        rw [List.take_take]
        simp only [show min (i + 1) j = i + 1 by omega]
      rw [h2]
      exact (List.take_append_drop (i + 1) ((emitted CEv.emit es).take j)).symm
    rw [← htake, pBig_after_append]
  have hacqSeg : ∀ t, t < (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1))).length →
      ∀ c0 l0 rk, (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1)))[t]? =
        some (.lockAcquire c0 l0 rk) → c0 = 0 ∧ l0 = 0 ∧ rk = 0 := by
    intro t ht c0 l0 rk ht'
    have htlt : i + 1 + t < j := by
      simp only [List.length_take, List.length_drop] at ht
      omega
    have htfull : (emitted CEv.emit es)[i + 1 + t]? = some (.lockAcquire c0 l0 rk) := by
      have h1 : (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1)))[t]? =
          ((emitted CEv.emit es).drop (i + 1))[t]? :=
        getElem?_take_of_ltR (by simp only [List.length_take, List.length_drop] at ht ⊢; omega)
      rw [h1] at ht'
      have h2 : ((emitted CEv.emit es).drop (i + 1))[t]? =
          (emitted CEv.emit es)[i + 1 + t]? := by
        rw [List.getElem?_drop]
      rwa [h2] at ht'
    have hfXt := pBig_run_stepR (pBigStepClassR_of_extra hM hc hf hpw) hu0 hr htfull
    rcases hfXt with ⟨d, rd, h1⟩ | ⟨cell, w, h1⟩ | hfXt
    · cases h1
    · cases h1
    · exact pBigForm_lockAcq00 hfXt.1
  have hrelSeg : ∀ t, t < (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1))).length →
      ∀ c0 l0, (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1)))[t]? =
        some (.lockRelease c0 l0) → c0 = 0 ∧ l0 = 0 := by
    intro t ht c0 l0 ht'
    have htlt : i + 1 + t < j := by
      simp only [List.length_take, List.length_drop] at ht
      omega
    have htfull : (emitted CEv.emit es)[i + 1 + t]? = some (.lockRelease c0 l0) := by
      have h1 : (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1)))[t]? =
          ((emitted CEv.emit es).drop (i + 1))[t]? :=
        getElem?_take_of_ltR (by simp only [List.length_take, List.length_drop] at ht ⊢; omega)
      rw [h1] at ht'
      have h2 : ((emitted CEv.emit es).drop (i + 1))[t]? =
          (emitted CEv.emit es)[i + 1 + t]? := by
        rw [List.getElem?_drop]
      rwa [h2] at ht'
    have hfXt := pBig_run_stepR (pBigStepClassR_of_extra hM hc hf hpw) hu0 hr htfull
    rcases hfXt with ⟨d, rd, h1⟩ | ⟨cell, w, h1⟩ | hfXt
    · cases h1
    · cases h1
    · exact pBigForm_lockRel00 hfXt.1
  obtain ⟨t, htlen, htstep⟩ := locks_history
    (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1)))
    (u0.ref.after ((emitted CEv.emit es).take (i + 1))) hacqSeg hrelSeg
    (by rw [hlocks1]; intro hcontra; cases hcontra) (by rw [hseg, hlocks2])
  have htlt : i + 1 + t < j := by
    simp only [List.length_take, List.length_drop] at htlen
    omega
  have htfull : (emitted CEv.emit es)[i + 1 + t]? =
      (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1)))[t]? := by
    have h1 : (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1)))[t]? =
        ((emitted CEv.emit es).drop (i + 1))[t]? :=
      getElem?_take_of_ltR (by simp only [List.length_take, List.length_drop] at htlen ⊢; omega)
    rw [h1, List.getElem?_drop]
  rcases htstep with htstep | htstep
  · exact Or.inl ⟨i + 1 + t, by omega, htlt, by rw [htfull]; exact htstep⟩
  · exact Or.inr ⟨i + 1 + t, by omega, htlt, by rw [htfull]; exact htstep⟩

/-- The lock release-or-crash clause of `PBigRunOkResid` over a reachable
    run. -/
theorem pBig_lock_release_or_crash {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    {u0 : CSys} (hu0 : PBigInvR u0)
    {es : List (Option CEv)} {u : CSys} (hr : ReachesBy (M.step p_big h) u0 es u) :
    ∀ (i j : Nat) (c c' : Ctx) (l r r' : Nat), i < j →
      (emitted CEv.emit es)[i]? = some (.lockAcquire c l r) →
      (emitted CEv.emit es)[j]? = some (.lockAcquire c' l r') →
      (∃ t, i < t ∧ t < j ∧ (emitted CEv.emit es)[t]? = some (.lockRelease c l)) ∨
      (∃ k, i < k ∧ k < j ∧ (emitted CEv.emit es)[k]? = some .crash) := by
  intro i j c c' l r r' hij hi hj
  have hilen : i < (emitted CEv.emit es).length :=
    (List.getElem?_eq_some_iff.mp hi).1
  have hjlen : j < (emitted CEv.emit es).length :=
    (List.getElem?_eq_some_iff.mp hj).1
  have hfxi := pBig_run_stepR (pBigStepClassR_of_extra hM hc hf hpw) hu0 hr hi
  have hcj : c = 0 ∧ l = 0 ∧ r = 0 := by
    rcases hfxi with ⟨d, rd, h1⟩ | ⟨cell, w, h1⟩ | hfX
    · cases h1
    · cases h1
    · exact pBigForm_lockAcq00 hfX.1
  obtain ⟨rfl, rfl, rfl⟩ := hcj
  have hfxj := pBig_run_stepR (pBigStepClassR_of_extra hM hc hf hpw) hu0 hr hj
  have hcj' : c' = 0 ∧ r' = 0 := by
    rcases hfxj with ⟨d, rd, h1⟩ | ⟨cell, w, h1⟩ | hfX
    · cases h1
    · cases h1
    · obtain ⟨h1, -, h2⟩ := pBigForm_lockAcq00 hfX.1
      exact ⟨h1, h2⟩
  obtain ⟨rfl, rfl⟩ := hcj'
  obtain ⟨t1, u1, u1m, e1, off1, he1, hr1, hu1, hstep1, hoff1, hlen1, hlen2, hkoff1⟩ :=
    pBig_step_eventR hM hc hf hpw hu0 hr hi
  obtain ⟨t2, u2, u2m, e2, off2, he2, hr2, hu2, hstep2, hoff2, hlen3, hlen4, hkoff2⟩ :=
    pBig_step_eventR hM hc hf hpw hu0 hr hj
  have hoff01 : off1 = 0 := by
    have hoff3 : off1 < 3 := by
      have h2 := List.getElem?_eq_some_iff.mp hoff1
      obtain ⟨hlt, -⟩ := h2
      simp only [CEv.emit, Option.toList_some, List.length_append, List.length_cons,
        List.length_nil] at hlt
      omega
    interval_cases off1
    · rfl
    · simp only [CEv.emit, Option.toList_some, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq] at hoff1
      cases hoff1
    · simp only [CEv.emit, Option.toList_some, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq] at hoff1
      cases hoff1
  have hoff02 : off2 = 0 := by
    have hoff3 : off2 < 3 := by
      have h2 := List.getElem?_eq_some_iff.mp hoff2
      obtain ⟨hlt, -⟩ := h2
      simp only [CEv.emit, Option.toList_some, List.length_append, List.length_cons,
        List.length_nil] at hlt
      omega
    interval_cases off2
    · rfl
    · simp only [CEv.emit, Option.toList_some, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq] at hoff2
      cases hoff2
    · simp only [CEv.emit, Option.toList_some, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq] at hoff2
      cases hoff2
  have hstate1 : u0.ref.after ((emitted CEv.emit es).take i) = u1.ref := by
    have hsplit : emitted CEv.emit es =
        emitted CEv.emit (es.take t1) ++ emitted CEv.emit (es.drop t1) := by
      nth_rewrite 1 [← List.take_append_drop t1 es]
      simp only [emitted, List.flatMap_append]
    have hi_eq : i = (emitted CEv.emit (es.take t1)).length := by omega
    rw [hsplit, hi_eq, List.take_left]
    exact (pBig_ref_after_emitted hr1).symm
  have hstate2 : u0.ref.after ((emitted CEv.emit es).take j) = u2.ref := by
    have hsplit : emitted CEv.emit es =
        emitted CEv.emit (es.take t2) ++ emitted CEv.emit (es.drop t2) := by
      nth_rewrite 1 [← List.take_append_drop t2 es]
      simp only [emitted, List.flatMap_append]
    have hj_eq : j = (emitted CEv.emit (es.take t2)).length := by omega
    rw [hsplit, hj_eq, List.take_left]
    exact (pBig_ref_after_emitted hr2).symm
  have hlocks1 : (u0.ref.after ((emitted CEv.emit es).take (i + 1))).locks 0 =
      some (0, 0) := by
    have htake : (emitted CEv.emit es).take (i + 1) =
        (emitted CEv.emit es).take i ++ [.lockAcquire 0 0 0] := by
      rw [List.take_succ, hi]
      simp only [Option.toList_some]
    rw [htake, pBig_after_append, hstate1]
    show (Step.apply u1.ref (.lockAcquire 0 0 0)).locks 0 = some (0, 0)
    simp only [Step.apply, updAtSelf]
  have hlocks2 : (u0.ref.after ((emitted CEv.emit es).take j)).locks 0 = none := by
    rw [hstate2]
    cases hstep2 with
    | act hfin hout hstarted hended hinstr hexec =>
      have hc0 := pBig_ctx_eq_zero hu2.inv hstarted
      subst hc0
      cases hexec with
      | lock _ _ hpn1 _ => exact hpn1
      | _ =>
        subst hoff02
        simp only [CEv.emit, Option.toList_some, List.getElem?_cons_zero,
          Option.some.injEq] at hoff2
        cases hoff2
    | env houtStep =>
      subst hoff02
      simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq] at hoff2
      subst hoff2
      simp only [OutsideStep] at houtStep
    | spec hfin hout hstarted hended hpcEq hwin htrans =>
      subst hoff02
      simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq] at hoff2
      cases hoff2
    | noise htouches =>
      subst hoff02
      simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq] at hoff2
      cases hoff2
    | glitch hfin hcpu hout hstarted hended =>
      rw [hc] at hcpu
      cases hcpu
  have hseg : (u0.ref.after ((emitted CEv.emit es).take (i + 1))).after
        (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1))) =
      u0.ref.after ((emitted CEv.emit es).take j) := by
    have htake : (emitted CEv.emit es).take (i + 1) ++
        (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1))) =
        (emitted CEv.emit es).take j := by
      have h1 : (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1))) =
          ((emitted CEv.emit es).take j).drop (i + 1) := by
        rw [List.drop_take]
        congr 1
        omega
      rw [h1]
      have h2 : (emitted CEv.emit es).take (i + 1) =
          ((emitted CEv.emit es).take j).take (i + 1) := by
        rw [List.take_take]
        simp only [show min (i + 1) j = i + 1 by omega]
      rw [h2]
      exact (List.take_append_drop (i + 1) ((emitted CEv.emit es).take j)).symm
    rw [← htake, pBig_after_append]
  have hacqSeg : ∀ t, t < (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1))).length →
      ∀ c0 l0 rk, (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1)))[t]? =
        some (.lockAcquire c0 l0 rk) → c0 = 0 ∧ l0 = 0 ∧ rk = 0 := by
    intro t ht c0 l0 rk ht'
    have htlt : i + 1 + t < j := by
      simp only [List.length_take, List.length_drop] at ht
      omega
    have htfull : (emitted CEv.emit es)[i + 1 + t]? = some (.lockAcquire c0 l0 rk) := by
      have h1 : (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1)))[t]? =
          ((emitted CEv.emit es).drop (i + 1))[t]? :=
        getElem?_take_of_ltR (by
          simp only [List.length_take, List.length_drop] at ht ⊢
          omega)
      rw [h1] at ht'
      have h2 : ((emitted CEv.emit es).drop (i + 1))[t]? =
          (emitted CEv.emit es)[i + 1 + t]? := by
        rw [List.getElem?_drop]
      rwa [h2] at ht'
    have hfXt := pBig_run_stepR (pBigStepClassR_of_extra hM hc hf hpw) hu0 hr htfull
    rcases hfXt with ⟨d, rd, h1⟩ | ⟨cell, w, h1⟩ | hfXt
    · cases h1
    · cases h1
    · exact pBigForm_lockAcq00 hfXt.1
  have hrelSeg : ∀ t, t < (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1))).length →
      ∀ c0 l0, (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1)))[t]? =
        some (.lockRelease c0 l0) → c0 = 0 ∧ l0 = 0 := by
    intro t ht c0 l0 ht'
    have htlt : i + 1 + t < j := by
      simp only [List.length_take, List.length_drop] at ht
      omega
    have htfull : (emitted CEv.emit es)[i + 1 + t]? = some (.lockRelease c0 l0) := by
      have h1 : (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1)))[t]? =
          ((emitted CEv.emit es).drop (i + 1))[t]? :=
        getElem?_take_of_ltR (by
          simp only [List.length_take, List.length_drop] at ht ⊢
          omega)
      rw [h1] at ht'
      have h2 : ((emitted CEv.emit es).drop (i + 1))[t]? =
          (emitted CEv.emit es)[i + 1 + t]? := by
        rw [List.getElem?_drop]
      rwa [h2] at ht'
    have hfXt := pBig_run_stepR (pBigStepClassR_of_extra hM hc hf hpw) hu0 hr htfull
    rcases hfXt with ⟨d, rd, h1⟩ | ⟨cell, w, h1⟩ | hfXt
    · cases h1
    · cases h1
    · exact pBigForm_lockRel00 hfXt.1
  obtain ⟨t, htlen, htstep⟩ := locks_history
    (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1)))
    (u0.ref.after ((emitted CEv.emit es).take (i + 1))) hacqSeg hrelSeg
    (by rw [hlocks1]; intro hcontra; cases hcontra) (by rw [hseg, hlocks2])
  have htlt : i + 1 + t < j := by
    simp only [List.length_take, List.length_drop] at htlen
    omega
  have htfull : (emitted CEv.emit es)[i + 1 + t]? =
      (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1)))[t]? := by
    have h1 : (((emitted CEv.emit es).drop (i + 1)).take (j - (i + 1)))[t]? =
        ((emitted CEv.emit es).drop (i + 1))[t]? :=
      getElem?_take_of_ltR (by
        simp only [List.length_take, List.length_drop] at htlen ⊢
        omega)
    rw [h1, List.getElem?_drop]
  rcases htstep with htstep | htstep
  · exact Or.inl ⟨i + 1 + t, by omega, htlt, by rw [htfull]; exact htstep⟩
  · exact Or.inr ⟨i + 1 + t, by omega, htlt, by rw [htfull]; exact htstep⟩

end Gabbro.Core.Goal.M1
