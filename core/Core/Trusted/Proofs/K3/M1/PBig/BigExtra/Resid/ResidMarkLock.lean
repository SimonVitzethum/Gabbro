module

public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.Resid.ResidStep
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  The mark-before-requirement and lock release-or-crash clauses of
  `PBigRunOkResid` over reachable runs: a requirement stands at its
  classified program counter with the mark already in the marked list and
  no crash since the mark that put it there; a second acquisition of lock
  `0` stands with the lock free, and the lock was held since the first
  acquisition, so a release or a crash freed it in between.
-/

/-- A classified mark step is the mark of requirement `0` by context `0`. -/
theorem pBigForm_mark00 {s : State} {c : Ctx} {p : Nat}
    (hf : PBigForm s (.mark c p)) : c = 0 ∧ p = 0 := by
  rcases hf with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc', n', cell', w', sc', ds', heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq |
    ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
    ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
    ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
    ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
    ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest', dcell', dcap', heq, -⟩ |
    ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq |
    ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m'', ch', heq, -⟩ | ⟨m''', heq, -⟩ | ⟨mS3, heq, -⟩ |
    heq <;>
    cases heq
  exact ⟨rfl, rfl⟩

/-- A classified require step is the requirement `0` by context `0`. -/
theorem pBigForm_require00 {s : State} {c : Ctx} {p : Nat}
    (hf : PBigForm s (.require c p)) : c = 0 ∧ p = 0 := by
  rcases hf with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc', n', cell', w', sc', ds', heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq |
    ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
    ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
    ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
    ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
    ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest', dcell', dcap', heq, -⟩ |
    ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq |
    ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m'', ch', heq, -⟩ | ⟨m''', heq, -⟩ | ⟨mS3, heq, -⟩ |
    heq <;>
    cases heq
  exact ⟨rfl, rfl⟩

/-- A classified lock acquisition is lock `0` at rank `0` by context `0`. -/
theorem pBigForm_lockAcq00 {s : State} {c : Ctx} {l rk : Nat}
    (hf : PBigForm s (.lockAcquire c l rk)) : c = 0 ∧ l = 0 ∧ rk = 0 := by
  rcases hf with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc', n', cell', w', sc', ds', heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq |
    ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
    ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
    ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
    ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
    ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest', dcell', dcap', heq, -⟩ |
    ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq |
    ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m'', ch', heq, -⟩ | ⟨m''', heq, -⟩ | ⟨mS3, heq, -⟩ |
    heq <;>
    cases heq
  exact ⟨rfl, rfl, rfl⟩

/-- A classified lock release is lock `0` by context `0`. -/
theorem pBigForm_lockRel00 {s : State} {c : Ctx} {l : Nat}
    (hf : PBigForm s (.lockRelease c l)) : c = 0 ∧ l = 0 := by
  rcases hf with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc', n', cell', w', sc', ds', heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq |
    ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
    ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
    ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
    ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
    ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest', dcell', dcap', heq, -⟩ |
    ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq |
    ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m'', ch', heq, -⟩ | ⟨m''', heq, -⟩ | ⟨mS3, heq, -⟩ |
    heq <;>
    cases heq
  exact ⟨rfl, rfl⟩

/-- The mark-before-requirement clause of `PBigRunOkResid` over a reachable
    run. -/
theorem pBig_mark_before_require {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    {u0 : CSys} (hu0 : PBigInvR u0) (hmark0 : u0.ref.marked = [])
    {es : List (Option CEv)} {u : CSys} (hr : ReachesBy (M.step p_big h) u0 es u) :
    ∀ (i : Nat) (c : Ctx) (p : Nat),
      (emitted CEv.emit es)[i]? = some (.require c p) →
      ∃ (j : Nat) (c' : Ctx), (emitted CEv.emit es)[j]? = some (.mark c' p) ∧ j < i ∧
        ∀ k, j < k → k < i → (emitted CEv.emit es)[k]? ≠ some .crash := by
  intro i c p hi
  have hilen : i < (emitted CEv.emit es).length :=
    (List.getElem?_eq_some_iff.mp hi).1
  have hfX := pBig_run_stepR (pBigStepClassR_of_extra hM hc hf hpw) hu0 hr hi
  have hcp : c = 0 ∧ p = 0 := by
    rcases hfX with ⟨d, rd, h1⟩ | ⟨cell, w, h1⟩ | hfX
    · cases h1
    · cases h1
    · exact pBigForm_require00 hfX.1
  obtain ⟨rfl, rfl⟩ := hcp
  obtain ⟨t1, u_b, u_m, e1, off, he1, hr1, hu_b, hstep1, hoff, hlen1, hlen2, hkoff⟩ :=
    pBig_step_eventR hM hc hf hpw hu0 hr hi
  have hpc138 : (u_b.ctl 0).pc = pBigBase + 138 := by
    cases hstep1 with
    | act hfin hout hstarted hended hinstr hexec =>
      have hc0 := pBig_ctx_eq_zero hu_b.inv hstarted
      subst hc0
      cases hexec with
      | require p0 =>
        have hcls : ∀ p1, Instr.require p0 = .require p1 → (u_b.ctl 0).pc = pBigBase + 138 ∧ p1 = 0 := by
          by_cases hpc93 : (u_b.ctl 0).pc ≤ pBigBase + 93
          · intro p1 hp1
            obtain ⟨_, _, _, _, _, _, _, _, hp1eq, _, _⟩ :=
              pBig_class_extra_low hM hinstr ⟨hu_b.inv.pcRange.1, hu_b.inv.pcRange.2.1⟩ hpc93
            exact absurd (hp1eq p1 hp1) (by omega)
          · intro p1 hp1
            obtain ⟨_, _, _, _, _, _, _, _, hp1eq, _, _⟩ :=
              pBig_class_extra_high hM hinstr ⟨hu_b.inv.pcRange.1, hu_b.inv.pcRange.2.1⟩ (by omega)
            exact hp1eq p1 hp1
        have hoff3 : off < 3 := by
          have h2 := List.getElem?_eq_some_iff.mp hoff
          obtain ⟨hlt, -⟩ := h2
          simp only [CEv.emit, Option.toList_some, Option.toList_none, List.length_append,
            List.length_cons, List.length_nil] at hlt
          omega
        interval_cases off
        · simp only [CEv.emit, Option.toList_some, List.getElem?_cons_zero,
            Option.some.injEq] at hoff
          cases hoff
          exact (hcls _ rfl).1
        · simp only [CEv.emit, Option.toList_some, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.some.injEq] at hoff
          cases hoff
        · simp only [CEv.emit, Option.toList_some, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.some.injEq] at hoff
          cases hoff
      | _ =>
        have hoff3 : off < 3 := by
          have h2 := List.getElem?_eq_some_iff.mp hoff
          obtain ⟨hlt, -⟩ := h2
          simp only [CEv.emit, Option.toList_some, Option.toList_none, List.length_append,
            List.length_cons, List.length_nil] at hlt
          omega
        interval_cases off <;>
          simp only [CEv.emit, Option.toList_some, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.some.injEq] at hoff <;>
          cases hoff
    | env houtStep =>
      have hoff0 : off = 0 := by
        have h2 := List.getElem?_eq_some_iff.mp hoff
        obtain ⟨hlt, -⟩ := h2
        simp only [CEv.emit, List.length_singleton] at hlt
        omega
      subst hoff0
      simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq] at hoff
      subst hoff
      simp only [OutsideStep] at houtStep
    | spec hfin hout hstarted hended hpcEq hwin htrans =>
      have hoff0 : off = 0 := by
        have h2 := List.getElem?_eq_some_iff.mp hoff
        obtain ⟨hlt, -⟩ := h2
        simp only [CEv.emit, List.length_singleton] at hlt
        omega
      subst hoff0
      simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq] at hoff
      cases hoff
    | noise htouches =>
      have hoff0 : off = 0 := by
        have h2 := List.getElem?_eq_some_iff.mp hoff
        obtain ⟨hlt, -⟩ := h2
        simp only [CEv.emit, List.length_singleton] at hlt
        omega
      subst hoff0
      simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq] at hoff
      cases hoff
    | glitch hfin hcpu hout hstarted hended =>
      rw [hc] at hcpu
      cases hcpu
  have hmem0 : (0 : Nat) ∈ u_b.ref.marked := hu_b.inv.marked (by omega)
  have hstate : u0.ref.after ((emitted CEv.emit es).take i) = u_b.ref := by
    have hsplit : emitted CEv.emit es =
        emitted CEv.emit (es.take t1) ++ emitted CEv.emit (es.drop t1) := by
      nth_rewrite 1 [← List.take_append_drop t1 es]
      simp only [emitted, List.flatMap_append]
    have hi_eq : i = (emitted CEv.emit (es.take t1)).length := by
      have hoff0 : off = 0 := by
        by_contra hne
        have hle : ∀ o : Option Step, o.toList.length ≤ 1 := fun o => by
          cases o <;> simp only [Option.toList_none, Option.toList_some, List.length_cons, List.length_nil] <;> omega
        have hoff3 : off < 3 := by
          have h2 := List.getElem?_eq_some_iff.mp hoff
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
        interval_cases off
        · exact absurd rfl hne
        · cases e1 with
          | none => simp only [CEv.emit, Option.toList_none, List.getElem?_nil, reduceCtorEq] at hoff
          | some ev =>
            cases ev with
            | act c r _ d cell w rd =>
              cases r <;> simp only [CEv.emit, Option.toList_some, Option.toList_none,
                List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
                List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hoff
            | env r0 => simp only [CEv.emit, List.getElem?_cons_succ, List.getElem?_nil,
                reduceCtorEq] at hoff
            | spec c2 pc n cell w sc ds => simp only [CEv.emit, List.getElem?_cons_succ,
                List.getElem?_nil, reduceCtorEq] at hoff
            | noise cell w => simp only [CEv.emit, List.getElem?_cons_succ,
                List.getElem?_nil, reduceCtorEq] at hoff
            | glitch c2 pc r0 v cap => simp only [CEv.emit, List.getElem?_cons_succ,
                List.getElem?_nil, reduceCtorEq] at hoff
        · cases e1 with
          | none => simp only [CEv.emit, Option.toList_none, List.getElem?_nil, reduceCtorEq] at hoff
          | some ev =>
            cases ev with
            | act c r _ d cell w rd =>
              cases r <;> simp only [CEv.emit, Option.toList_some, Option.toList_none,
                List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
                List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hoff
            | env r0 => simp only [CEv.emit, List.getElem?_cons_succ, List.getElem?_nil,
                reduceCtorEq] at hoff
            | spec c2 pc n cell w sc ds => simp only [CEv.emit, List.getElem?_cons_succ,
                List.getElem?_nil, reduceCtorEq] at hoff
            | noise cell w => simp only [CEv.emit, List.getElem?_cons_succ,
                List.getElem?_nil, reduceCtorEq] at hoff
            | glitch c2 pc r0 v cap => simp only [CEv.emit, List.getElem?_cons_succ,
                List.getElem?_nil, reduceCtorEq] at hoff
      omega
    rw [hsplit, hi_eq, List.take_left]
    exact (pBig_ref_after_emitted hr1).symm
  have hclass' : ∀ t, t < ((emitted CEv.emit es).take i).length → ∀ c' p',
      ((emitted CEv.emit es).take i)[t]? = some (.mark c' p') → c' = 0 ∧ p' = 0 := by
    intro t ht c' p' ht'
    have htlt : t < i := by
      simp only [List.length_take] at ht
      omega
    have htfull : (emitted CEv.emit es)[t]? = some (.mark c' p') := by
      rwa [getElem?_take_of_ltR htlt] at ht'
    have hfXt := pBig_run_stepR (pBigStepClassR_of_extra hM hc hf hpw) hu0 hr htfull
    rcases hfXt with ⟨d, rd, h1⟩ | ⟨cell, w, h1⟩ | hfXt
    · cases h1
    · cases h1
    · exact pBigForm_mark00 hfXt.1
  rcases marked_history ((emitted CEv.emit es).take i) u0.ref hclass' (by
    rw [hstate]
    exact hmem0) with ⟨hm0, -⟩ | ⟨t, htlen, htmark, htcrash⟩
  · rw [hmark0] at hm0
    cases hm0
  · have htlt : t < i := by
      simp only [List.length_take] at htlen
      omega
    refine ⟨t, 0, ?_, htlt, ?_⟩
    · rwa [getElem?_take_of_ltR htlt] at htmark
    · intro k hk1 hk2
      have hklt : k < i := hk2
      have hkt : ((emitted CEv.emit es).take i)[k]? ≠ some .crash :=
        htcrash k hk1 (by simp only [List.length_take]; omega)
      rwa [getElem?_take_of_ltR hklt] at hkt

end Gabbro.Core.Goal.M1
