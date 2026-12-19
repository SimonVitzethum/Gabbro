module

public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.ResidStep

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
        have hcls : ∀ p1, i = .require p1 → (u_b.ctl 0).pc = pBigBase + 138 ∧ p1 = 0 := by
          by_cases hpc93 : (u_b.ctl 0).pc ≤ pBigBase + 93
          · intro p1 hp1
            obtain ⟨_, _, _, _, _, _, _, _, hp1eq, _, _⟩ :=
              pBig_class_extra_low hM hinstr hu_b.inv.pcRange hpc93
            exact absurd (hp1eq p1 hp1) (by omega)
          · intro p1 hp1
            obtain ⟨_, _, _, _, _, _, _, _, hp1eq, _, _⟩ :=
              pBig_class_extra_high hM hinstr hu_b.inv.pcRange (by omega)
            exact hp1eq p1 hp1
        have hoff3 : off < 3 := by
          have h2 := List.getElem?_eq_some_iff.mp hoff
          obtain ⟨hlt, -⟩ := h2
          simp only [CEv.emit, Option.toList_some, List.length_append, List.length_cons,
            List.length_nil] at hlt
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
          simp only [CEv.emit, Option.toList_some, List.length_append, List.length_cons,
            List.length_nil] at hlt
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
      rw [← List.take_append_drop t1 es]
      simp only [emitted, List.flatMap_append]
    have hi_eq : i = (emitted CEv.emit (es.take t1)).length := by
      have hoff0 : off = 0 := by
        by_contra hne
        have hoff3 : off < 3 := by
          have h2 := List.getElem?_eq_some_iff.mp hoff
          obtain ⟨hlt, -⟩ := h2
          simp only [CEv.emit, Option.toList_some, List.length_append, List.length_cons,
            List.length_nil] at hlt
          omega
        interval_cases off
        · exact absurd rfl hne
        · simp only [CEv.emit, Option.toList_some, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.some.injEq] at hoff
          cases hoff
        · simp only [CEv.emit, Option.toList_some, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.some.injEq] at hoff
          cases hoff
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
  subst hoff02
  have hstate1 : u0.ref.after ((emitted CEv.emit es).take i) = u1.ref := by
    have hsplit : emitted CEv.emit es =
        emitted CEv.emit (es.take t1) ++ emitted CEv.emit (es.drop t1) := by
      rw [← List.take_append_drop t1 es]
      simp only [emitted, List.flatMap_append]
    have hi_eq : i = (emitted CEv.emit (es.take t1)).length := by omega
    rw [hsplit, hi_eq, List.take_left]
    exact (pBig_ref_after_emitted hr1).symm
  have hstate2 : u0.ref.after ((emitted CEv.emit es).take j) = u2.ref := by
    have hsplit : emitted CEv.emit es =
        emitted CEv.emit (es.take t2) ++ emitted CEv.emit (es.drop t2) := by
      rw [← List.take_append_drop t2 es]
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
      rw [← List.take_append_drop t1 es]
      simp only [emitted, List.flatMap_append]
    have hi_eq : i = (emitted CEv.emit (es.take t1)).length := by omega
    rw [hsplit, hi_eq, List.take_left]
    exact (pBig_ref_after_emitted hr1).symm
  have hstate2 : u0.ref.after ((emitted CEv.emit es).take j) = u2.ref := by
    have hsplit : emitted CEv.emit es =
        emitted CEv.emit (es.take t2) ++ emitted CEv.emit (es.drop t2) := by
      rw [← List.take_append_drop t2 es]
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
