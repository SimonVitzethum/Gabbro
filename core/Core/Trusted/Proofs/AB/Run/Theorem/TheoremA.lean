module

public import Core.Trusted.Proofs.AB.Runtime.Mca
public import Core.Trusted.Proofs.AB.Run.Between
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremCache
public import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremUnd

/- The reading facts of the remaining step kinds and forced exits (`reading_faults` on), split out of
   `AB.Run.TheoremUnd` so the three files stay below the size guard; `TheoremBounds` and `TheoremUnd`
   are imported here, so every name of the former `Theorem` stands behind this module. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- A fault in the reading comes from a fault of the memory, which only hardware with faults makes. -/
theorem reading_faults {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) :
    ∀ i l v, (readX dom dR ua run).event i = some (.fault l v) → hw.faults = true ∨ hw.stableHw = false := by
  intro i l v hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at horig hk
  cases hr : run[i] with
  | fault l' v' =>
    rw [hr] at ho
    rcases ho with ⟨_, _, _, _, _, _, hnf⟩ | ho | ⟨hTk, _⟩
    · exact absurd rfl (hnf l' v')
    · exact ho.1
    · cases hTk
  | _ => rw [hr] at he; cases he

/-- A crash in the reading comes from a crash of the machine, which only hardware or a host that may stop
    it makes. -/
theorem reading_crashes {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) :
    ∀ i, (readX dom dR ua run).event i = some .crash → hw.crashes = true ∨ hw.stableHw = false := by
  intro i hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at horig hk
  cases hr : run[i] with
  | crash =>
    rw [hr] at ho
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hTk, _⟩
    · exact hp.elim
    · exact ho
    · cases hTk
  | _ => rw [hr] at he; cases he

/-- A warm restart in the reading comes from hardware that may stop the machine, without row 30. -/
theorem reading_crashWarm {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) :
    ∀ i, (readX dom dR ua run).event i = some .crashWarm →
      (hw.crashes = true ∨ hw.stableHw = false) ∧ hw.noPartialReset = false := by
  intro i hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at horig hk
  cases hr : run[i] with
  | crashWarm =>
    rw [hr] at ho
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hTk, _⟩
    · exact hp.elim
    · exact ho
    · cases hTk
  | _ => rw [hr] at he; cases he

/-- A touch of the outside in the reading touches a timing cell the outside shares. -/
theorem reading_noise {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) :
    ∀ i cell w, (readX dom dR ua run).event i = some (.noise cell w) → hw.outsideTouches cell = true ∨
      (∃ d, hw.timingCell d = cell ∧ hw.memPartitioned d = false) ∨
      (∃ d, hw.timingCell d = cell ∧ hw.corePartitioned d = false) ∨ hw.stableHw = false := by
  intro i cell w hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at horig hk
  cases hr : run[i] with
  | noise cell' w' =>
    rw [hr] at ho he
    have hc : cell' = cell := by cases he; rfl
    subst hc
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨_, _, hn⟩
    · exact hp.elim
    · exact ho.elim
    · exact hn.2 cell' w' rfl
  | _ => rw [hr] at he; cases he

/-- A partial reset in the reading comes on hardware without row 30. -/
theorem reading_resetDev {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) :
    ∀ (u : CSys) (es : List (Option CEv)) (u2 : CSys), ReachesBy (CStep code decl hw) u es u2 →
    ∀ τ, τ ≤ run.length → run.drop τ = emitted CEv.emit es →
      ∀ i ≥ τ, ∀ d, (readX dom dR ua run).event i = some (.resetDev d) →
        hw.noPartialReset = false := by
  intro u es u2 hreach
  induction hreach with
  | refl =>
    intro τ hτ hdrop i hiτ d hi
    have hlen2 : run.length ≤ τ := by
      have h2 := congrArg List.length hdrop
      simp only [List.length_drop, emitted, List.flatMap_nil, List.length_nil] at h2
      omega
    have hnone : (readX dom dR ua run).event i = none :=
      List.getElem?_eq_none_iff.mpr (by rw [readRun_length]; simp only [List.length_nil, Nat.zero_add]; omega)
    rw [hnone] at hi
    cases hi
  | @cons u u1 u2 e es hst _ ih =>
    intro τ hτ hdrop i hiτ d hi
    cases hst with
    | @act c' ins ro l _ _ hst' hend hins hx =>
      cases ro with
      | none =>
        obtain ⟨hτl0, hrun, hdrop1⟩ := drop_cons (hdrop : run.drop τ = .tick c' _ _ :: .touch c' _ _ :: emitted CEv.emit es)
        obtain ⟨hτl, hrun1, hdrop'⟩ := drop_cons hdrop1
        by_cases hi2 : i < τ + 1 + 1
        · have hi01 : i = τ ∨ i = τ + 1 := by omega
          rcases hi01 with rfl | rfl
          · rw [tick_at hτl0 hrun] at hi; cases hi
          · rw [touch_at hτl hrun1] at hi; cases hi
        · exact ih (τ + 1 + 1) hτl hdrop' i (by omega) d hi
      | some r =>
        obtain ⟨hτl0, hrun, hdrop1⟩ :=
          drop_cons (hdrop : run.drop τ = r :: .tick c' _ _ :: .touch c' _ _ :: emitted CEv.emit es)
        obtain ⟨hτl1, hrun1, hdrop2⟩ := drop_cons hdrop1
        obtain ⟨hτl, hrun2, hdrop'⟩ := drop_cons hdrop2
        by_cases hi2 : i < τ + 1 + 1 + 1
        · have hi012 : i = τ ∨ i = τ + 1 ∨ i = τ + 1 + 1 := by omega
          rcases hi012 with rfl | rfl | rfl
          · rw [readX_at hτl0 hrun] at hi
            cases r with
            | resetDev d0 => cases hx
            | _ => simp only [readStep] at hi; cases hi
          · rw [tick_at hτl1 hrun1] at hi; cases hi
          · rw [touch_at hτl hrun2] at hi; cases hi
        · exact ih (τ + 1 + 1 + 1) hτl hdrop' i (by omega) d hi
    | @env r ctl' ho hnd =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = r :: emitted CEv.emit es)
      by_cases hi0 : i < τ + 1
      · have hiτ' : i = τ := by omega
        subst hiτ'
        rw [readX_at hτl hrun] at hi
        cases r with
        | resetDev d0 =>
          simp only [readStep, Ev.resetDev.injEq, Option.some.injEq] at hi
          obtain ⟨rfl⟩ := hi
          exact ho.1
        | _ => simp only [readStep] at hi; cases hi
      · exact ih (τ + 1) hτl hdrop' i (by omega) d hi
    | @spec c' pc n w ds sc _ hout hst' hend' hfc hbound htr =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .spec c' pc n _ w sc ds :: emitted CEv.emit es)
      by_cases hi0 : i < τ + 1
      · have hiτ' : i = τ := by omega
        subst hiτ'
        rw [readX_at hτl hrun] at hi
        simp only [readStep] at hi
        cases hi
      · exact ih (τ + 1) hτl hdrop' i (by omega) d hi
    | @noise cell w hn =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .noise cell w :: emitted CEv.emit es)
      by_cases hi0 : i < τ + 1
      · have hiτ' : i = τ := by omega
        subst hiτ'
        rw [readX_at hτl hrun] at hi
        simp only [readStep] at hi
        cases hi
      · exact ih (τ + 1) hτl hdrop' i (by omega) d hi
    | @clockJump c0 d0 hwlt =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .clockJump c0 d0 :: emitted CEv.emit es)
      by_cases hi0 : i < τ + 1
      · have hiτ' : i = τ := by omega
        subst hiτ'
        rw [readX_at hτl hrun] at hi
        simp only [readStep] at hi
        cases hi
      · exact ih (τ + 1) hτl hdrop' i (by omega) d hi
    | @glitch c' r v cap _ hcf _ _ hend' =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .glitch c' (u.ctl c').pc r v cap :: emitted CEv.emit es)
      by_cases hi0 : i < τ + 1
      · have hiτ' : i = τ := by omega
        subst hiτ'
        rw [readX_at hτl hrun] at hi
        simp only [readStep] at hi
        cases hi
      · exact ih (τ + 1) hτl hdrop' i (by omega) d hi
    | @glitchPc c' r v cap npc _ hcf _ _ hend' _ =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .glitchPc c' (u.ctl c').pc r v cap npc :: emitted CEv.emit es)
      by_cases hi0 : i < τ + 1
      · have hiτ' : i = τ := by omega
        subst hiτ'
        rw [readX_at hτl hrun] at hi
        simp only [readStep] at hi
        cases hi
      · exact ih (τ + 1) hτl hdrop' i (by omega) d hi
    | @undSet c0 r0 v0 cap0 npc0 _ _ _ _ _ _ _ =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .undReg c0 (u.ctl c0).pc r0 v0 cap0 npc0 :: emitted CEv.emit es)
      by_cases hi0 : i < τ + 1
      · have hiτ' : i = τ := by omega
        subst hiτ'
        rw [readX_at hτl hrun] at hi
        simp only [readStep] at hi
        cases hi
      · exact ih (τ + 1) hτl hdrop' i (by omega) d hi
    | @undRegRead c0 r0 v0 _ _ _ =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .undRegRead c0 r0 v0 :: emitted CEv.emit es)
      by_cases hi0 : i < τ + 1
      · have hiτ' : i = τ := by omega
        subst hiτ'
        rw [readX_at hτl hrun] at hi
        simp only [readStep] at hi
        cases hi
      · exact ih (τ + 1) hτl hdrop' i (by omega) d hi
    | @physObsCF c0 pc0 nxt0 _ _ _ =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .physObsCF c0 pc0 nxt0 :: emitted CEv.emit es)
      by_cases hi0 : i < τ + 1
      · have hiτ' : i = τ := by omega
        subst hiτ'
        rw [readX_at hτl hrun] at hi
        simp only [readStep] at hi
        cases hi
      · exact ih (τ + 1) hτl hdrop' i (by omega) d hi
    | @restore snap0 _ =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .restore snap0 :: emitted CEv.emit es)
      by_cases hi0 : i < τ + 1
      · have hiτ' : i = τ := by omega
        subst hiτ'
        rw [readX_at hτl hrun] at hi
        simp only [readStep] at hi
        cases hi
      · exact ih (τ + 1) hτl hdrop' i (by omega) d hi

/-- A clock jump in the reading deviates from the wall timeline before it, as the step that made it does. -/
theorem reading_clockJump {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) :
    ∀ (u : CSys) (es : List (Option CEv)) (u2 : CSys), ReachesBy (CStep code decl hw) u es u2 →
    ∀ τ, τ ≤ run.length → run.drop τ = emitted CEv.emit es → u.ref = (State.empty dom dR).after (run.take τ) →
      TimeInv dom dR ua run τ u → ∀ i ≥ τ, ∀ c d, (readX dom dR ua run).event i = some (.clockJump c d) →
        hw.wall (((readX dom dR ua run).timelineBefore i) ++ [(c, d)]) <
          hw.wall ((readX dom dR ua run).timelineBefore i) + d := by
  intro u es u2 hreach
  induction hreach with
  | refl =>
    intro τ hτ hdrop hu htime i _ c d hi
    have hlen2 : run.length ≤ τ := by
      have h2 := congrArg List.length hdrop
      simp only [List.length_drop, emitted, List.flatMap_nil, List.length_nil] at h2
      omega
    have hnone : (readX dom dR ua run).event i = none :=
      List.getElem?_eq_none_iff.mpr (by rw [readRun_length]; simp only [List.length_nil, Nat.zero_add]; omega)
    rw [hnone] at hi
    cases hi
  | @cons u u1 u2 e es hst _ ih =>
    intro τ hτ hdrop hu htime i hiτ c d hi
    cases hst with
    | @act c' ins ro l _ _ hst' hend hins hx =>
      cases ro with
      | none =>
        obtain ⟨hτl0, hrun, hdrop1⟩ := drop_cons (hdrop : run.drop τ = .tick c' _ _ :: .touch c' _ _ :: emitted CEv.emit es)
        obtain ⟨hτl, hrun1, hdrop'⟩ := drop_cons hdrop1
        by_cases hi2 : i < τ + 1 + 1
        · have hi01 : i = τ ∨ i = τ + 1 := by omega
          rcases hi01 with rfl | rfl
          · rw [tick_at hτl0 hrun] at hi; cases hi
          · rw [touch_at hτl hrun1] at hi; cases hi
        · refine ih (τ + 1 + 1) hτl hdrop' ?_ ?_ i (by omega) c d hi
          · show Step.apply u.ref (.tick c' (hw.dur ins (u.uarch (hw.timingCell (u.ref.dom c'))) (ctlView u.ref (u.ctl c') ins)) ins.readsArrival) = _
            rw [after_succ _ run hτl, hrun1, after_succ _ run hτl0, hrun, hu]
            rfl
          · exact timeInv_set (u := ⟨u.ref, u.ctl, u.uarch, u.timeline ++ [(c', _, _)]⟩) hτl hrun1 rfl rfl rfl rfl
              (timeInv_tick (u := u) hτl0 hrun rfl rfl htime)
      | some r =>
        obtain ⟨hτl0, hrun, hdrop1⟩ :=
          drop_cons (hdrop : run.drop τ = r :: .tick c' _ _ :: .touch c' _ _ :: emitted CEv.emit es)
        obtain ⟨hτl1, hrun1, hdrop2⟩ := drop_cons hdrop1
        obtain ⟨hτl, hrun2, hdrop'⟩ := drop_cons hdrop2
        have hnt : r.isTime = false := by cases hx <;> rfl
        by_cases hi2 : i < τ + 1 + 1 + 1
        · have hi012 : i = τ ∨ i = τ + 1 ∨ i = τ + 1 + 1 := by omega
          rcases hi012 with rfl | rfl | rfl
          · rw [readX_at hτl0 hrun] at hi
            cases r with
            | clockJump c0 d0 => cases hx
            | _ => simp only [readStep] at hi; cases hi
          · rw [tick_at hτl1 hrun1] at hi; cases hi
          · rw [touch_at hτl hrun2] at hi; cases hi
        · refine ih (τ + 1 + 1 + 1) hτl hdrop' ?_ ?_ i (by omega) c d hi
          · show Step.apply (Step.apply u.ref r) (.tick c' (hw.dur ins (u.uarch (hw.timingCell (u.ref.dom c'))) (ctlView u.ref (u.ctl c') ins)) ins.readsArrival) = _
            rw [after_succ _ run hτl, hrun2, after_succ _ run hτl1, hrun1, after_succ _ run hτl0, hrun, hu]
            rfl
          · exact timeInv_set (u := ⟨u.ref, u.ctl, u.uarch, u.timeline ++ [(c', _, _)]⟩) hτl hrun2 rfl rfl rfl rfl
              (timeInv_tick (u := u) hτl1 hrun1 rfl rfl (timeInv_untimed (u' := u) hτl0 hrun hnt rfl rfl htime))
    | @env r ctl' ho hnd =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = r :: emitted CEv.emit es)
      have hnt : r.isTime = false := by cases r <;> first | rfl | exact (ho : False).elim
      by_cases hi0 : i < τ + 1
      · have hiτ' : i = τ := by omega
        subst hiτ'
        rw [readX_at hτl hrun] at hi
        cases r with
        | clockJump c0 d0 => exact (ho : False).elim
        | _ => simp only [readStep] at hi; cases hi
      · refine ih (τ + 1) hτl hdrop' ?_ ?_ i (by omega) c d hi
        · show Step.apply u.ref r = _
          rw [after_succ _ run hτl, hrun, hu]
        · exact timeInv_untimed hτl hrun hnt rfl rfl htime
    | @spec c' pc n w ds sc _ hout hst' hend' hfc hbound htr =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .spec c' pc n _ w sc ds :: emitted CEv.emit es)
      by_cases hi0 : i < τ + 1
      · have hiτ' : i = τ := by omega
        subst hiτ'
        rw [readX_at hτl hrun] at hi
        simp only [readStep] at hi
        cases hi
      · refine ih (τ + 1) hτl hdrop' ?_ ?_ i (by omega) c d hi
        · show (Step.spec c' pc n (hw.timingCell (u.ref.dom c')) w sc ds).apply u.ref = _
          rw [after_succ _ run hτl, hrun, hu]
        · exact timeInv_spec hτl hrun rfl rfl htime
    | @noise cell w hn =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .noise cell w :: emitted CEv.emit es)
      by_cases hi0 : i < τ + 1
      · have hiτ' : i = τ := by omega
        subst hiτ'
        rw [readX_at hτl hrun] at hi
        simp only [readStep] at hi
        cases hi
      · refine ih (τ + 1) hτl hdrop' ?_ ?_ i (by omega) c d hi
        · show u.ref = _
          rw [after_succ _ run hτl, hrun, hu]
          rfl
        · exact timeInv_set hτl hrun rfl rfl rfl rfl htime
    | @clockJump c0 d0 hwlt =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .clockJump c0 d0 :: emitted CEv.emit es)
      by_cases hi0 : i < τ + 1
      · have hiτ' : i = τ := by omega
        subst hiτ'
        have hinj : c = c0 ∧ d = d0 := by
          have h1 := Option.some.inj (hi.symm.trans (readX_at hτl hrun))
          simp only [readStep, Ev.clockJump.injEq] at h1
          exact h1
        obtain ⟨rfl, rfl⟩ := hinj
        rw [htime.2]
        exact hwlt
      · refine ih (τ + 1) hτl hdrop' ?_ ?_ i (by omega) c d hi
        · show u.ref = _
          rw [after_succ _ run hτl, hrun, hu]
          rfl
        · exact timeInv_clockJump (u := u) (u' := ⟨u.ref, u.ctl, u.uarch, u.timeline ++ [(c0, u.ref.dom c0, d0)]⟩) hτl hrun rfl rfl htime
    | @glitch c' r v cap _ hcf _ _ hend' =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .glitch c' (u.ctl c').pc r v cap :: emitted CEv.emit es)
      by_cases hi0 : i < τ + 1
      · have hiτ' : i = τ := by omega
        subst hiτ'
        rw [readX_at hτl hrun] at hi
        simp only [readStep] at hi
        cases hi
      · refine ih (τ + 1) hτl hdrop' ?_ ?_ i (by omega) c d hi
        · show u.ref = _
          rw [after_succ _ run hτl, hrun, hu]
          rfl
        · exact timeInv_untimed hτl hrun rfl rfl rfl htime
    | @glitchPc c' r v cap npc _ hcf _ _ hend' _ =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .glitchPc c' (u.ctl c').pc r v cap npc :: emitted CEv.emit es)
      by_cases hi0 : i < τ + 1
      · have hiτ' : i = τ := by omega
        subst hiτ'
        rw [readX_at hτl hrun] at hi
        simp only [readStep] at hi
        cases hi
      · refine ih (τ + 1) hτl hdrop' ?_ ?_ i (by omega) c d hi
        · show u.ref = _
          rw [after_succ _ run hτl, hrun, hu]
          rfl
        · exact timeInv_untimed hτl hrun rfl rfl rfl htime
    | @undSet c0 r0 v0 cap0 npc0 _ _ _ _ _ _ _ =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .undReg c0 (u.ctl c0).pc r0 v0 cap0 npc0 :: emitted CEv.emit es)
      by_cases hi0 : i < τ + 1
      · have hiτ' : i = τ := by omega
        subst hiτ'
        rw [readX_at hτl hrun] at hi
        simp only [readStep] at hi
        cases hi
      · refine ih (τ + 1) hτl hdrop' ?_ ?_ i (by omega) c d hi
        · show u.ref = _
          rw [after_succ _ run hτl, hrun, hu]
          rfl
        · exact timeInv_untimed hτl hrun rfl rfl rfl htime
    | @undRegRead c0 r0 v0 _ _ _ =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .undRegRead c0 r0 v0 :: emitted CEv.emit es)
      by_cases hi0 : i < τ + 1
      · have hiτ' : i = τ := by omega
        subst hiτ'
        rw [readX_at hτl hrun] at hi
        simp only [readStep] at hi
        cases hi
      · refine ih (τ + 1) hτl hdrop' ?_ ?_ i (by omega) c d hi
        · show u.ref = _
          rw [after_succ _ run hτl, hrun, hu]
          rfl
        · exact timeInv_untimed hτl hrun rfl rfl rfl htime
    | @physObsCF c0 pc0 nxt0 _ _ _ =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .physObsCF c0 pc0 nxt0 :: emitted CEv.emit es)
      by_cases hi0 : i < τ + 1
      · have hiτ' : i = τ := by omega
        subst hiτ'
        rw [readX_at hτl hrun] at hi
        simp only [readStep] at hi
        cases hi
      · refine ih (τ + 1) hτl hdrop' ?_ ?_ i (by omega) c d hi
        · show u.ref = _
          rw [after_succ _ run hτl, hrun, hu]
          rfl
        · exact timeInv_untimed hτl hrun rfl rfl rfl htime
    | @restore snap0 _ =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .restore snap0 :: emitted CEv.emit es)
      exact absurd (List.mem_of_getElem? (show run[τ]? = some (Step.restore snap0) by rw [List.getElem?_eq_getElem hτl, hrun])) (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap0)

end Gabbro.Core.AB
