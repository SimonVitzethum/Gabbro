module

public import Core.Trusted.Proofs.AB.Runtime.Mca
public import Core.Trusted.Proofs.AB.Run.Between
public import Core.Trusted.Proofs.AB.Run.TheoremCache
public import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.AB.Run.TheoremUnd

/- The reading facts of the remaining step kinds and forced exits (`reading_faults` on), split out of
   `AB.Run.TheoremUnd` so the three files stay below the size guard; `TheoremBounds` and `TheoremUnd`
   are imported here, so every name of the former `Theorem` stands behind this module. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- A fault in the reading comes from a fault of the memory, which only hardware with faults makes. -/
theorem reading_faults {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) :
    ∀ i l v, (readX dom dR run).event i = some (.fault l v) → hw.faults = true ∨ hw.stableHw = false := by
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
    ∀ i, (readX dom dR run).event i = some .crash → hw.crashes = true ∨ hw.stableHw = false := by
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

/-- A touch of the outside in the reading touches a timing cell the outside shares. -/
theorem reading_noise {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) :
    ∀ i cell w, (readX dom dR run).event i = some (.noise cell w) → hw.outsideTouches cell = true ∨
      (∃ d, hw.timingCell d = cell ∧ hw.memPartitioned d = false) ∨ hw.stableHw = false := by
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

/-- A partial reset in the reading comes from a declared device on hardware without row 30. -/
theorem reading_resetDev {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) :
    ∀ (u : CSys) (es : List (Option CEv)) (u2 : CSys), ReachesBy (CStep code decl hw) u es u2 →
    ∀ τ, τ ≤ run.length → run.drop τ = emitted CEv.emit es →
      ∀ i ≥ τ, ∀ d, (readX dom dR run).event i = some (.resetDev d) →
        decl.device d = true ∧ hw.noPartialReset = false := by
  intro u es u2 hreach
  induction hreach with
  | refl =>
    intro τ hτ hdrop i hiτ d hi
    have hlen2 : run.length ≤ τ := by
      have h2 := congrArg List.length hdrop
      simp only [List.length_drop, emitted, List.flatMap_nil, List.length_nil] at h2
      omega
    have hnone : (readX dom dR run).event i = none :=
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
          exact ⟨ho.1, ho.2.1⟩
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
    | @undSet c0 r0 v0 cap0 npc0 _ _ _ _ _ _ _ _ =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .undReg c0 (u.ctl c0).pc r0 v0 cap0 npc0 :: emitted CEv.emit es)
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
      TimeInv dom dR run τ u → ∀ i ≥ τ, ∀ c d, (readX dom dR run).event i = some (.clockJump c d) →
        hw.wall (((readX dom dR run).timelineBefore i) ++ [(c, d)]) <
          hw.wall ((readX dom dR run).timelineBefore i) + d := by
  intro u es u2 hreach
  induction hreach with
  | refl =>
    intro τ hτ hdrop hu htime i _ c d hi
    have hlen2 : run.length ≤ τ := by
      have h2 := congrArg List.length hdrop
      simp only [List.length_drop, emitted, List.flatMap_nil, List.length_nil] at h2
      omega
    have hnone : (readX dom dR run).event i = none :=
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
          · show Step.apply u.ref (.tick c' (hw.dur ins (u.uarch (hw.timingCell (u.ref.dom c'))) (ctlView (u.ctl c') ins)) ins.readsArrival) = _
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
          · show Step.apply (Step.apply u.ref r) (.tick c' (hw.dur ins (u.uarch (hw.timingCell (u.ref.dom c'))) (ctlView (u.ctl c') ins)) ins.readsArrival) = _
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
    | @undSet c0 r0 v0 cap0 npc0 _ _ _ _ _ _ _ _ =>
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
    | @restore snap0 _ =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .restore snap0 :: emitted CEv.emit es)
      by_cases hi0 : i < τ + 1
      · have hiτ' : i = τ := by omega
        subst hiτ'
        rw [readX_at hτl hrun] at hi
        simp only [readStep] at hi
        cases hi
      · refine ih (τ + 1) hτl hdrop' ?_ ?_ i (by omega) c d hi
        · show (Step.restore snap0).apply u.ref = _
          rw [after_succ _ run hτl, hrun, hu]
        · refine ⟨fun cell => ?_, ?_⟩
          · have he := readX_at hτl hrun
            rw [uarchAt_succ_none he (show (Step.apply ((State.empty dom dR).after (run.take τ)) (Step.restore snap0)).uarch = snap0.uarch from rfl)]
          · have he := readX_at hτl hrun
            rw [timelineBefore_succ_none he (show (readStep ((State.empty dom dR).after (run.take τ)) (readRun (State.empty dom dR) [] (run.take τ)) (Step.restore snap0)).tickOf = none from rfl) (fun c d hEq => by cases hEq)]
            exact htime.2

/-- A write-back of the cache in the reading comes from hardware that may crash. -/
theorem reading_writeBack {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) :
    ∀ i l, (readX dom dR run).event i = some (.writeBack l) → hw.crashes = true ∨ hw.stableHw = false := by
  intro i l hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at horig hk
  cases hr : run[i] with
  | writeBack l' =>
    rw [hr] at ho
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hT, _⟩
    · exact hp.elim
    · exact ho
    · cases hT
  | _ => rw [hr] at he; cases he

/-- A device drain in the reading comes from incoherent DMA hardware. -/
theorem reading_drainDev {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) :
    ∀ i l, (readX dom dR run).event i = some (.drainDev l) → hw.dmaCoherent = false := by
  intro i l hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at horig hk
  cases hr : run[i] with
  | drainDev l' =>
    rw [hr] at ho
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hT, _⟩
    · exact hp.elim
    · exact ho.1
    · cases hT
  | _ => rw [hr] at he; cases he

/-- A device write in the reading comes from incoherent DMA hardware. -/
theorem reading_devWrite {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) :
    ∀ i h e, (readX dom dR run).event i = some (.devWrite h e) → hw.dmaCoherent = false := by
  intro i h e hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at horig hk
  cases hr : run[i] with
  | devWrite c via ev =>
    rw [hr] at ho he
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hT, _⟩
    · exact hp.elim
    · exact ho.2.1
    · cases hT
  | _ => rw [hr] at he; cases he

/-- The reading of a run of A is an execution of B, given that B finds every grant and share of the reading on
    a held handle of a live cell (`Agree.Temporal` proves both). -/
theorem revoked_apply (s : State) (r : Step) {p : Loc × Nat} (h : p ∈ s.revoked)
    (hres : ∀ snap : Snap, r ≠ .restore snap) :
    p ∈ (Step.apply s r).revoked := by
  cases r with
  | restore snap => exact absurd rfl (hres snap)
  | revoke c via => exact List.mem_cons_of_mem _ h
  | _ => exact h

/-- A cell revoked before step `n` stays among the revoked cells. -/
theorem revoked_kept (s₀ : State) (run : Run) (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ n, n ≤ run.length → ∀ r c cap shp, r < n → run[r]? = some (.revoke c cap shp) →
      (cap.loc, cap.gen) ∈ (s₀.after (run.take n)).revoked := by
  intro n
  induction n with
  | zero => intro _ r c cap hr; omega
  | succ n ih =>
    intro hn r c cap shp hr hrr
    have hnl : n < run.length := by omega
    rw [after_succ _ run hnl]
    rcases Nat.lt_or_ge r n with h | h
    · exact revoked_apply _ run[n] (ih (by omega) r c cap shp h hrr)
        (fun snap heq => hres snap (List.mem_of_getElem? (by
          rw [List.getElem?_eq_getElem (show n < run.length by omega), heq])))
    · have hrn : r = n := by omega
      subst hrn
      rw [List.getElem?_eq_getElem hnl] at hrr
      rw [Option.some.inj hrr]
      exact List.mem_cons_self ..

theorem revoked_mem_of_reading {dom : Ctx → Domain} {run : Run}
    (hres : ∀ snap : Snap, .restore snap ∉ run) {p r : Nat} {c : Ctx} {cap : Cap} {shp : Label}
    (hp : p ≤ run.length) (hrp : r < p) (hr : run[r] = .revoke c cap shp) :
    (cap.loc, cap.gen) ∈ ((State.empty dom dR).after (run.take p)).revoked :=
  revoked_kept _ _ hres p hp r c cap shp hrp
    (by rw [List.getElem?_eq_getElem (by omega), hr])

/-- A context forced out stays forced out until a crash. -/
theorem forced_stays (dom : Ctx → Domain) (run : Run) (c : Ctx) {a : Nat}
    (h : c ∈ ((State.empty dom dR).after (run.take a)).forced)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ d, a + d ≤ run.length → (∀ m, a ≤ m → m < a + d → run[m]? ≠ some .crash ∧ run[m]? ≠ some .crashWarm) →
      c ∈ ((State.empty dom dR).after (run.take (a + d))).forced := by
  intro d
  induction d with
  | zero => exact fun _ _ => h
  | succ d ih =>
    intro hd hnc
    have hk : a + d < run.length := by omega
    have hp := ih (by omega) (fun m h1 h2 => hnc m h1 (by omega))
    rw [show a + (d + 1) = a + d + 1 by omega, after_succ _ run hk]
    have hnr : run[a + d]? ≠ some .crash ∧ run[a + d]? ≠ some .crashWarm := hnc (a + d) (by omega) (by omega)
    generalize hrgen : run[a + d] = r at hnr
    cases r with
    | preempt c₀ c' => exact List.mem_cons_of_mem _ hp
    | crash => exact absurd (by rw [List.getElem?_eq_getElem hk, hrgen]) hnr.1
    | crashWarm => exact absurd (by rw [List.getElem?_eq_getElem hk, hrgen]) hnr.2
    | restore snap =>
      exact (hres snap (List.mem_of_getElem? (by
        rw [List.getElem?_eq_getElem hk, hrgen]))).elim
    | _ => exact hp

end Gabbro.Core.AB
