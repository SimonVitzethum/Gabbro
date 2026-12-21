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
        · exact timeInv_untimed hτl hrun rfl rfl htime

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

/-- After a forced exit of a context of the program, the reading has nothing of that context before the next
    crash but answers: A forces it out by ending it, and an ended context does not act, and a context forced
    out has no tick, touch or transient run either. -/
theorem reading_preempted {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {c : Ctx} (hc : decl.outside c = false) :
    ∀ j c₀ hs shp, (readX dom dR run).event j = some (.preempt c₀ c hs shp) →
      ∀ p ∈ evsFrom (readX dom dR run) c 0, j < p.1 →
        (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ p.2 = .crashWarm ∨
        (∃ k, j < k ∧ k < p.1 ∧ ((readX dom dR run).event k = some .crash ∨
          (readX dom dR run).event k = some .crashWarm)) ∨
        ∃ c' d, p.2 = .clockJump c' d := by
  intro j c₀ hs shp hj p hp hjp
  have hdom := hR.wf.domain
  obtain ⟨_, hpe, hpm⟩ := (mem_evsFrom hdom _ 0 rfl p).mp hp
  rcases mine_iff.mp hpm with hpc | hpcr
  rotate_left
  · rcases hpcr with hpcr | hpcr
    · exact Or.inr (Or.inl hpcr)
    · exact Or.inr (Or.inr (Or.inl hpcr))
  by_cases hcr : ∃ k, j < k ∧ k < p.1 ∧ ((readX dom dR run).event k = some .crash ∨
      (readX dom dR run).event k = some .crashWarm)
  · exact Or.inr (Or.inr (Or.inr (Or.inl hcr)))
  obtain ⟨hjl, hjs⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hrj : run[j] = .preempt c₀ c shp := by
    revert hjs
    generalize run[j] = r
    intro hjs
    cases r <;> cases hjs
    rfl
  have hin : ((State.empty dom dR).after (run.take (j + 1))).ended c = true := by
    rw [after_succ _ run hjl, hrj]
    show (upd _ c true) c = true
    unfold upd
    rw [if_pos rfl]
  have hinF : c ∈ ((State.empty dom dR).after (run.take (j + 1))).forced := by
    rw [after_succ _ run hjl, hrj]
    exact List.mem_cons_self ..
  obtain ⟨hpl, hep⟩ := reading_at hpe
  have hctx : run[p.1].ctx = c := by rw [reading_step_ctx hR hpl hep]; exact hpc.1
  have hstay : ((State.empty dom dR).after (run.take p.1)).ended c = true := by
    cases he : ((State.empty dom dR).after (run.take p.1)).ended c with
    | true => rfl
    | false =>
      obtain ⟨k, h1, h2, h3⟩ := crash_between_of_ended (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) hin (p.1 - (j + 1)) (by omega)
        (by rw [show j + 1 + (p.1 - (j + 1)) = p.1 by omega]; exact he)
      rcases h3 with h3 | h3
      · exact (hcr ⟨k, by omega, by omega, Or.inl ((crash_reading (dR := dR) (dom := dom)).mp h3)⟩).elim
      · exact (hcr ⟨k, by omega, by omega, Or.inr ((crashWarm_reading (dR := dR) (dom := dom)).mp h3)⟩).elim
  have hstayF : c ∈ ((State.empty dom dR).after (run.take p.1)).forced := by
    have := forced_stays dom run c hinF (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic)
      (p.1 - (j + 1)) (by omega) (fun m h1 h2 => ⟨fun hm => hcr ⟨m, by omega, by omega, Or.inl ((crash_reading (dR := dR) (dom := dom)).mp hm)⟩,
        fun hm => hcr ⟨m, by omega, by omega, Or.inr ((crashWarm_reading (dR := dR) (dom := dom)).mp hm)⟩⟩)
    rw [show j + 1 + (p.1 - (j + 1)) = p.1 by omega] at this
    exact this
  have ho := allSteps_at hR.origin hpl
  rcases ho with ⟨c', _, hne, _, hc', _⟩ | ho | ⟨hTk, _, hTf, _⟩
  · rw [hctx] at hc'
    rw [← hc', hstay] at hne
    cases hne
  · cases hr : run[p.1] with
    | recv c'' m =>
      rw [hr] at hctx hep
      have hcc : c'' = c := hctx
      subst hcc
      exact Or.inl ⟨toMessage m, hep⟩
    | access o cap ev a dur =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | alloc o base size label kind purpose dur layout exec shp =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | allocFresh o base size label kind purpose dur layout exec shp content =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | grant o d cap a =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | share o d cap =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | crash =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | fault l v =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | writeBack l =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | preempt o c' =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | devWrite o via ev =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | drainDev l =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | flushDev o loc gen =>
      rw [hr] at ho hctx
      have h1 : decl.outside o = true := ho
      rw [show o = c from hctx, hc] at h1
      cases h1
    | resetDev d =>
      rw [hr] at ho hctx
      have hd : d = c := hctx
      subst hd
      rw [ho.2.2.2] at hstay
      cases hstay
    | crashWarm =>
      exact Or.inr (Or.inr (Or.inl (by rw [hr] at hep; exact hep)))
    | clockJump c' d =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c', d, by rw [hr] at hep; exact hep⟩))))))))
    | undRead l =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | undWrite l v =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | undReg c' pc' rg v cap npc =>
      rw [hr] at ho
      exact (ho : False).elim
    | copyOut l =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | physObs l =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | restore snap =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | _ =>
      rw [hr] at ho
      exact (ho : False).elim
  · cases hr : run[p.1] with
    | tick c' d =>
      exfalso
      rw [hr] at hctx hTf
      exact hTf c' rfl (by rw [show c' = c from hctx]; exact hstayF)
    | touch c' cl w =>
      exfalso
      rw [hr] at hctx hTf
      exact hTf c' rfl (by rw [show c' = c from hctx]; exact hstayF)
    | spec c' pc n cl w =>
      exfalso
      rw [hr] at hctx hTf
      exact hTf c' rfl (by rw [show c' = c from hctx]; exact hstayF)
    | noise cl w =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | clockJump c' d =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c', d, by rw [hr] at hep; exact hep⟩))))))))
    | _ =>
      rw [hr] at hTk
      cases hTk

/-- A device translation cache entry still present after the first `n` steps was seeded by the
revocation at its index (whose cell it names), and no flush of its window came since. -/
theorem devCache_mem_revoke {dom : Ctx → Domain} {run : Run} :
    ∀ n, n ≤ run.length → ∀ (l : Loc) (g sz : Nat),
      (l, g, sz) ∈ ((State.empty dom dR).after (run.take n)).devCache →
      ∃ (r : Nat) (hrlen : r < run.length) (c' : Ctx) (via' : Cap) (cell : Cell), r < n ∧ run[r] = .revoke c' via' ∧ via'.loc = l ∧
        via'.gen = g ∧
        (((State.empty dom dR).after (run.take r)).cells l) = some cell ∧ cell.gen = g ∧
        cell.size = sz ∧
        ∀ f cf, r < f → f < n → ∀ (hf : f < run.length), run[f] ≠ .flushDev cf l g := by
  intro n
  induction n with
  | zero =>
    intro _ l g sz h
    cases h
  | succ n ih =>
    intro hn l g sz h
    have hnl : n < run.length := by omega
    rw [after_succ _ run hnl] at h
    revert h
    generalize hgenx : run[n] = st
    intro h
    cases st with
    | revoke c' via' =>
      cases hcell : ((State.empty dom dR).after (run.take n)).cells via'.loc with
      | none =>
        change (l, g, sz) ∈ (match ((State.empty dom dR).after (run.take n)).cells via'.loc with
          | some cell => if cell.gen = via'.gen then
              (via'.loc, via'.gen, cell.size) :: ((State.empty dom dR).after (run.take n)).devCache
            else ((State.empty dom dR).after (run.take n)).devCache
          | none => ((State.empty dom dR).after (run.take n)).devCache) at h
        rw [hcell] at h
        obtain ⟨r, hrlen, c0, via0, cell, hr, hstep, hloc, hgen, hcell0, hgen0, hsz0, hfree⟩ :=
          ih (by omega) l g sz h
        refine ⟨r, hrlen, c0, via0, cell, by omega, hstep, hloc, hgen, hcell0, hgen0, hsz0, ?_⟩
        intro f cf hf1 hf2 _ hcon
        by_cases hf3 : f < n
        · exact hfree f cf hf1 hf3 (by omega) hcon
        · have hfn : f = n := by omega
          subst hfn
          rw [hgenx] at hcon
          cases hcon
      | some cell =>
        by_cases hgen : cell.gen = via'.gen
        · change (l, g, sz) ∈ (match ((State.empty dom dR).after (run.take n)).cells via'.loc with
            | some cell => if cell.gen = via'.gen then
                (via'.loc, via'.gen, cell.size) :: ((State.empty dom dR).after (run.take n)).devCache
              else ((State.empty dom dR).after (run.take n)).devCache
            | none => ((State.empty dom dR).after (run.take n)).devCache) at h
          rw [hcell] at h
          simp only [hgen, ↓reduceIte] at h
          rcases List.mem_cons.mp h with hhead | htail
          · cases hhead
            exact ⟨n, by omega, c', via', cell, Nat.lt_succ_self n, hgenx, rfl, rfl, hcell, hgen, rfl,
              fun f cf hf1 hf2 _ _ => by omega⟩
          · obtain ⟨r, hrlen, c0, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hfree⟩ :=
              ih (by omega) l g sz htail
            refine ⟨r, hrlen, c0, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0, ?_⟩
            intro f cf hf1 hf2 _ hcon
            by_cases hf3 : f < n
            · exact hfree f cf hf1 hf3 (by omega) hcon
            · have hfn : f = n := by omega
              subst hfn
              rw [hgenx] at hcon
              cases hcon
          obtain ⟨r, hrlen, c0, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hfree⟩ :=
            ih (by omega) l g sz h
          refine ⟨r, hrlen, c0, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0, ?_⟩
          intro f cf hf1 hf2 _ hcon
          by_cases hf3 : f < n
          · exact hfree f cf hf1 hf3 (by omega) hcon
          · have hfn : f = n := by omega
            subst hfn
            rw [hgenx] at hcon
            cases hcon
    | flushDev cf' loc' gen' =>
      change (l, g, sz) ∈ (((State.empty dom dR).after (run.take n)).devCache.filter
        (fun e => !(e.1 = loc' ∧ e.2.1 = gen'))) at h
      rw [List.mem_filter] at h
      obtain ⟨hmem, hne⟩ := h
      obtain ⟨r, hrlen, c0, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hfree⟩ :=
        ih (by omega) l g sz hmem
      refine ⟨r, hrlen, c0, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0, ?_⟩
      intro f cf hf1 hf2 _ hcon
      by_cases hf3 : f < n
      · exact hfree f cf hf1 hf3 (by omega) hcon
      · have hfn : f = n := by omega
        subst hfn
        rw [hgenx] at hcon
        cases hcon
        have hcontra := hne
        simp only [Bool.not_eq_true, decide_eq_false_iff_not] at hcontra
        have hcontra' : Bool.false = true := hcontra
        cases hcontra'
    | crash =>
      change (l, g, sz) ∈ ([] : List (Loc × Nat × Nat)) at h
      cases h
    | resetDev d =>
      change (l, g, sz) ∈ ([] : List (Loc × Nat × Nat)) at h
      cases h
    | _ =>
      exact ih (by omega) l g sz h
end Gabbro.Core.AB
