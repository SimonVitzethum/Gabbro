module

public import Core.Trusted.Proofs.AB.Run.Steps
public import Core.Trusted.Proofs.AB.Run.InductFold

/-
  Along a code run of A, every context of the program keeps its simulation state, so at the end B's thread of
  the context exists (`sim_run`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat} {t₀ : Ctx → TCtl}


/-- A step of the program is read as no crash. -/
theorem readStep_noCrash {s s' : State} {evs : List Ev} {r : Step} (hp : ProgStep s' r) :
    isCrashEv (readStep s evs r) = false := by
  cases r with
  | crash => exact (hp : False).elim
  | crashWarm => exact (hp : False).elim
  | _ => rfl

/-- Behind the steps `es` of a run, `rest` still to come, every context of the program stands in B where A's stands. -/
theorem sim_mid {decl : Decl} {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunFit decl hw dom dR run) (ht₀ : ∀ c, RestartTCtlOk code c (t₀ c)) (rest : Run) :
    ∀ (u : CSys) (es : List (Option CEv)) (u_end : CSys), ReachesBy (CStep code decl hw) u es u_end →
      (∀ snap : Snap, .restore snap ∉ emitted CEv.emit es) →
      ∀ τ, τ ≤ run.length → run.drop τ = emitted CEv.emit es ++ rest →
      u.ref = (State.empty dom dR).after (run.take τ) →
      (∀ c', decl.outside c' = false → SimInv code hw dom dR ua t₀ run c' τ u) →
      (∀ c', decl.outside c' = true → ∃ t' evs,
        CtrlFold (readX dom dR ua run) code hw c' (TCtl.init code c') evs t' ∧
        t'.reg = (fun _ => 0) ∧ t'.lab = (fun _ => 0) ∧
        (∀ p ∈ evs, p.1 < τ ∧ (readX dom dR ua run).event p.1 = some p.2 ∧
          ((p.2.ctx = c' ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨ p.2 = .crashWarm)) ∧
        (∀ j e, (readX dom dR ua run).event j = some e →
          ((e.ctx = c' ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm) → j < τ → (j, e) ∈ evs)) →
      TimeInv dom dR ua run τ u →
      ∀ c, decl.outside c = false → SimInv code hw dom dR ua t₀ run c (run.length - rest.length) u_end := by
  intro u es u_end hreach hres
  revert hres
  induction hreach with
  | refl u =>
    intro _ τ hτ hdrop _ hinv _ _ c hc
    have hlen : run.length - rest.length = τ := by
      have h1 := congrArg List.length (hdrop.trans (List.nil_append rest))
      rw [List.length_drop] at h1
      omega
    rw [hlen]
    exact hinv c hc
  | @cons u u1 u2 e es hst _ ih =>
    intro hres τ hτ hdrop hu hinv hinvF htime
    have hres_tail : ∀ snap : Snap, .restore snap ∉ emitted CEv.emit es :=
      fun snap hmem => hres snap (by
        simp only [emitted, List.flatMap_cons, List.mem_append]
        exact Or.inr hmem)
    cases hst with
    | @act c' i ro l _ _ hst' hend hins hx =>
      cases ro with
      | none =>
        obtain ⟨hτl0, hrun, hdrop1⟩ := drop_cons (hdrop : run.drop τ = .tick c' _ _ :: .touch c' _ _ :: (emitted CEv.emit es ++ rest))
        obtain ⟨hτl, hrun1, hdrop'⟩ := drop_cons hdrop1
        refine ih hres_tail (τ + 1 + 1) hτl hdrop' ?_ ?_ ?_ ?_
        · show Step.apply u.ref (.tick c' (hw.dur i (u.uarch (hw.timingCell (u.ref.dom c'))) (ctlView u.ref (u.ctl c') i)) i.readsArrival) = _
          rw [after_succ _ run hτl, hrun1, after_succ _ run hτl0, hrun, hu]
          rfl
        · intro c₁ hc₁
          by_cases hcc : c₁ = c'
          · subst hcc
            exact simInv_silent hR hτl hrun hrun1 hu hst' hend hins hx htime rfl (upd_self _ _ _) (hinv c₁ hc₁)
          · refine simInv_other2 (fun e' he' => ?_) (fun e' he' => ?_) (upd_other _ _ hcc) rfl (hinv c₁ hc₁)
            · rw [tick_at hτl0 hrun] at he'
              rw [← Option.some.inj he']
              exact not_mine (Ne.symm hcc) rfl
            · rw [touch_at hτl hrun1] at he'
              rw [← Option.some.inj he']
              exact not_mine (Ne.symm hcc) rfl
        · intro c₁ hout1
          exact fold_act_none (by assumption) hout1 (tick_at hτl0 hrun) (touch_at hτl hrun1) (hinvF c₁ hout1)
        · exact timeInv_set (u := ⟨u.ref, u.ctl, u.uarch, u.timeline ++ [(c', _, _)]⟩) hτl hrun1 rfl rfl rfl rfl
            (timeInv_tick (u := u) hτl0 hrun rfl rfl htime)
      | some r =>
        obtain ⟨hτl0, hrun, hdrop1⟩ :=
          drop_cons (hdrop : run.drop τ = r :: .tick c' _ _ :: .touch c' _ _ :: (emitted CEv.emit es ++ rest))
        obtain ⟨hτl1, hrun1, hdrop2⟩ := drop_cons hdrop1
        obtain ⟨hτl, hrun2, hdrop'⟩ := drop_cons hdrop2
        have hnt : r.isTime = false := by cases hx <;> rfl
        refine ih hres_tail (τ + 1 + 1 + 1) hτl hdrop' ?_ ?_ ?_ ?_
        · show Step.apply (Step.apply u.ref r) (.tick c' (hw.dur i (u.uarch (hw.timingCell (u.ref.dom c'))) (ctlView u.ref (u.ctl c') i)) i.readsArrival) = _
          rw [after_succ _ run hτl, hrun2, after_succ _ run hτl1, hrun1, after_succ _ run hτl0, hrun, hu]
          rfl
        · intro c₁ hc₁
          by_cases hcc : c₁ = c'
          · subst hcc
            exact simInv_emit hR hτl hrun hrun1 hrun2 hu hst' hend hins hx
              htime rfl (upd_self _ _ _) (hinv c₁ hc₁)
          · have hrc : r.ctx = c' := (exec_ctx hx).1
            have hm0 : ∀ e', (readX dom dR ua run).event τ = some e' → ¬ Mine c₁ e' := fun e' he' => by
              rw [readX_at hτl0 hrun] at he'
              have hf := allSteps_at (hR.guar.faithful hR.coh) hτl0
              rw [hrun] at hf
              rw [← Option.some.inj he']
              exact not_mine (by rw [readStep_ctx hf, hrc]; exact Ne.symm hcc) (readStep_noCrash (exec_progStep hx))
            have hm1 : ∀ e', (readX dom dR ua run).event (τ + 1) = some e' → ¬ Mine c₁ e' := fun e' he' => by
              rw [tick_at hτl1 hrun1] at he'
              rw [← Option.some.inj he']
              exact not_mine (Ne.symm hcc) rfl
            have hm2 : ∀ e', (readX dom dR ua run).event (τ + 1 + 1) = some e' → ¬ Mine c₁ e' := fun e' he' => by
              rw [touch_at hτl hrun2] at he'
              rw [← Option.some.inj he']
              exact not_mine (Ne.symm hcc) rfl
            by_cases hp : ∃ c₀ shp, r = .preempt c₀ c₁ shp
            · obtain ⟨c₀, shp, hp⟩ := hp
              subst hp
              refine simInv_preempted hm0 hm1 hm2 ?_ ?_ (hinv c₁ hc₁)
              · show (if c₁ = c₁ then true else _) = true
                rw [if_pos rfl]
              · exact upd_other _ _ hcc
            refine simInv_other3 hm0 hm1 hm2
              (upd_other _ _ hcc)
              (apply_ended_ne _ _ _ (by rw [hrc]; exact fun h => hcc h.symm) (exec_not_crash hx) (exec_not_crashWarm hx) (fun c₀ shp h => hp ⟨c₀, shp, h⟩)
                (exec_ne_restore hx)) (hinv c₁ hc₁)
        · intro c₁ hout1
          have hf := allSteps_at (hR.guar.faithful hR.coh) hτl0
          rw [hrun] at hf
          exact fold_act_some (by assumption) hout1 (readX_at hτl0 hrun) (tick_at hτl1 hrun1)
            (touch_at hτl hrun2) (by rw [readStep_ctx hf]; exact (exec_ctx hx).1) (hinvF c₁ hout1)
        · exact timeInv_set (u := ⟨u.ref, u.ctl, u.uarch, u.timeline ++ [(c', _, _)]⟩) hτl hrun2 rfl rfl rfl rfl
            (timeInv_tick (u := u) hτl1 hrun1 rfl rfl (timeInv_untimed (u' := u) hτl0 hrun hnt rfl rfl htime))
    | @env r ctl' ho hnd =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = r :: (emitted CEv.emit es ++ rest))
      have hnt : r.isTime = false := by cases r <;> first | rfl | exact (ho : False).elim
      refine ih hres_tail (τ + 1) hτl hdrop' ?_ ?_ ?_ (timeInv_untimed hτl hrun hnt rfl rfl htime)
      · show Step.apply u.ref r = _
        rw [after_succ _ run hτl, hrun, hu]
      · intro c₁ hc₁
        exact simInv_env hR hτl hrun ho hnd c₁ hc₁ (hinv c₁ hc₁)
      · intro c₁ hout1
        exact fold_env hout1 (readX_at hτl hrun) (hinvF c₁ hout1)
    | @spec c' pc n w ds sc _ hout hst' hend' hfc hbound htr =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .spec c' pc n _ w sc ds :: (emitted CEv.emit es ++ rest))
      refine ih hres_tail (τ + 1) hτl hdrop' ?_ ?_ ?_ (timeInv_spec hτl hrun rfl rfl htime)
      · show (Step.spec c' pc n (hw.timingCell (u.ref.dom c')) w sc ds).apply u.ref = _
        rw [after_succ _ run hτl, hrun, hu]
      · intro c₁ hc₁
        by_cases hcc : c₁ = c'
        · subst hcc
          exact simInv_spec hR hτl hrun hu hst' hend' rfl rfl hfc hbound htr ht₀ hinv hinvF htime (hinv c₁ hc₁)
        · refine simInv_other (fun e' he' => ?_) rfl rfl (hinv c₁ hc₁)
          have hee := Option.some.inj (he'.symm.trans (readX_at hτl hrun))
          subst hee
          exact not_mine (Ne.symm hcc) rfl
      · intro c₁ hout1
        have hnotmine : ∀ e, (readX dom dR ua run).event τ = some e → ¬ Mine c₁ e := by
          intro e hev hmine
          have hee := Option.some.inj (hev.symm.trans (readX_at hτl hrun))
          rcases hmine with ⟨h1, -⟩ | h1
          · have hcc : c' = c₁ := by have h2 := h1; rw [hee] at h2; exact h2
            rw [hcc] at hout; exact absurd hout (by rw [hout1]; decide)
          · rw [hee] at h1; have h1' : (false : Bool) = true := h1; cases h1'
        exact fold_other hout1 hnotmine (hinvF c₁ hout1)
    | @noise cell w hn =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .noise cell w :: (emitted CEv.emit es ++ rest))
      refine ih hres_tail (τ + 1) hτl hdrop' ?_ ?_ ?_ (timeInv_set hτl hrun rfl rfl rfl rfl htime)
      · show u.ref = _
        rw [after_succ _ run hτl, hrun, hu]
        rfl
      · intro c₁ hc₁
        have he : (readX dom dR ua run).event τ = some (.noise cell w) := readX_at hτl hrun
        have hτs : τ < (readX dom dR ua run).size := by rw [readX_size]; exact hτl
        refine simInv_other (fun e' he' => ?_) rfl rfl (hinv c₁ hc₁)
        rw [he] at he'
        rw [← Option.some.inj he']
        exact not_mine_hw rfl rfl
      · intro c₁ hout1
        have hnotmine : ∀ e, (readX dom dR ua run).event τ = some e → ¬ Mine c₁ e := by
          intro e hev hmine
          have hee := Option.some.inj (hev.symm.trans (readX_at hτl hrun))
          rcases hmine with ⟨-, h2⟩ | h1
          · rw [hee] at h2; have h2' : (true : Bool) = false := h2; cases h2'
          · rw [hee] at h1; have h1' : (false : Bool) = true := h1; cases h1'
        exact fold_other hout1 hnotmine (hinvF c₁ hout1)
    | @clockJump c d _ =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .clockJump c d :: (emitted CEv.emit es ++ rest))
      refine ih hres_tail (τ + 1) hτl hdrop' ?_ ?_ ?_ (timeInv_clockJump (u := u) (u' := ⟨u.ref, u.ctl, u.uarch, u.timeline ++ [(c, u.ref.dom c, d)]⟩) hτl hrun rfl rfl htime)
      · show u.ref = _
        rw [after_succ _ run hτl, hrun, hu]
        rfl
      · intro c₁ hc₁
        have he : (readX dom dR ua run).event τ = some (.clockJump c d) := readX_at hτl hrun
        have hτs : τ < (readX dom dR ua run).size := by rw [readX_size]; exact hτl
        refine simInv_other (fun e' he' => ?_) rfl rfl (hinv c₁ hc₁)
        rw [he] at he'
        rw [← Option.some.inj he']
        exact not_mine_hw rfl rfl
      · intro c₁ hout1
        have hnotmine : ∀ e, (readX dom dR ua run).event τ = some e → ¬ Mine c₁ e := by
          intro e hev hmine
          have hee := Option.some.inj (hev.symm.trans (readX_at hτl hrun))
          rcases hmine with ⟨-, h2⟩ | h1
          · rw [hee] at h2; have h2' : (true : Bool) = false := h2; cases h2'
          · rw [hee] at h1; have h1' : (false : Bool) = true := h1; cases h1'
        exact fold_other hout1 hnotmine (hinvF c₁ hout1)
    | @glitch c' r v cap _ hcf _ _ hend' =>
      obtain ⟨hτl, hrun, hdrop'⟩ :=
        drop_cons (hdrop : run.drop τ = .glitch c' (u.ctl c').pc r v cap :: (emitted CEv.emit es ++ rest))
      refine ih hres_tail (τ + 1) hτl hdrop' ?_ ?_ ?_ (timeInv_untimed hτl hrun rfl rfl rfl htime)
      · show u.ref = _
        rw [after_succ _ run hτl, hrun, hu]
        rfl
      · intro c₁ hc₁
        have he : (readX dom dR ua run).event τ = some (.glitch c' (u.ctl c').pc r v (toHandle cap)) :=
          readX_at hτl hrun
        have hτs : τ < (readX dom dR ua run).size := by rw [readX_size]; exact hτl
        by_cases hcc : c₁ = c'
        · subst hcc
          exact simInv_glitch (u := u) hcf rfl (upd_self u.ctl c₁ _) hend' hτs he (hinv c₁ hc₁)
        · refine simInv_other (fun e' he' => ?_) (upd_other _ _ hcc) rfl (hinv c₁ hc₁)
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine (Ne.symm hcc) rfl
      · intro c₁ hout1
        have hnotmine : ∀ e, (readX dom dR ua run).event τ = some e → ¬ Mine c₁ e := by
          intro e hev hmine
          have hee := Option.some.inj (hev.symm.trans (readX_at hτl hrun))
          have hact : decl.outside c' = false := by assumption
          rcases hmine with ⟨h1, -⟩ | h1
          · have hcc : c' = c₁ := by have h2 := h1; rw [hee] at h2; exact h2
            rw [hcc] at hact; exact absurd hact (by rw [hout1]; decide)
          · rw [hee] at h1; have h1' : (false : Bool) = true := h1; cases h1'
        exact fold_other hout1 hnotmine (hinvF c₁ hout1)
    | @glitchPc c' r v cap npc _ hcf _ _ hend' hn =>
      obtain ⟨hτl, hrun, hdrop'⟩ :=
        drop_cons (hdrop : run.drop τ = .glitchPc c' (u.ctl c').pc r v cap npc :: (emitted CEv.emit es ++ rest))
      refine ih hres_tail (τ + 1) hτl hdrop' ?_ ?_ ?_ (timeInv_untimed hτl hrun rfl rfl rfl htime)
      · show u.ref = _
        rw [after_succ _ run hτl, hrun, hu]
        rfl
      · intro c₁ hc₁
        have he : (readX dom dR ua run).event τ = some (.glitchPc c' (u.ctl c').pc r v (toHandle cap) npc) :=
          readX_at hτl hrun
        have hτs : τ < (readX dom dR ua run).size := by rw [readX_size]; exact hτl
        by_cases hcc : c₁ = c'
        · subst hcc
          exact simInv_glitchPc (u := u) hcf rfl (upd_self u.ctl c₁ _) hend' hn hτs he (hinv c₁ hc₁)
        · refine simInv_other (fun e' he' => ?_) (upd_other _ _ hcc) rfl (hinv c₁ hc₁)
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine (Ne.symm hcc) rfl
      · intro c₁ hout1
        have hnotmine : ∀ e, (readX dom dR ua run).event τ = some e → ¬ Mine c₁ e := by
          intro e hev hmine
          have hee := Option.some.inj (hev.symm.trans (readX_at hτl hrun))
          have hact : decl.outside c' = false := by assumption
          rcases hmine with ⟨h1, -⟩ | h1
          · have hcc : c' = c₁ := by have h2 := h1; rw [hee] at h2; exact h2
            rw [hcc] at hact; exact absurd hact (by rw [hout1]; decide)
          · rw [hee] at h1; have h1' : (false : Bool) = true := h1; cases h1'
        exact fold_other hout1 hnotmine (hinvF c₁ hout1)
    | @undSet c' r v cap npc _ hnd _ hst' hend' _ _ =>
      obtain ⟨hτl, hrun, hdrop'⟩ :=
        drop_cons (hdrop : run.drop τ = .undReg c' (u.ctl c').pc r v cap npc :: (emitted CEv.emit es ++ rest))
      refine ih hres_tail (τ + 1) hτl hdrop' ?_ ?_ ?_ (timeInv_untimed hτl hrun rfl rfl rfl htime)
      · show u.ref = _
        rw [after_succ _ run hτl, hrun, hu]
        rfl
      · intro c₁ hc₁
        have he : (readX dom dR ua run).event τ =
            some (.undSet c' (u.ctl c').pc r v (toHandle cap) npc) :=
          readX_at hτl hrun
        have hτs : τ < (readX dom dR ua run).size := by rw [readX_size]; exact hτl
        by_cases hcc : c₁ = c'
        · subst hcc
          exact simInv_undSet (u := u) hnd rfl (upd_self u.ctl c₁ _) hend' hτs he (hinv c₁ hc₁)
        · refine simInv_other (fun e' he' => ?_) (upd_other _ _ hcc) rfl (hinv c₁ hc₁)
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine (Ne.symm hcc) rfl
      · intro c₁ hout1
        have hnotmine : ∀ e, (readX dom dR ua run).event τ = some e → ¬ Mine c₁ e := by
          intro e hev hmine
          have hee := Option.some.inj (hev.symm.trans (readX_at hτl hrun))
          have hact : decl.outside c' = false := by assumption
          rcases hmine with ⟨h1, -⟩ | h1
          · have hcc : c' = c₁ := by have h2 := h1; rw [hee] at h2; exact h2
            rw [hcc] at hact; exact absurd hact (by rw [hout1]; decide)
          · rw [hee] at h1; have h1' : (false : Bool) = true := h1; cases h1'
        exact fold_other hout1 hnotmine (hinvF c₁ hout1)
    | @undRegRead c' r v _ _ _ =>
      obtain ⟨hτl, hrun, hdrop'⟩ :=
        drop_cons (hdrop : run.drop τ = .undRegRead c' r v :: (emitted CEv.emit es ++ rest))
      refine ih hres_tail (τ + 1) hτl hdrop' ?_ ?_ ?_ (timeInv_untimed hτl hrun rfl rfl rfl htime)
      · show u.ref = _
        rw [after_succ _ run hτl, hrun, hu]
        rfl
      · intro c₁ hc₁
        have he : (readX dom dR ua run).event τ = some (.undRegRead c' r v) := readX_at hτl hrun
        have hτs : τ < (readX dom dR ua run).size := by rw [readX_size]; exact hτl
        refine simInv_other (fun e' he' => ?_) rfl rfl (hinv c₁ hc₁)
        rw [he] at he'
        rw [← Option.some.inj he']
        exact not_mine_hw rfl rfl
      · intro c₁ hout1
        have hnotmine : ∀ e, (readX dom dR ua run).event τ = some e → ¬ Mine c₁ e := by
          intro e hev hmine
          have hee := Option.some.inj (hev.symm.trans (readX_at hτl hrun))
          rcases hmine with ⟨-, h2⟩ | h1
          · rw [hee] at h2; have h2' : (true : Bool) = false := h2; cases h2'
          · rw [hee] at h1; have h1' : (false : Bool) = true := h1; cases h1'
        exact fold_other hout1 hnotmine (hinvF c₁ hout1)
    | @physObsCF c' pc nxt _ _ _ =>
      obtain ⟨hτl, hrun, hdrop'⟩ :=
        drop_cons (hdrop : run.drop τ = .physObsCF c' pc nxt :: (emitted CEv.emit es ++ rest))
      refine ih hres_tail (τ + 1) hτl hdrop' ?_ ?_ ?_ (timeInv_untimed hτl hrun rfl rfl rfl htime)
      · show u.ref = _
        rw [after_succ _ run hτl, hrun, hu]
        rfl
      · intro c₁ hc₁
        have he : (readX dom dR ua run).event τ = some (.physObsCF c' pc nxt) := readX_at hτl hrun
        have hτs : τ < (readX dom dR ua run).size := by rw [readX_size]; exact hτl
        refine simInv_other (fun e' he' => ?_) rfl rfl (hinv c₁ hc₁)
        rw [he] at he'
        rw [← Option.some.inj he']
        exact not_mine_hw rfl rfl
      · intro c₁ hout1
        have hnotmine : ∀ e, (readX dom dR ua run).event τ = some e → ¬ Mine c₁ e := by
          intro e hev hmine
          have hee := Option.some.inj (hev.symm.trans (readX_at hτl hrun))
          rcases hmine with ⟨-, h2⟩ | h1
          · rw [hee] at h2; have h2' : (true : Bool) = false := h2; cases h2'
          · rw [hee] at h1; have h1' : (false : Bool) = true := h1; cases h1'
        exact fold_other hout1 hnotmine (hinvF c₁ hout1)
    | @restore snap _ =>
      exfalso
      apply hres snap
      simp only [emitted, List.flatMap_cons, CEv.emit]
      exact List.mem_append_left _ List.mem_cons_self


/-- Every context of the program follows its code in B through its events of the reading. -/
theorem sim_run {decl : Decl} {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunFit decl hw dom dR run) (ht₀ : ∀ c, RestartTCtlOk code c (t₀ c)) (c : Ctx) (hc : decl.outside c = false)
    (u : CSys) (es : List (Option CEv)) (u_end : CSys) (h1 : ReachesBy (CStep code decl hw) u es u_end)
    (h2 : ∀ snap : Snap, .restore snap ∉ emitted CEv.emit es) (τ : Nat) (h3 : τ ≤ run.length)
    (h4 : run.drop τ = emitted CEv.emit es) (h5 : u.ref = (State.empty dom dR).after (run.take τ))
    (h6 : ∀ c', decl.outside c' = false → SimInv code hw dom dR ua t₀ run c' τ u)
    (h7 : ∀ c', decl.outside c' = true → ∃ t' evs,
      CtrlFold (readX dom dR ua run) code hw c' (TCtl.init code c') evs t' ∧
      t'.reg = (fun _ => 0) ∧ t'.lab = (fun _ => 0) ∧
      (∀ p ∈ evs, p.1 < τ ∧ (readX dom dR ua run).event p.1 = some p.2 ∧
        ((p.2.ctx = c' ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨ p.2 = .crashWarm)) ∧
      (∀ j e, (readX dom dR ua run).event j = some e →
        ((e.ctx = c' ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm) → j < τ → (j, e) ∈ evs))
    (h8 : TimeInv dom dR ua run τ u) :
    Thread (readX dom dR ua run) code hw c (t₀ c) (evsFrom (readX dom dR ua run) c 0) :=
  simInv_final hR (Nat.le_refl _)
    (sim_mid hR ht₀ [] u es u_end h1 h2 τ h3 (h4.trans (List.append_nil _).symm) h5 h6 h7 h8 c hc)

end Gabbro.Core.AB
