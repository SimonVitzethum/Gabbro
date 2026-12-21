module

public import Core.Trusted.Proofs.AB.Run.Steps

/-
  Along a code run of A, every context of the program keeps its simulation state, so at the end B's thread of
  the context exists (`sim_run`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

theorem upd_self {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : upd f a b a = b := by
  show (if a = a then b else f a) = b
  rw [if_pos rfl]

theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (b : β) (h : x ≠ a) : upd f a b x = f x := by
  show (if x = a then b else f x) = f x
  rw [if_neg h]

/-- A step of the program is read as no crash. -/
theorem readStep_noCrash {s s' : State} {evs : List Ev} {r : Step} (hp : ProgStep s' r) :
    isCrashEv (readStep s evs r) = false := by
  cases r with
  | crash => exact (hp : False).elim
  | crashWarm => exact (hp : False).elim
  | _ => rfl

/-- Every context of the program follows its code in B through its events of the reading. -/
theorem sim_run {decl : Decl} {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) (c : Ctx) (hc : decl.outside c = false) :
    ∀ (u : CSys) (es : List (Option CEv)) (u_end : CSys), ReachesBy (CStep code decl hw) u es u_end →
      (∀ snap : Snap, .restore snap ∉ emitted CEv.emit es) →
      ∀ τ, τ ≤ run.length → run.drop τ = emitted CEv.emit es → u.ref = (State.empty dom dR).after (run.take τ) →
      SimInv code hw dom dR run c τ u → TimeInv dom dR run τ u →
      Thread (readX dom dR run) code hw c (TCtl.init code c) (evsFrom (readX dom dR run) c 0) := by
  intro u es u_end hreach hres
  revert hres
  induction hreach with
  | refl u =>
    intro _ τ _ hdrop _ hinv _
    have hlen : run.length ≤ τ := by
      have := congrArg List.length hdrop
      rw [List.length_drop] at this
      have h0 : (emitted CEv.emit ([] : List (Option CEv))).length = 0 := rfl
      omega
    exact simInv_final hR hlen hinv
  | @cons u u1 u2 e es hst _ ih =>
    intro hres τ hτ hdrop hu hinv htime
    have hres_tail : ∀ snap : Snap, .restore snap ∉ emitted CEv.emit es :=
      fun snap hmem => hres snap (by
        simp only [emitted, List.flatMap_cons, List.mem_append]
        exact Or.inr hmem)
    cases hst with
    | @act c' i ro l _ _ hst' hend hins hx =>
      cases ro with
      | none =>
        obtain ⟨hτl0, hrun, hdrop1⟩ := drop_cons (hdrop : run.drop τ = .tick c' _ _ :: .touch c' _ _ :: emitted CEv.emit es)
        obtain ⟨hτl, hrun1, hdrop'⟩ := drop_cons hdrop1
        refine ih hres_tail (τ + 1 + 1) hτl hdrop' ?_ ?_ ?_
        · show Step.apply u.ref (.tick c' (hw.dur i (u.uarch (hw.timingCell (u.ref.dom c'))) (ctlView (u.ctl c') i)) i.readsArrival) = _
          rw [after_succ _ run hτl, hrun1, after_succ _ run hτl0, hrun, hu]
          rfl
        · by_cases hcc : c' = c
          · subst hcc
            exact simInv_silent hR hτl hrun hrun1 hu hst' hend hins hx htime rfl (upd_self _ _ _) hinv
          · refine simInv_other2 (fun e' he' => ?_) (fun e' he' => ?_) (upd_other _ _ (fun h => hcc h.symm)) rfl hinv
            · rw [tick_at hτl0 hrun] at he'
              rw [← Option.some.inj he']
              exact not_mine hcc rfl
            · rw [touch_at hτl hrun1] at he'
              rw [← Option.some.inj he']
              exact not_mine hcc rfl
        · exact timeInv_set (u := ⟨u.ref, u.ctl, u.uarch, u.timeline ++ [(c', _, _)]⟩) hτl hrun1 rfl rfl rfl rfl
            (timeInv_tick (u := u) hτl0 hrun rfl rfl htime)
      | some r =>
        obtain ⟨hτl0, hrun, hdrop1⟩ :=
          drop_cons (hdrop : run.drop τ = r :: .tick c' _ _ :: .touch c' _ _ :: emitted CEv.emit es)
        obtain ⟨hτl1, hrun1, hdrop2⟩ := drop_cons hdrop1
        obtain ⟨hτl, hrun2, hdrop'⟩ := drop_cons hdrop2
        have hnt : r.isTime = false := by cases hx <;> rfl
        refine ih hres_tail (τ + 1 + 1 + 1) hτl hdrop' ?_ ?_ ?_
        · show Step.apply (Step.apply u.ref r) (.tick c' (hw.dur i (u.uarch (hw.timingCell (u.ref.dom c'))) (ctlView (u.ctl c') i)) i.readsArrival) = _
          rw [after_succ _ run hτl, hrun2, after_succ _ run hτl1, hrun1, after_succ _ run hτl0, hrun, hu]
          rfl
        · by_cases hcc : c' = c
          · subst hcc
            exact simInv_emit hR hτl hrun hrun1 hrun2 hu hst' hend hins hx
              htime rfl (upd_self _ _ _) hinv
          · have hrc : r.ctx = c' := (exec_ctx hx).1
            have hm0 : ∀ e', (readX dom dR run).event τ = some e' → ¬ Mine c e' := fun e' he' => by
              rw [readX_at hτl0 hrun] at he'
              have hf := allSteps_at hR.guar.faithful hτl0
              rw [hrun] at hf
              rw [← Option.some.inj he']
              exact not_mine (by rw [readStep_ctx hf, hrc]; exact hcc) (readStep_noCrash (exec_progStep hx))
            have hm1 : ∀ e', (readX dom dR run).event (τ + 1) = some e' → ¬ Mine c e' := fun e' he' => by
              rw [tick_at hτl1 hrun1] at he'
              rw [← Option.some.inj he']
              exact not_mine hcc rfl
            have hm2 : ∀ e', (readX dom dR run).event (τ + 1 + 1) = some e' → ¬ Mine c e' := fun e' he' => by
              rw [touch_at hτl hrun2] at he'
              rw [← Option.some.inj he']
              exact not_mine hcc rfl
            by_cases hp : ∃ c₀ shp, r = .preempt c₀ c shp
            · obtain ⟨c₀, shp, hp⟩ := hp
              subst hp
              refine simInv_preempted hm0 hm1 hm2 ?_ hinv
              show (if c = c then true else _) = true
              rw [if_pos rfl]
            refine simInv_other3 hm0 hm1 hm2
              (upd_other _ _ (fun h => hcc h.symm))
              (apply_ended_ne _ _ _ (by rw [hrc]; exact hcc) (exec_not_crash hx) (exec_not_crashWarm hx) (fun c₀ shp h => hp ⟨c₀, shp, h⟩)
                (exec_ne_restore hx)) hinv
        · exact timeInv_set (u := ⟨u.ref, u.ctl, u.uarch, u.timeline ++ [(c', _, _)]⟩) hτl hrun2 rfl rfl rfl rfl
            (timeInv_tick (u := u) hτl1 hrun1 rfl rfl (timeInv_untimed (u' := u) hτl0 hrun hnt rfl rfl htime))
    | @env r ctl' ho hnd =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = r :: emitted CEv.emit es)
      have hnt : r.isTime = false := by cases r <;> first | rfl | exact (ho : False).elim
      refine ih hres_tail (τ + 1) hτl hdrop' ?_ ?_ (timeInv_untimed hτl hrun hnt rfl rfl htime)
      · show Step.apply u.ref r = _
        rw [after_succ _ run hτl, hrun, hu]
      · have he : (readX dom dR run).event τ = some (readStep ((State.empty dom dR).after (run.take τ))
            (readRun (State.empty dom dR) [] (run.take τ)) r) := readX_at hτl hrun
        have hτs : τ < (readX dom dR run).size := by rw [readX_size]; exact hτl
        cases r with
        | recv c'' m =>
          by_cases hcc : c'' = c
          · subst hcc
            exact simInv_answer hτs he (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) _) rfl hinv
          · refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c) rfl hinv
            rw [he] at he'
            rw [← Option.some.inj he']
            exact not_mine hcc rfl
        | access o cap ev a dur =>
          obtain ⟨hout, _, _, hctxo, _⟩ := ho
          have hoc : o ≠ c := fun h => by rw [h, hc] at hout; cases hout
          refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          refine not_mine ?_ rfl
          show ev.ctx ≠ c
          rw [hctxo]
          exact hoc
        | alloc o base size label kind purpose dur layout exec shp =>
          have hout := ho.1
          have hoc : o ≠ c := fun h => by rw [h, hc] at hout; cases hout
          refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine hoc rfl
        | allocFresh o base size label kind purpose dur layout exec shp content =>
          have hout := ho.1
          have hoc : o ≠ c := fun h => by rw [h, hc] at hout; cases hout
          refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine hoc rfl
        | grant o d cap a =>
          have hout := ho.1
          have hoc : o ≠ c := fun h => by rw [h, hc] at hout; cases hout
          refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine hoc rfl
        | share o d cap =>
          have hout := ho.1
          have hoc : o ≠ c := fun h => by rw [h, hc] at hout; cases hout
          refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine hoc rfl
        | crash =>
          obtain ⟨t', hr, hrel⟩ := ctlRel_restart (readRun (State.empty dom dR) [] run) code c (τ + 1)
            ctl' (hnd.1 (Or.inl rfl))
          exact simInv_crash (u := u) hR.wf.domain hτs he hr hrel rfl hinv
        | crashWarm =>
          obtain ⟨t', hr, hrel⟩ := ctlRel_restart (readRun (State.empty dom dR) [] run) code c (τ + 1)
            ctl' (hnd.1 (Or.inr rfl))
          exact simInv_crashWarm (u := u) hR.wf.domain hτs he hr hrel rfl hinv
        | fault l v =>
          refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine_hw rfl rfl
        | writeBack l =>
          refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine_hw rfl rfl
        | preempt o c' =>
          have hout := ho.1
          have hoc : o ≠ c := fun h => by rw [h, hc] at hout; cases hout
          have hev : ∀ e, (readX dom dR run).event τ = some e → ¬ Mine c e := by
            intro e' he'
            rw [he] at he'
            rw [← Option.some.inj he']
            exact not_mine hoc rfl
          by_cases hc' : c' = c
          · subst hc'
            rcases hinv with ⟨t, hup, hown, _⟩ | ⟨he2, τs, t, dm, hlt, hup, hS⟩
            · exact Or.inl ⟨t, Upto.other hup hev, hown, Or.inr (Or.inr (upd_self _ _ _))⟩
            · exact Or.inr ⟨upd_self _ _ _, τs, t, dm, by omega, hup,
                { hS with rest := Stopped.other hS.rest hev }⟩
          · refine simInv_other (u := u) hev (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c) ?_ hinv
            exact upd_other _ _ (fun h => hc' h.symm)
        | devWrite o via ev =>
          obtain ⟨hout, _, _, _, hctxo, _⟩ := ho
          have hoc : o ≠ c := fun h => by rw [h, hc] at hout; cases hout
          refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          refine not_mine ?_ rfl
          show ev.ctx ≠ c
          rw [hctxo]
          exact hoc
        | drainDev l =>
          refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine_hw rfl rfl
        | flushDev o loc gen =>
          have hout : decl.outside o = true := ho
          have hoc : o ≠ c := fun h => by rw [h, hc] at hout; cases hout
          refine simInv_other (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine hoc rfl
        | resetDev d =>
          by_cases hd : d = c
          · subst hd
            have hτs : τ < (readX dom dR run).size := by rw [readX_size]; exact hτl
            exact simInv_resetDev (u := u) hR.wf.domain hτs he ((congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) d).trans (upd_self u.ctl d (Ctl.init code d))) rfl hinv
          · refine simInv_other (fun e' he' => ?_) ((congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c).trans (upd_other u.ctl (Ctl.init code d) (fun h => hd h.symm))) rfl hinv
            rw [he] at he'
            rw [← Option.some.inj he']
            exact not_mine hd rfl
        | undRead l =>
          refine simInv_other (u := u) (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine_hw rfl rfl
        | undWrite l v =>
          refine simInv_other (u := u) (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine_hw rfl rfl
        | undReg o pc r v cap npc => exact (ho : False).elim
        | copyOut l =>
          refine simInv_other (u := u) (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine_hw rfl rfl
        | physObs l =>
          refine simInv_other (u := u) (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine_hw rfl rfl
        | undRegRead o r' v =>
          refine simInv_other (u := u) (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine_hw rfl rfl
        | aliasPage virt phys size =>
          refine simInv_other (u := u) (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine_hw rfl rfl
        | physObsCF o pc nxt =>
          refine simInv_other (u := u) (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine_hw rfl rfl
        | hwFlip k v =>
          refine simInv_other (u := u) (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine_hw rfl rfl
        | fork snap =>
          refine simInv_other (u := u) (fun e' he' => ?_) (congrFun (hnd.2 (And.intro (fun h => nomatch h) (fun h => nomatch h))) c) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine_hw rfl rfl
        | _ => exact (ho : False).elim
    | @spec c' pc n w ds sc _ hout hst' hend' hfc hbound htr =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .spec c' pc n _ w sc ds :: emitted CEv.emit es)
      refine ih hres_tail (τ + 1) hτl hdrop' ?_ ?_ (timeInv_spec hτl hrun rfl rfl htime)
      · show (Step.spec c' pc n (hw.timingCell (u.ref.dom c')) w sc ds).apply u.ref = _
        rw [after_succ _ run hτl, hrun, hu]
      · by_cases hcc : c' = c
        · subst hcc
          exact simInv_spec hR hτl hrun hu hst' hend' rfl rfl hfc hbound htr htime hinv
        · refine simInv_other (fun e' he' => ?_) rfl rfl hinv
          rw [readX_at hτl hrun] at he'
          rw [← Option.some.inj he']
          exact not_mine hcc rfl
    | @noise cell w hn =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .noise cell w :: emitted CEv.emit es)
      refine ih hres_tail (τ + 1) hτl hdrop' ?_ ?_ (timeInv_set hτl hrun rfl rfl rfl rfl htime)
      · show u.ref = _
        rw [after_succ _ run hτl, hrun, hu]
        rfl
      · have he : (readX dom dR run).event τ = some (.noise cell w) := readX_at hτl hrun
        have hτs : τ < (readX dom dR run).size := by rw [readX_size]; exact hτl
        refine simInv_other (fun e' he' => ?_) rfl rfl hinv
        rw [he] at he'
        rw [← Option.some.inj he']
        exact not_mine_hw rfl rfl
    | @clockJump c d _ =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .clockJump c d :: emitted CEv.emit es)
      refine ih hres_tail (τ + 1) hτl hdrop' ?_ ?_ (timeInv_clockJump (u := u) (u' := ⟨u.ref, u.ctl, u.uarch, u.timeline ++ [(c, u.ref.dom c, d)]⟩) hτl hrun rfl rfl htime)
      · show u.ref = _
        rw [after_succ _ run hτl, hrun, hu]
        rfl
      · have he : (readX dom dR run).event τ = some (.clockJump c d) := readX_at hτl hrun
        have hτs : τ < (readX dom dR run).size := by rw [readX_size]; exact hτl
        refine simInv_other (fun e' he' => ?_) rfl rfl hinv
        rw [he] at he'
        rw [← Option.some.inj he']
        exact not_mine_hw rfl rfl
    | @glitch c' r v cap _ hcf _ _ hend' =>
      obtain ⟨hτl, hrun, hdrop'⟩ :=
        drop_cons (hdrop : run.drop τ = .glitch c' (u.ctl c').pc r v cap :: emitted CEv.emit es)
      refine ih hres_tail (τ + 1) hτl hdrop' ?_ ?_ (timeInv_untimed hτl hrun rfl rfl rfl htime)
      · show u.ref = _
        rw [after_succ _ run hτl, hrun, hu]
        rfl
      · have he : (readX dom dR run).event τ = some (.glitch c' (u.ctl c').pc r v (toHandle cap)) :=
          readX_at hτl hrun
        have hτs : τ < (readX dom dR run).size := by rw [readX_size]; exact hτl
        by_cases hcc : c' = c
        · subst hcc
          exact simInv_glitch (u := u) hcf rfl (upd_self u.ctl c' _) hend' hτs he hinv
        · refine simInv_other (fun e' he' => ?_) (upd_other _ _ (fun h => hcc h.symm)) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine hcc rfl
    | @glitchPc c' r v cap npc _ hcf _ _ hend' hn =>
      obtain ⟨hτl, hrun, hdrop'⟩ :=
        drop_cons (hdrop : run.drop τ = .glitchPc c' (u.ctl c').pc r v cap npc :: emitted CEv.emit es)
      refine ih hres_tail (τ + 1) hτl hdrop' ?_ ?_ (timeInv_untimed hτl hrun rfl rfl rfl htime)
      · show u.ref = _
        rw [after_succ _ run hτl, hrun, hu]
        rfl
      · have he : (readX dom dR run).event τ = some (.glitchPc c' (u.ctl c').pc r v (toHandle cap) npc) :=
          readX_at hτl hrun
        have hτs : τ < (readX dom dR run).size := by rw [readX_size]; exact hτl
        by_cases hcc : c' = c
        · subst hcc
          exact simInv_glitchPc (u := u) hcf rfl (upd_self u.ctl c' _) hend' hn hτs he hinv
        · refine simInv_other (fun e' he' => ?_) (upd_other _ _ (fun h => hcc h.symm)) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine hcc rfl
    | @undSet c' r v cap npc _ hnd _ hst' hend' _ _ =>
      obtain ⟨hτl, hrun, hdrop'⟩ :=
        drop_cons (hdrop : run.drop τ = .undReg c' (u.ctl c').pc r v cap npc :: emitted CEv.emit es)
      refine ih hres_tail (τ + 1) hτl hdrop' ?_ ?_ (timeInv_untimed hτl hrun rfl rfl rfl htime)
      · show u.ref = _
        rw [after_succ _ run hτl, hrun, hu]
        rfl
      · have he : (readX dom dR run).event τ =
            some (.undSet c' (u.ctl c').pc r v (toHandle cap) npc) :=
          readX_at hτl hrun
        have hτs : τ < (readX dom dR run).size := by rw [readX_size]; exact hτl
        by_cases hcc : c' = c
        · subst hcc
          exact simInv_undSet (u := u) hnd rfl (upd_self u.ctl c' _) hend' hτs he hinv
        · refine simInv_other (fun e' he' => ?_) (upd_other _ _ (fun h => hcc h.symm)) rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine hcc rfl
    | @undRegRead c' r v _ _ _ =>
      obtain ⟨hτl, hrun, hdrop'⟩ :=
        drop_cons (hdrop : run.drop τ = .undRegRead c' r v :: emitted CEv.emit es)
      refine ih hres_tail (τ + 1) hτl hdrop' ?_ ?_ (timeInv_untimed hτl hrun rfl rfl rfl htime)
      · show u.ref = _
        rw [after_succ _ run hτl, hrun, hu]
        rfl
      · have he : (readX dom dR run).event τ = some (.undRegRead c' r v) := readX_at hτl hrun
        have hτs : τ < (readX dom dR run).size := by rw [readX_size]; exact hτl
        refine simInv_other (fun e' he' => ?_) rfl rfl hinv
        rw [he] at he'
        rw [← Option.some.inj he']
        exact not_mine_hw rfl rfl
    | @physObsCF c' pc nxt _ _ _ =>
      obtain ⟨hτl, hrun, hdrop'⟩ :=
        drop_cons (hdrop : run.drop τ = .physObsCF c' pc nxt :: emitted CEv.emit es)
      refine ih hres_tail (τ + 1) hτl hdrop' ?_ ?_ (timeInv_untimed hτl hrun rfl rfl rfl htime)
      · show u.ref = _
        rw [after_succ _ run hτl, hrun, hu]
        rfl
      · have he : (readX dom dR run).event τ = some (.physObsCF c' pc nxt) := readX_at hτl hrun
        have hτs : τ < (readX dom dR run).size := by rw [readX_size]; exact hτl
        refine simInv_other (fun e' he' => ?_) rfl rfl hinv
        rw [he] at he'
        rw [← Option.some.inj he']
        exact not_mine_hw rfl rfl
    | @restore snap _ =>
      exfalso
      apply hres snap
      simp only [emitted, List.flatMap_cons, CEv.emit]
      exact List.mem_append_left _ List.mem_cons_self

end Gabbro.Core.AB
