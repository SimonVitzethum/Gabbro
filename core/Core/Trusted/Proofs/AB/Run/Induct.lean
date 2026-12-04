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
  | _ => rfl

/-- Every context of the program follows its code in B through its events of the reading. -/
theorem sim_run {decl : Decl} {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom run) (c : Ctx) (hc : decl.outside c = false) :
    ∀ (u : CSys) (es : List (Option CEv)) (u_end : CSys), ReachesBy (CStep code decl hw) u es u_end →
      ∀ τ, τ ≤ run.length → run.drop τ = emitted CEv.emit es → u.ref = (State.empty dom).after (run.take τ) →
      SimInv code hw dom run c τ u →
      Thread (readX dom run) code hw.dur hw.hash hw.cpuFaults c (TCtl.init code c) (evsFrom (readX dom run) c 0) := by
  intro u es u_end hreach
  induction hreach with
  | refl u =>
    intro τ _ hdrop _ hinv
    have hlen : run.length ≤ τ := by
      have := congrArg List.length hdrop
      rw [List.length_drop] at this
      have h0 : (emitted CEv.emit ([] : List (Option CEv))).length = 0 := rfl
      omega
    exact simInv_final hR hlen hinv
  | @cons u u1 u2 e es hst _ ih =>
    intro τ hτ hdrop hu hinv
    cases hst with
    | @act c' i ro l _ _ hst' hend hins hx =>
      cases ro with
      | none =>
        obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = .tick c' _ :: emitted CEv.emit es)
        refine ih (τ + 1) hτl hdrop' ?_ ?_
        · show Step.apply u.ref (.tick c' _) = _
          rw [after_succ _ run hτl, hrun, hu]
        · by_cases hcc : c' = c
          · subst hcc
            exact simInv_silent hR hτl hrun hu hend hins hx rfl (upd_self _ _ _) hinv
          · refine simInv_other (fun e' he' => ?_) (upd_other _ _ (fun h => hcc h.symm)) rfl hinv
            rw [tick_at hτl hrun] at he'
            rw [← Option.some.inj he']
            exact not_mine hcc rfl
      | some r =>
        obtain ⟨hτl, hrun, hdrop1⟩ := drop_cons (hdrop : run.drop τ = r :: .tick c' _ :: emitted CEv.emit es)
        obtain ⟨hτl1, hrun1, hdrop'⟩ := drop_cons hdrop1
        refine ih (τ + 1 + 1) hτl1 hdrop' ?_ ?_
        · show Step.apply (Step.apply u.ref r) (.tick c' _) = _
          rw [after_succ _ run hτl1, hrun1, after_succ _ run hτl, hrun, hu]
        · by_cases hcc : c' = c
          · subst hcc
            exact simInv_emit hR hτl1 hrun hrun1 hu hst' hend hins hx rfl (upd_self _ _ _) hinv
          · have hrc : r.ctx = c' := (exec_ctx hx).1
            refine simInv_other2 (fun e' he' => ?_) (fun e' he' => ?_) (upd_other _ _ (fun h => hcc h.symm))
              (apply_ended_ne _ _ _ (by rw [hrc]; exact hcc)) hinv
            · have he : (readX dom run).event τ = some (readStep ((State.empty dom).after (run.take τ))
                  (readRun (State.empty dom) [] (run.take τ)) r) := by
                show (readRun (State.empty dom) [] run)[τ]? = _
                rw [readRun_get _ run τ hτl, hrun]
              rw [he] at he'
              have hf := allSteps_at hR.guar.faithful hτl
              rw [hrun] at hf
              rw [← Option.some.inj he']
              exact not_mine (by rw [readStep_ctx hf, hrc]; exact hcc) (readStep_noCrash (exec_progStep hx))
            · rw [tick_at hτl1 hrun1] at he'
              rw [← Option.some.inj he']
              exact not_mine hcc rfl
    | @env r _ ho =>
      obtain ⟨hτl, hrun, hdrop'⟩ := drop_cons (hdrop : run.drop τ = r :: emitted CEv.emit es)
      refine ih (τ + 1) hτl hdrop' ?_ ?_
      · show Step.apply u.ref r = _
        rw [after_succ _ run hτl, hrun, hu]
      · have he : (readX dom run).event τ = some (readStep ((State.empty dom).after (run.take τ))
            (readRun (State.empty dom) [] (run.take τ)) r) := by
          show (readRun (State.empty dom) [] run)[τ]? = _
          rw [readRun_get _ run τ hτl, hrun]
        have hτs : τ < (readX dom run).size := by rw [readX_size]; exact hτl
        cases r with
        | recv c'' m =>
          by_cases hcc : c'' = c
          · subst hcc
            exact simInv_answer hτs he rfl rfl hinv
          · refine simInv_other (fun e' he' => ?_) rfl rfl hinv
            rw [he] at he'
            rw [← Option.some.inj he']
            exact not_mine hcc rfl
        | access o cap ev a dur =>
          obtain ⟨hout, _, hctxo, _⟩ := ho
          have hoc : o ≠ c := fun h => by rw [h, hc] at hout; cases hout
          refine simInv_other (fun e' he' => ?_) rfl rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          refine not_mine ?_ rfl
          show ev.ctx ≠ c
          rw [hctxo]
          exact hoc
        | alloc o base size label kind purpose dur layout exec =>
          have hout := ho.1
          have hoc : o ≠ c := fun h => by rw [h, hc] at hout; cases hout
          refine simInv_other (fun e' he' => ?_) rfl rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine hoc rfl
        | grant o d cap a =>
          have hout := ho.1
          have hoc : o ≠ c := fun h => by rw [h, hc] at hout; cases hout
          refine simInv_other (fun e' he' => ?_) rfl rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine hoc rfl
        | share o d cap =>
          have hout := ho.1
          have hoc : o ≠ c := fun h => by rw [h, hc] at hout; cases hout
          refine simInv_other (fun e' he' => ?_) rfl rfl hinv
          rw [he] at he'
          rw [← Option.some.inj he']
          exact not_mine hoc rfl
        | crash => exact simInv_crash (u := u) hτs he rfl rfl hinv
        | fault l v =>
          by_cases hcc : (0 : Ctx) = c
          · exact simInv_fault hτs he hcc rfl rfl hinv
          · refine simInv_other (fun e' he' => ?_) rfl rfl hinv
            rw [he] at he'
            rw [← Option.some.inj he']
            exact not_mine hcc rfl
        | _ => exact (ho : False).elim
    | spec _ _ _ _ _ =>
      exact ih τ hτ hdrop hu (simInv_same (u := u) rfl rfl hinv)
    | noise _ _ =>
      exact ih τ hτ hdrop hu (simInv_same (u := u) rfl rfl hinv)
    | @glitch c' r v cap _ hcf _ _ _ =>
      refine ih τ hτ hdrop hu ?_
      by_cases hcc : c' = c
      · subst hcc
        exact simInv_glitch (u := u) hcf rfl (upd_self u.ctl c' _) hinv
      · exact simInv_same (u := u) rfl (upd_other _ _ (fun h => hcc h.symm)) hinv

end Gabbro.Core.AB
