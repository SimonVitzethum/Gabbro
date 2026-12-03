module

public import Core.Trusted.Proofs.AB.Run.Sim

/-
  The simulation state of a context is kept by every step of the code run: a silent step of the context, a
  step of it that records a step or stops it, an answer to it, and every other step. So at the end of the run
  B's thread of every context of the program exists (`sim_run`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem simInv_silent {decl : Decl} {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom run) {c : Ctx} {τ : Nat} {u u' : CSys} {i : Instr} {d : Nat} {l : Ctl}
    (hτ : τ ≤ run.length) (hu : u.ref = (State.empty dom).after (run.take τ))
    (hend : u.ref.ended c = false) (hins : code.instr (u.ctl c).pc = some i)
    (hx : Exec hw u.ref c (u.ctl c) d i none l) (href : u'.ref = u.ref) (hctl : u'.ctl c = l)
    (h : SimInv code hw dom run c τ u) : SimInv code hw dom run c τ u' := by
  rcases h with ⟨t, hup, ⟨_, hrel⟩ | hdone⟩ | ⟨he, _⟩
  · cases hev : evsFrom (readX dom run) c τ with
    | nil => exact Or.inl ⟨t, hup, Or.inr hev⟩
    | cons p rest =>
      have hend' : ((State.empty dom).after (run.take τ)).ended c = false := by rw [← hu]; exact hend
      rw [hu] at hx
      obtain ⟨t', hs, hrel'⟩ := sim_silent hx hrel (takeFacts_of hR hτ hev) (pick_holds hR hτ hev hend')
      refine Or.inl ⟨t', Upto.silent hup (by rw [← hrel.pc]; exact hins) (by rw [hev]; exact hs), Or.inl ⟨?_, ?_⟩⟩
      · rw [href]
        exact hend
      · rw [hctl]
        exact hrel'
  · exact Or.inl ⟨t, hup, Or.inr hdone⟩
  · rw [hend] at he
    cases he

theorem touchAddr_rel {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (hrel : CtlRel evs c τ l t)
    (i : Instr) : touchAddr l i = t.touchAddr i := by
  cases i <;> simp only [touchAddr, TCtl.touchAddr, Ctl.addr] <;> rw [← hrel.cap, ← hrel.reg] <;> rfl

theorem simInv_emit {decl : Decl} {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom run) {c : Ctx} {τ : Nat} {u u' : CSys} {i : Instr} {r : Step} {l : Ctl} {w : Nat}
    (hτl : τ < run.length) (hrun : run[τ] = r) (hu : u.ref = (State.empty dom).after (run.take τ))
    (hst : u.ref.started c = true) (hend : u.ref.ended c = false) (hins : code.instr (u.ctl c).pc = some i)
    (hx : Exec hw u.ref c (u.ctl c) (hw.dur i w (ctlView (u.ctl c) i)) i (some r) l)
    (href : u'.ref = Step.apply u.ref r) (hctl : u'.ctl c = l) (h : SimInv code hw dom run c τ u) :
    SimInv code hw dom run c (τ + 1) u' := by
  rw [hu] at hx hst href
  have he : (readRun (State.empty dom) [] run)[τ]? =
      some (readStep ((State.empty dom).after (run.take τ)) (readRun (State.empty dom) [] (run.take τ)) r) := by
    rw [readRun_get _ run τ hτl, hrun]
  have hctx : (readStep ((State.empty dom).after (run.take τ)) (readRun (State.empty dom) [] (run.take τ)) r).ctx
      = c := by
    have hf := allSteps_at hR.guar.faithful hτl
    rw [hrun] at hf
    rw [readStep_ctx hf]
    exact (exec_ctx hx).1
  have hτs : τ < (readX dom run).size := by rw [readX_size]; exact hτl
  rcases h with ⟨t, hup, ⟨_, hrel⟩ | hdone⟩ | ⟨he', _⟩
  · by_cases hstop : i = .stop
    · subst hstop
      cases hx
      refine Or.inr ⟨?_, τ, t, Nat.lt_succ_self τ, hup, by rw [← hrel.pc]; exact hins, he, Stopped.refl⟩
      rw [href]
      show (if c = c then true else _) = true
      rw [if_pos rfl]
    · have hms := allSteps_at hR.guar.memorySafe hτl
      rw [hrun] at hms
      obtain ⟨t', hem, hrel'⟩ := sim_emit hx rfl hstop hrel (emitCtx_of hR hτl he hctx hst) he hms
      have hv : (fun ins => hw.dur ins w (ctlView (u.ctl c) ins)) =
          fun ins => hw.dur ins w ⟨t.pc, t.reg, t.touchAddr ins⟩ := by
        funext ins
        show hw.dur ins w ⟨(u.ctl c).pc, (u.ctl c).reg, touchAddr (u.ctl c) ins⟩ = _
        rw [touchAddr_rel hrel ins, hrel.pc, hrel.reg]
      rw [hv] at hem
      refine Or.inl ⟨t', Upto.emit w hup (by rw [← hrel.pc]; exact hins) hem hτs he hctx, Or.inl ⟨?_, ?_⟩⟩
      · rw [href, apply_ended_noend _ _ (exec_not_endCtx hx hstop), ← hu]
        exact hend
      · rw [hctl]
        exact hrel'
  · rw [evsFrom_mine (c := c) hτs he hctx] at hdone
    cases hdone
  · rw [hend] at he'
    cases he'

end Gabbro.Core.AB
