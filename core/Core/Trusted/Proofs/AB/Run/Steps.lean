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

theorem touchAddr_rel {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (hrel : CtlRel evs c τ l t)
    (i : Instr) : touchAddr l i = t.touchAddr i := by
  cases i <;> simp only [touchAddr, TCtl.touchAddr, Ctl.addr] <;> rw [← hrel.cap, ← hrel.reg] <;> rfl

/-- The duration of an instruction is the same seen from A's control and from B's agreeing control. -/
theorem dur_rel {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (hrel : CtlRel evs c τ l t) (hw : Hw)
    (w : Nat) (ins : Instr) : hw.dur ins w ⟨t.pc, t.reg, t.touchAddr ins⟩ = hw.dur ins w (ctlView l ins) := by
  show _ = hw.dur ins w ⟨l.pc, l.reg, touchAddr l ins⟩
  rw [touchAddr_rel hrel ins, hrel.pc, hrel.reg]

/-- The tick of context `c` at `τ` in the reading. -/
theorem tick_at {dom : Ctx → Domain} {run : Run} {τ : Nat} {c : Ctx} {d : Nat} (hτl : τ < run.length)
    (hrun : run[τ] = .tick c d) : (readX dom run).event τ = some (.tick c d) := by
  show (readRun (State.empty dom) [] run)[τ]? = _
  rw [readRun_get _ run τ hτl, hrun]
  rfl

theorem simInv_silent {decl : Decl} {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom run) {c : Ctx} {τ : Nat} {u u' : CSys} {i : Instr} {l : Ctl} {w : Nat}
    (hτl : τ < run.length) (hrun : run[τ] = .tick c (hw.dur i w (ctlView (u.ctl c) i)))
    (hu : u.ref = (State.empty dom).after (run.take τ))
    (hend : u.ref.ended c = false) (hins : code.instr (u.ctl c).pc = some i)
    (hx : Exec hw u.ref c (u.ctl c) (hw.dur i w (ctlView (u.ctl c) i)) i none l)
    (hendu : u'.ref.ended c = u.ref.ended c) (hctl : u'.ctl c = l)
    (h : SimInv code hw dom run c τ u) : SimInv code hw dom run c (τ + 1) u' := by
  have he := tick_at (dom := dom) hτl hrun
  have hτs : τ < (readX dom run).size := by rw [readX_size]; exact hτl
  have hev := evsFrom_mine (c := c) hτs he rfl
  rcases h with ⟨t, hup, hown, ⟨_, hrel⟩ | hdone⟩ | ⟨he', _⟩
  · rw [hu] at hx
    obtain ⟨t', hs, hrel'⟩ := sim_silent hx hrel (takeFacts_of hR (Nat.le_of_lt hτl) hev)
      (heldList_read dom dom run c (Nat.le_of_lt hτl))
    have hup1 := Upto.silent w hup hown (by rw [← hrel.pc]; exact hins) (by rw [hev]; exact hs)
    have hup2 := Upto.tick hup1 (by show some _ = some _; rw [dur_rel hrel]) hτs he
    refine Or.inl ⟨_, hup2, rfl, Or.inl ⟨by rw [hendu]; exact hend, ?_⟩⟩
    rw [hctl]
    refine CtlRel.owed_irrel (hrel'.mono (Nat.le_succ τ) fun k h1 h2 hk => ?_) none
    have hkτ : k = τ := by omega
    subst hkτ
    have he2 : (readRun (State.empty dom) [] run)[k]? = some (.tick c _) := he
    rw [he2] at hk
    cases hk
  · rw [hev] at hdone
    cases hdone
  · rw [hend] at he'
    cases he'

theorem simInv_emit {decl : Decl} {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom run) {c : Ctx} {τ : Nat} {u u' : CSys} {i : Instr} {r : Step} {l : Ctl} {w : Nat}
    (hτl : τ + 1 < run.length) (hrun : run[τ] = r)
    (hrun1 : run[τ + 1] = .tick c (hw.dur i w (ctlView (u.ctl c) i)))
    (hu : u.ref = (State.empty dom).after (run.take τ))
    (hst : u.ref.started c = true) (hend : u.ref.ended c = false) (hins : code.instr (u.ctl c).pc = some i)
    (hx : Exec hw u.ref c (u.ctl c) (hw.dur i w (ctlView (u.ctl c) i)) i (some r) l)
    (hendu : u'.ref.ended c = (Step.apply u.ref r).ended c) (hctl : u'.ctl c = l)
    (h : SimInv code hw dom run c τ u) :
    SimInv code hw dom run c (τ + 1 + 1) u' := by
  have hτl0 : τ < run.length := by omega
  rw [hu] at hx hst hendu
  have he : (readRun (State.empty dom) [] run)[τ]? =
      some (readStep ((State.empty dom).after (run.take τ)) (readRun (State.empty dom) [] (run.take τ)) r) := by
    rw [readRun_get _ run τ hτl0, hrun]
  have hctx : (readStep ((State.empty dom).after (run.take τ)) (readRun (State.empty dom) [] (run.take τ)) r).ctx
      = c := by
    have hf := allSteps_at hR.guar.faithful hτl0
    rw [hrun] at hf
    rw [readStep_ctx hf]
    exact (exec_ctx hx).1
  have hτs : τ < (readX dom run).size := by rw [readX_size]; exact hτl0
  have hτs1 : τ + 1 < (readX dom run).size := by rw [readX_size]; exact hτl
  have htk := tick_at (dom := dom) hτl hrun1
  rcases h with ⟨t, hup, hown, ⟨_, hrel⟩ | hdone⟩ | ⟨he', _⟩
  · by_cases hstop : i = .stop
    · subst hstop
      cases hx
      refine Or.inr ⟨?_, τ, t, w, by omega, hup, hown, by rw [← hrel.pc]; exact hins, he,
        by rw [dur_rel hrel]; exact htk, Stopped.refl⟩
      rw [hendu]
      show (if c = c then true else _) = true
      rw [if_pos rfl]
    · have hms := allSteps_at hR.guar.memorySafe hτl0
      rw [hrun] at hms
      obtain ⟨t', hem, hrel'⟩ := sim_emit hx rfl hstop hrel (emitCtx_of hR hτl0 he hctx hst) he hms
      have hv : (fun ins => hw.dur ins w (ctlView (u.ctl c) ins)) =
          fun ins => hw.dur ins w ⟨t.pc, t.reg, t.touchAddr ins⟩ := by
        funext ins
        rw [dur_rel hrel]
      rw [hv] at hem
      have hup1 := Upto.emit w hup hown (by rw [← hrel.pc]; exact hins) hem hτs he hctx
      have hup2 := Upto.tick hup1 (by show some _ = some _; rw [dur_rel hrel]) hτs1 htk
      refine Or.inl ⟨_, hup2, rfl, Or.inl ⟨?_, ?_⟩⟩
      · rw [hendu, apply_ended_noend _ _ (exec_not_endCtx hx hstop), ← hu]
        exact hend
      · rw [hctl]
        refine CtlRel.owed_irrel (hrel'.mono (Nat.le_succ (τ + 1)) fun k h1 h2 hk => ?_) none
        have hkτ : k = τ + 1 := by omega
        subst hkτ
        have he2 : (readRun (State.empty dom) [] run)[τ + 1]? = some (.tick c _) := htk
        rw [he2] at hk
        cases hk
  · rw [evsFrom_mine (c := c) hτs he hctx] at hdone
    cases hdone
  · rw [hend] at he'
    cases he'

end Gabbro.Core.AB
