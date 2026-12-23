module

public import Core.Trusted.Proofs.AB.Run.Spec
public import Core.Trusted.Proofs.AB.Run.SpecPatched
public import Core.Trusted.Proofs.AB.Run.SpecRun

/-
  The simulation state of a context is kept by every step of the code run: a silent step of the context, a
  step of it that records a step or stops it, an answer to it, and every other step. So at the end of the run
  B's thread of every context of the program exists (`sim_run`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat} {t₀ : Ctx → TCtl}

/-- The duration of an instruction is the same seen from A's control and from B's agreeing control. -/
theorem dur_rel {s : State} {x : Execution} {n : Nat} (hS : SizeRel s x n) {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (hrel : CtlRel evs c τ l t) (hw : Hw)
    (w : Nat) (ins : Instr) : hw.dur ins w (t.view x n ins) = hw.dur ins w (ctlView s l ins) := by
  show _ = hw.dur ins w ⟨l.pc, l.reg, touchAddr l ins, cellBases s l ins⟩
  rw [touchAddr_rel hrel ins, cellBases_rel hS hrel ins, hrel.pc, hrel.reg]
  rfl

/-- The tick of context `c` at `τ` in the reading. -/
theorem tick_at {dom : Ctx → Domain} {run : Run} {τ : Nat} {c : Ctx} {d : Nat} {rd : Bool} (hτl : τ < run.length)
    (hrun : run[τ] = .tick c d rd) : (readX dom dR ua run).event τ = some (.tick c d rd) := by
  show (readRun (State.empty dom dR) [] run)[τ]? = _
  rw [readRun_get _ run τ hτl, hrun]
  rfl

/-- The touch of context `c` at `τ` in the reading. -/
theorem touch_at {dom : Ctx → Domain} {run : Run} {τ : Nat} {c : Ctx} {cl w : Nat} (hτl : τ < run.length)
    (hrun : run[τ] = .touch c cl w) : (readX dom dR ua run).event τ = some (.touch c cl w) := by
  show (readRun (State.empty dom dR) [] run)[τ]? = _
  rw [readRun_get _ run τ hτl, hrun]
  rfl

/-- The domain of context `c` at an event of it is A's. -/
theorem domainAt_run {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {c : Ctx} {τ : Nat} {e : Ev} {u : CSys} (hu : u.ref = (State.empty dom dR).after (run.take τ))
    (he : (readX dom dR ua run).event τ = some e) (hctx : e.ctx = c) (hhw : e.ofHw = false)
    (hst : u.ref.started c = true) : (readX dom dR ua run).DomainAt c τ (u.ref.dom c) := by
  rw [hu] at hst ⊢
  exact domainAt_of hR.origin hR.guar.confinement hR.guar.outsideCleared (hR.guar.faithful hR.coh) (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) he hctx hhw hst

/-- Every tick of the reading lies in the domain A charges it to. -/
theorem tickDom_domainAt {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    (k : Nat) (c' : Ctx) (d : Nat) (rd : Bool) (he : (readX dom dR ua run).event k = some (.tick c' d rd)) :
    (readX dom dR ua run).DomainAt c' k (tickDom dom dR run k) := by
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  have hget : run[k]? = some run[k] := List.getElem?_eq_getElem hk
  have ho := allSteps_at hR.origin hk
  cases hr : run[k] with
  | tick a b _rd =>
    rw [hr] at hstep ho
    cases hstep
    have hst : ((State.empty dom dR).after (run.take k)).started c' = true := by
      rcases ho with ⟨c0, hs, _, _, hc, _⟩ | ho | ⟨_, hTb, _⟩
      · have : c' = c0 := hc
        rw [this]
        exact hs
      · exact ho.elim
      · exact (hTb c' rfl).1
    have htd : tickDom dom dR run k = ((State.empty dom dR).after (run.take k)).dom c' := by
      unfold tickDom
      rw [hget, hr]
    rw [htd]
    exact domainAt_of hR.origin hR.guar.confinement hR.guar.outsideCleared (hR.guar.faithful hR.coh) (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) he rfl rfl hst
  | _ => rw [hr] at hstep; cases hstep

/-- Every transient run of the reading lies in the domain A charges it to. -/
theorem specDom_domainAt {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    (k : Nat) (c' : Ctx) (pc n cell w ds : Nat) (sc : List TChoice)
    (he : (readX dom dR ua run).event k = some (.spec c' pc n cell w sc ds)) :
    (readX dom dR ua run).DomainAt c' k (tickDom dom dR run k) := by
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  have hget : run[k]? = some run[k] := List.getElem?_eq_getElem hk
  have ho := allSteps_at hR.origin hk
  cases hr : run[k] with
  | spec a b e f g h i =>
    rw [hr] at hstep ho
    cases hstep
    have hst : ((State.empty dom dR).after (run.take k)).started c' = true := by
      rcases ho with ⟨c0, hs, _, _, hc, _⟩ | ho | ⟨_, hTb, _⟩
      · have : c' = c0 := hc
        rw [this]
        exact hs
      · exact ho.elim
      · exact (hTb c' rfl).1
    have htd : tickDom dom dR run k = ((State.empty dom dR).after (run.take k)).dom c' := by
      unfold tickDom
      rw [hget, hr]
    rw [htd]
    exact domainAt_of hR.origin hR.guar.confinement hR.guar.outsideCleared (hR.guar.faithful hR.coh) (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) he rfl rfl hst
  | _ => rw [hr] at hstep; cases hstep

theorem simInv_silent {decl : Decl} {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) {c : Ctx} {τ : Nat} {u u' : CSys} {i : Instr} {l : Ctl}
    (hτl : τ + 1 < run.length)
    (hrun : run[τ] = .tick c (hw.dur i (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) i)) i.readsArrival)
    (hrun1 : run[τ + 1] = .touch c (hw.timingCell (u.ref.dom c))
      (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) i (touchOf u.ref (u.ctl c) l i)))
    (hu : u.ref = (State.empty dom dR).after (run.take τ)) (hst : u.ref.started c = true)
    (hend : u.ref.ended c = false) (hins : code.instr (u.ctl c).pc = some i)
    (hx : Exec hw u.ref c ((u.ctl c).atJoin code) (hw.dur i (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) i)) u.wallTimeline i none l)
    (htime : TimeInv dom dR ua run τ u)
    (hendu : u'.ref.ended c = u.ref.ended c) (hctl : u'.ctl c = l)
    (h : SimInv code hw dom dR ua t₀ run c τ u) : SimInv code hw dom dR ua t₀ run c (τ + 1 + 1) u' := by
  have hτl0 : τ < run.length := by omega
  have hS : SizeRel u.ref (readX dom dR ua run) τ := by rw [hu]; exact sizeRel_run hR (Nat.le_of_lt hτl0)
  have he := tick_at (ua := ua) (dR := dR) (dom := dom) hτl0 hrun
  have he1 := touch_at (ua := ua) (dR := dR) (dom := dom) hτl hrun1
  have hτs : τ < (readX dom dR ua run).size := by rw [readX_size]; exact hτl0
  have hτs1 : τ + 1 < (readX dom dR ua run).size := by rw [readX_size]; exact hτl
  have hev := evsFrom_mine (c := c) hτs he rfl rfl
  have hdm := domainAt_run hR hu he rfl rfl hst
  rcases h with ⟨t, hup, hown, hrel⟩ | ⟨he', _⟩
  · have hx' := hx
    rw [hu] at hx'
    obtain ⟨t', hs, hrel'⟩ := sim_silent hx' (hrel.atJoin code) (takeFacts_of hR (Nat.le_of_lt hτl0) hev rfl)
      (heldList_read dom dom run c (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (Nat.le_of_lt hτl0)) (shapeLab_after_take (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) τ (Nat.le_of_lt hτl0))
      (fun _ h => nomatch he.symm.trans h)
    have hup1 := Upto.silent (u.ref.dom c) (u.uarch (hw.timingCell (u.ref.dom c))) hup hown
      (by rw [← hrel.pc]; exact hins) (by rw [hev]; exact hs) (by rw [hev]; exact hdm)
      (by rw [hev]; exact htime.1 _)
    have hup2 := Upto.tick hup1 rfl rfl hτs (by
      rw [he]
      show some (Ev.tick c _ _) = some (Ev.tick c (hw.dur i (u.uarch (hw.timingCell (u.ref.dom c))) (t.view (readX dom dR ua run) τ i)) i.readsArrival)
      rw [dur_rel hS hrel])
    have hw1 : (readX dom dR ua run).uarchAt (τ + 1) (hw.timingCell (u.ref.dom c)) = u.uarch (hw.timingCell (u.ref.dom c)) := by
      rw [uarchAt_succ_none he rfl]
      exact htime.1 _
    have hup3 := Upto.touch hup2 rfl rfl hτs1 (by
      rw [he1]
      show some (Ev.touch c _ _) = some (Ev.touch c (hw.timingCell (u.ref.dom c))
        (hw.touch ((readX dom dR ua run).uarchAt (τ + 1) (hw.timingCell (u.ref.dom c))) i (t.touchOf (readX dom dR ua run) τ t' i)))
      rw [hw1, touchOf_rel hS hrel hrel' i])
    refine Or.inl ⟨_, hup3, rfl, ?_⟩
    rw [hctl]
    refine CtlRel.owed_irrel (hrel'.mono (show τ ≤ τ + 1 + 1 from by omega) fun k h1 h2 hk => ?_) none
    have he2 : (readRun (State.empty dom dR) [] run)[τ]? = some (.tick c _ _) := he
    have he3 : (readRun (State.empty dom dR) [] run)[τ + 1]? = some (.touch c _ _) := he1
    rcases Nat.lt_or_ge k (τ + 1) with hk1 | hk1
    · have hkτ : k = τ := by omega
      subst hkτ
      rw [he2] at hk
      cases hk
    · have hkτ : k = τ + 1 := by omega
      subst hkτ
      rw [he3] at hk
      cases hk
  · rw [hend] at he'
    cases he'

theorem simInv_emit {decl : Decl} {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) {c : Ctx} {τ : Nat} {u u' : CSys} {i : Instr} {r : Step} {l : Ctl}
    (hτl : τ + 1 + 1 < run.length) (hrun : run[τ] = r)
    (hrun1 : run[τ + 1] = .tick c (hw.dur i (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) i)) i.readsArrival)
    (hrun2 : run[τ + 1 + 1] = .touch c (hw.timingCell (u.ref.dom c))
      (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) i (touchOf u.ref (u.ctl c) l i)))
    (hu : u.ref = (State.empty dom dR).after (run.take τ))
    (hst : u.ref.started c = true) (hend : u.ref.ended c = false) (hins : code.instr (u.ctl c).pc = some i)
    (hx : Exec hw u.ref c ((u.ctl c).atJoin code) (hw.dur i (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) i)) u.wallTimeline i (some r) l)
    (htime : TimeInv dom dR ua run τ u)
    (hendu : u'.ref.ended c = (Step.apply u.ref r).ended c) (hctl : u'.ctl c = l)
    (h : SimInv code hw dom dR ua t₀ run c τ u) :
    SimInv code hw dom dR ua t₀ run c (τ + 1 + 1 + 1) u' := by
  have hτl0 : τ < run.length := by omega
  have hS : SizeRel u.ref (readX dom dR ua run) τ := by rw [hu]; exact sizeRel_run hR (Nat.le_of_lt hτl0)
  have hτl1 : τ + 1 < run.length := by omega
  have he : (readRun (State.empty dom dR) [] run)[τ]? =
      some (readStep ((State.empty dom dR).after (run.take τ)) (readRun (State.empty dom dR) [] (run.take τ)) r) := by
    rw [readRun_get _ run τ hτl0, hrun]
  have hctx : (readStep ((State.empty dom dR).after (run.take τ)) (readRun (State.empty dom dR) [] (run.take τ)) r).ctx
      = c := by
    have hf := allSteps_at (hR.guar.faithful hR.coh) hτl0
    rw [hrun] at hf
    rw [readStep_ctx hf]
    exact (exec_ctx hx).1
  have hhw : (readStep ((State.empty dom dR).after (run.take τ)) (readRun (State.empty dom dR) [] (run.take τ)) r).ofHw
      = false := by
    rw [readStep_ofHw]
    cases hx <;> rfl
  have hτs : τ < (readX dom dR ua run).size := by rw [readX_size]; exact hτl0
  have hτs1 : τ + 1 < (readX dom dR ua run).size := by rw [readX_size]; exact hτl1
  have hτs2 : τ + 1 + 1 < (readX dom dR ua run).size := by rw [readX_size]; exact hτl
  have htk := tick_at (ua := ua) (dR := dR) (dom := dom) hτl1 hrun1
  have htc := touch_at (ua := ua) (dR := dR) (dom := dom) hτl hrun2
  have hdm := domainAt_run (ua := ua) hR hu he hctx hhw hst
  have hnt : r.isTime = false := by cases hx <;> rfl
  obtain ⟨hns, _⟩ := readStep_untimed (s := (State.empty dom dR).after (run.take τ))
    (evs := readRun (State.empty dom dR) [] (run.take τ)) hnt
  have hw1 : (readX dom dR ua run).uarchAt (τ + 1) (hw.timingCell (u.ref.dom c)) = u.uarch (hw.timingCell (u.ref.dom c)) := by
    rw [uarchAt_succ_none (x := readX dom dR ua run) he hns]
    exact htime.1 _
  have hw2 : (readX dom dR ua run).uarchAt (τ + 1 + 1) (hw.timingCell (u.ref.dom c)) =
      u.uarch (hw.timingCell (u.ref.dom c)) := by
    rw [uarchAt_succ_none htk rfl]
    exact hw1
  have hx' := hx
  rw [hu] at hx' hst hendu
  rcases h with ⟨t, hup, hown, hrel⟩ | ⟨he', _⟩
  · by_cases hstop : i = .stop
    · subst hstop
      cases hx'
      refine Or.inr ⟨?_, τ, t, u.ref.dom c, by omega, hup,
        ⟨hown, by rw [← hrel.pc]; exact hins, hdm,
          by show (readRun (State.empty dom dR) [] run)[τ]? = some (Ev.endCtx c (t.atJoin code.joinAt).ctlLab); rw [he]; exact congrArg some (congrArg (Ev.endCtx c) (by unfold Ctl.atJoin TCtl.atJoin Ctl.ctlLab TCtl.ctlLab; rw [hrel.ctl, hrel.pc])),
          by
            simp only [htk, htime.1]
            exact congrArg (fun d => some (Ev.tick c d false)) (dur_rel hS hrel hw _ .stop).symm,
          by rw [htc, hw2, touchOf_rel hS hrel (hrel.atJoin code).cleared .stop]; rfl, Stopped.refl⟩, by rw [hctl]; rfl, by rw [hctl]; rfl⟩
      rw [hendu]
      show (if c = c then true else _) = true
      rw [if_pos rfl]
    · have hms := allSteps_at hR.guar.memorySafe hτl0
      rw [hrun] at hms
      have hto := allSteps_at hR.guar.toctouFree hτl0
      rw [hrun] at hto
      have hch := allSteps_at hR.guar.cryptoHygienic.1 hτl0
      rw [hrun] at hch
      have hE := emitCtx_of (ua := ua) hR hτl0 he hctx hhw hst
      obtain ⟨t', hem, hrel'⟩ := sim_emit hx' rfl hstop (hrel.atJoin code) hE he hms hto hch htime.2
        (domainAtDet_readX_eq hR hE.dom)
        (fun k c' d _rd _ hek => domainAtDet_readX_eq hR (tickDom_domainAt hR k c' d _rd hek))
        (fun k c' pc n cell w ds sc _ hek => domainAtDet_readX_eq hR (specDom_domainAt hR k c' pc n cell w ds sc hek))
        (elapsed_read dom run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) τ (by omega) _)
      rw [← hu] at hem he hctx
      have hv : (fun ins => hw.dur ins (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) ins)) =
          fun ins => hw.dur ins (u.uarch (hw.timingCell (u.ref.dom c))) (t.view (readX dom dR ua run) τ ins) := by
        funext ins
        rw [dur_rel hS hrel]
      rw [hv] at hem
      have hup1 := Upto.emit (u.ref.dom c) (u.uarch (hw.timingCell (u.ref.dom c))) hup hown
        (by rw [← hrel.pc]; exact hins) hem hdm (htime.1 _) hτs he hctx
      have hup2 := Upto.tick hup1 rfl rfl hτs1 (by
        rw [htk]
        show some (Ev.tick c _ _) = some (Ev.tick c (hw.dur i (u.uarch (hw.timingCell (u.ref.dom c))) (t.view (readX dom dR ua run) τ i)) i.readsArrival)
        rw [dur_rel hS hrel])
      have hup3 := Upto.touch hup2 rfl rfl hτs2 (by
        rw [htc]
        show some (Ev.touch c _ _) = some (Ev.touch c (hw.timingCell (u.ref.dom c))
          (hw.touch ((readX dom dR ua run).uarchAt (τ + 1 + 1) (hw.timingCell (u.ref.dom c))) i (t.touchOf (readX dom dR ua run) τ t' i)))
        rw [hw2, touchOf_rel hS hrel hrel' i])
      refine Or.inl ⟨_, hup3, rfl, ?_⟩
      · rw [hctl]
        refine CtlRel.owed_irrel (hrel'.mono (show τ + 1 ≤ τ + 1 + 1 + 1 from by omega) fun k h1 h2 hk => ?_) none
        have he2 : (readRun (State.empty dom dR) [] run)[τ + 1]? = some (.tick c _ _) := htk
        have he3 : (readRun (State.empty dom dR) [] run)[τ + 1 + 1]? = some (.touch c _ _) := htc
        rcases Nat.lt_or_ge k (τ + 1 + 1) with hk1 | hk1
        · have hkτ : k = τ + 1 := by omega
          subst hkτ
          rw [he2] at hk
          cases hk
        · have hkτ : k = τ + 1 + 1 := by omega
          subst hkτ
          rw [he3] at hk
          cases hk
  · rw [hend] at he'
    cases he'

/-- A forward reading under `hw` is one under the patched fields: the patched fields
    (`specBarrier`, `specFollowsCode`, `bufferSampling`, `storeBypass`) occur in no
    `CtrlStep` or `Silent` premise. -/
theorem ctrlFold_patched {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {t₀ t' : TCtl}
    {evs : List (Nat × Ev)}
    (h : CtrlFold x code hw c t₀ evs t') :
    CtrlFold x code { hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true }
      c t₀ evs t' := by
  induction h with
  | nil => exact CtrlFold.nil
  | silent hown hins hsil hdm _ ih => exact CtrlFold.silent hown hins hsil hdm ih
  | cons hstep _ ih =>
    refine CtrlFold.cons ?_ ih
    cases hstep with
    | recv m => exact CtrlStep.recv m
    | tickOwed h1 h2 => exact CtrlStep.tickOwed h1 h2
    | tickSilent h1 h2 h3 h4 => exact CtrlStep.tickSilent h1 h2 h3 h4
    | tickAny => exact CtrlStep.tickAny
    | touchOwed h1 h2 => exact CtrlStep.touchOwed h1 h2
    | touchAny => exact CtrlStep.touchAny
    | emit h1 h2 h3 h4 =>
      refine CtrlStep.emit h1 h2 ?_ h4
      cases h3 <;> first
        | assumption
        | (constructor <;> assumption)
    | specStep h1 h2 => exact CtrlStep.specStep h1 h2
    | glitch h1 => exact CtrlStep.glitch h1
    | glitchPc h1 h2 => exact CtrlStep.glitchPc h1 h2
    | undSet h1 h2 => exact CtrlStep.undSet h1 h2
    | crash h1 => exact CtrlStep.crash h1
    | crashWarm h1 => exact CtrlStep.crashWarm h1
    | resetDev => exact CtrlStep.resetDev
    | clockJump => exact CtrlStep.clockJump
    | endCtx h1 h2 => exact CtrlStep.endCtx h1 h2
    | envAct h1 h2 => exact CtrlStep.envAct h1 h2

/-- A transient run of context `c`: B's thread takes the transient run of the timing cell of its domain. -/
theorem simInv_spec {decl : Decl} {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) {c : Ctx} {τ : Nat} {u u' : CSys} {pc n w ds : Nat} {sc : List TChoice}
    (hτl : τ < run.length) (hrun : run[τ] = .spec c pc n (hw.timingCell (u.ref.dom c)) w sc ds)
    (hu : u.ref = (State.empty dom dR).after (run.take τ)) (hst : u.ref.started c = true)
    (hend : u.ref.ended c = false) (href : u'.ref = (Step.spec c pc n (hw.timingCell (u.ref.dom c)) w sc ds).apply u.ref) (hctl : u'.ctl c = u.ctl c)
    (hfc : pc = (u.ctl c).pc)
    (hbound : n ≤ hw.specWindow)
    (htr : Transient code hw (u.ref.withRegs decl u.ctl) c u.wallTimeline [] [] n { u.ctl c with pc := pc } (u.uarch (hw.timingCell (u.ref.dom c))) w ds sc ∨
      (hw.stableHw = false ∧ Transient code
        { hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true }
        (u.ref.withRegs decl u.ctl) c u.wallTimeline [] [] n { u.ctl c with pc := pc } (u.uarch (hw.timingCell (u.ref.dom c))) w ds sc))
    (ht₀ : ∀ c', RestartTCtlOk code c' (t₀ c'))
    (hother : ∀ c', decl.outside c' = false → SimInv code hw dom dR ua t₀ run c' τ u)
    (hfoldOut : ∀ c', decl.outside c' = true → ∃ t' evs,
      CtrlFold (readX dom dR ua run) code hw c' (TCtl.init code c') evs t' ∧
      t'.reg = (fun _ => 0) ∧ t'.lab = (fun _ => 0) ∧
      (∀ p ∈ evs, p.1 < τ ∧ (readX dom dR ua run).event p.1 = some p.2 ∧
        ((p.2.ctx = c' ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨ p.2 = .crashWarm)) ∧
      (∀ j e, (readX dom dR ua run).event j = some e →
        ((e.ctx = c' ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm) → j < τ → (j, e) ∈ evs))
    (htime : TimeInv dom dR ua run τ u)
    (h : SimInv code hw dom dR ua t₀ run c τ u) : SimInv code hw dom dR ua t₀ run c (τ + 1) u' := by
  have he : (readX dom dR ua run).event τ = some (.spec c pc n (hw.timingCell (u.ref.dom c)) w sc ds) := by
    show (readRun (State.empty dom dR) [] run)[τ]? = _
    rw [readRun_get _ run τ hτl, hrun]
    rfl
  have hτs : τ < (readX dom dR ua run).size := by rw [readX_size]; exact hτl
  have hdm := domainAt_run hR hu he rfl rfl hst
  rcases h with ⟨t, hup, hown, hrel⟩ | ⟨he', _⟩
  · have htrB : TransientB (readX dom dR ua run) code hw c τ [] [] n { t with pc := pc }
          ((readX dom dR ua run).uarchAt τ (hw.timingCell (u.ref.dom c))) w ds sc ∨
        (hw.stableHw = false ∧ TransientB (readX dom dR ua run) code
          { hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true }
          c τ [] [] n { t with pc := pc } ((readX dom dR ua run).uarchAt τ (hw.timingCell (u.ref.dom c))) w ds sc) := by
      rw [htime.1]
      have hst' := hst
      rw [hu] at hst'
      have he' : (readRun (State.empty dom dR) [] run)[τ]? = some (.spec c pc n (hw.timingCell (u.ref.dom c)) w sc ds) := he
      revert htr
      rw [hu]
      intro htr
      rcases htr with htr | ⟨hstable, htr⟩
      · exact Or.inl (sim_transient hR hτl he' rfl rfl nofun hst' htime.2
          (fun k c' d _rd _ hk => tickDom_domainAt hR k c' d _rd hk)
          (fun k c' pc n cell w ds sc _ hek => specDom_domainAt hR k c' pc n cell w ds sc hek)
          ht₀ (fun c' hout => simInv_ctrlFold hR.wf.domain (hother c' hout)) hfoldOut htr _
          (hrel.jump pc))
      · exact Or.inr ⟨hstable, sim_transient_patched hR hτl he' rfl rfl nofun hst' htime.2
          (fun k c' d _rd _ hk => tickDom_domainAt hR k c' d _rd hk)
          (fun k c' pc n cell w ds sc _ hek => specDom_domainAt hR k c' pc n cell w ds sc hek)
          ht₀ (fun c' hout => by
            obtain ⟨t', evs, hf, hr, hl, hm, hc⟩ := simInv_ctrlFold hR.wf.domain (hother c' hout)
            exact ⟨t', evs, ctrlFold_patched hf, hr, hl, hm, hc⟩)
          (fun c' hout => by
            obtain ⟨t', evs, hf, hr, hl, hm, hc⟩ := hfoldOut c' hout
            exact ⟨t', evs, ctrlFold_patched hf, hr, hl, hm, hc⟩) htr _
          (hrel.jump pc)⟩
    refine Or.inl ⟨t, Upto.spec (u.ref.dom c) hup hown hdm (hfc.trans hrel.pc) hbound htrB hτs he, hown, ?_⟩
    rw [hctl]
    refine hrel.mono (Nat.le_succ τ) fun k h1 h2 hk => ?_
    have hkτ : k = τ := by omega
    subst hkτ
    have he2 : (readRun (State.empty dom dR) [] run)[k]? = some (.spec c pc n _ w sc ds) := he
    rw [he2] at hk
    cases hk
  · rw [hend] at he'
    cases he'

end Gabbro.Core.AB
