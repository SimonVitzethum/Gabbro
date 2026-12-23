module

public import Core.Trusted.Proofs.Runs.Flow.LoginB

/-
  A program that reveals no comparison has the same runs where the results of revealed comparisons are free
  (`Hw.simulated`): on A step for step (`CStep.simulated_eq`), on B execution for execution
  (`execsB_simulated_eq`, `execsBFrom_simulated_eq`). So for it the secret-free runs of noninterference are runs of its
  own hardware, as the reverse of `Login` and `LoginB`.
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw}

/-- A transient run is one of the hardware: no transient comparison takes a free result. -/
theorem Transient.unsimulated {s : State} {c : Ctx} {tl done : List (Ctx × Nat)} {fw : List (Loc × Nat)}
    {n w w' ds : Nat} {l : Ctl} {sc : List TChoice} (h : Transient code hw.simulated s c tl done fw n l w w' ds sc) :
    Transient code hw s c tl done fw n l w w' ds sc := by
  induction h with
  | stop => exact .stop
  | step hi ht hp hc hs he _ ih => exact .step hi ht hp hc hs he ih
  | clock hi ht hp hv _ ih => exact .clock hi ht hp hv ih
  | stale i hi hg hb _ ih => exact .stale i hi hg hb ih
  | redirect pc' hr _ ih => exact .redirect pc' hr ih
  | forward i hi hf hg _ ih => exact .forward i hi hf hg ih
  | pass hi hp _ ih => exact .pass hi hp ih
  | alloc b hi _ ih => exact .alloc b hi ih
  | allocS b hi _ ih => exact .allocS b hi ih
  | squash hn => exact .squash hn
  | current a hi hg _ ih => exact .current a hi hg ih
  | allocP b hi _ ih => exact .allocP b hi ih
  | regSample c' rr hi hg hv hl _ ih => exact .regSample c' rr hi hg hv hl ih
  | divStale c' rr hi ho hg hv hl _ ih => exact .divStale c' rr hi ho hg hv hl ih

/-- A step of the runs with free results is a step of the hardware where nothing is revealed. -/
theorem CStep.unsimulated {u v : CSys} {e : Option CEv} (hr : ∀ c, hw.reveals c = 0)
    (h : CStep code decl hw.simulated u e v) : CStep code decl hw u e v := by
  cases h with
  | act h1 h2 h3 h4 h5 h6 => exact .act h1 h2 h3 h4 h5 ((Exec.simulated_iff (hr _)).mp h6)
  | spec h1 h2 h3 h4 h5 h6 h7 =>
    exact .spec h1 h2 h3 h4 h5 h6 (h7.imp Transient.unsimulated fun ⟨a, b⟩ => ⟨a, b.unsimulated⟩)
  | env h1 h2 => exact .env (by revert h1; cases ‹Step› <;> exact id) h2
  | _ => constructor <;> assumption

/-- The two machines are one where nothing is revealed. -/
theorem CStep.simulated_eq (hr : ∀ c, hw.reveals c = 0) : CStep code decl hw.simulated = CStep code decl hw :=
  funext fun _ => funext fun _ => funext fun _ => propext ⟨CStep.unsimulated hr, CStep.simulated⟩

/-- What a scheduler sees of a run does not depend on which results are free. -/
theorem enabledChanges_simulated {u₀ : CSys} {ℓ : Nat} {tr : List Choice} :
    enabledChanges code decl hw.simulated u₀ ℓ tr = enabledChanges code decl hw u₀ ℓ tr := by
  unfold enabledChanges enabledSeen
  refine congrArg changesOf (List.map_congr_left fun j _ => Prod.ext (funext fun c => ?_) rfl)
  exact propext Enabled.simulated_iff

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx} (hr : ∀ c, hw.reveals c = 0)
include hr

theorem CtrlStep.unsimulated {j : Nat} {t t' : TCtl} {e : Ev} (h : CtrlStep x code hw.simulated c j t e t') :
    CtrlStep x code hw c j t e t' := by
  cases h <;> constructor <;> first | assumption | exact (Emits.simulated_iff (hr _)).mp (by assumption)

theorem CtrlFold.unsimulated {t t' : TCtl} {evs : List (Nat × Ev)} (h : CtrlFold x code hw.simulated c t evs t') :
    CtrlFold x code hw c t evs t' := by
  induction h with
  | nil => exact .nil
  | silent h1 h2 h3 h4 _ ih => exact .silent h1 h2 h3 h4 ih
  | cons h1 _ ih => exact .cons (h1.unsimulated hr) ih

theorem TransientB.unsimulated {i : Nat} {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl}
    {w w' ds : Nat} {sc : List TChoice} (h : TransientB x code hw.simulated c i done fw n t w w' ds sc) :
    TransientB x code hw c i done fw n t w w' ds sc := by
  induction h with
  | done => exact .done
  | silent lab h1 h2 h3 h4 _ ih => exact .silent lab h1 h2 h3 h4 ih
  | emit lab h1 h2 h3 h4 h5 h6 h7 h8 _ ih => exact .emit lab h1 h2 h3 h4 h5 h6 h7 h8 ih
  | clock lab h1 h2 h3 h4 _ ih => exact .clock lab h1 h2 h3 h4 ih
  | regSample c' rr h1 h2 h3 _ ih =>
    obtain ⟨t0, t', evs, ha, hb, hc⟩ := h3
    exact .regSample c' rr h1 h2 ⟨t0, t', evs, ha, hb.unsimulated hr, hc⟩ ih
  | divStale c' rr h1 h2 h3 h4 _ ih =>
    refine .divStale c' rr h1 h2 h3 (h4.imp (fun ⟨k, t0, t', evs, ha, hb, hc, hd⟩ =>
      ⟨k, t0, t', evs, ha, hb, hc.unsimulated hr, hd⟩) id) ih
  | _ => constructor <;> assumption

theorem Thread.unsimulated {t : TCtl} {evs : List (Nat × Ev)} (h : Thread x code hw.simulated c t evs) :
    Thread x code hw c t evs := by
  have he : ∀ {dm n t evs}, Ended x hw.simulated c dm n t evs → Ended x hw c dm n t evs := id
  induction h with
  | done t => exact .done t
  | silent => constructor <;> assumption
  | emit dm w h1 h2 h3 h4 h5 _ ih => exact .emit dm w h1 h2 ((Emits.simulated_iff (hr _)).mp h3) h4 h5 ih
  | tick h1 h2 _ ih => exact .tick h1 h2 ih
  | touch h1 h2 _ ih => exact .touch h1 h2 ih
  | spec dm h1 h2 h3 h4 h5 _ ih =>
    refine .spec dm h1 h2 h3 h4 (h5.imp (TransientB.unsimulated hr) fun ⟨a, b⟩ => ⟨a, ?_⟩) ih
    exact TransientB.unsimulated (hw := { hw with
      specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true }) hr b
  | stop dm h1 h2 h3 h4 => exact .stop dm h1 h2 h3 (he h4)
  | stopCrash dm h1 h2 h3 h4 h5 _ ih => exact .stopCrash dm h1 h2 h3 (he h4) h5 ih
  | answer _ ih => exact .answer ih
  | crash h1 _ ih => exact .crash h1 ih
  | glitch h1 h2 _ ih => exact .glitch h1 h2 ih
  | undSet h1 h2 _ ih => exact .undSet h1 h2 ih
  | stopResetDev dm h1 h2 h3 h4 _ ih => exact .stopResetDev dm h1 h2 h3 (he h4) ih
  | resetDev _ ih => exact .resetDev ih
  | crashWarm h1 _ ih => exact .crashWarm h1 ih
  | stopCrashWarm dm h1 h2 h3 h4 h5 _ ih => exact .stopCrashWarm dm h1 h2 h3 (he h4) h5 ih
  | glitchPc h1 h2 h3 _ ih => exact .glitchPc h1 h2 h3 ih

theorem ExecutionOfFrom.unsimulated {outside device : Ctx → Bool} {clearance dom0 : Ctx → Nat} {t0 : Ctx → TCtl}
    {img ua0 : Nat → Nat} (h : ExecutionOfFrom code hw.simulated outside device clearance dom0 t0 img ua0 x) :
    ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x := by
  unfold ExecutionOfFrom at h ⊢
  repeat (refine ⟨h.1, ?_⟩; replace h := h.2)
  exact h.imp (fun k c => (k c).imp fun evs he => he.imp id fun hk => hk.imp
    (fun kt ho => (kt ho).imp (Thread.unsimulated hr) id) id) id

end Gabbro.Core.Axiomatic

namespace Gabbro.Core.Goal

open Gabbro.Core.Axiomatic

variable {M : CodeModel} {p : String} {h : Ref.Hw} (hr : ∀ c, h.reveals c = 0)
include hr

theorem step_simulated_eq : M.step p h.simulated = M.step p h := Ref.CStep.simulated_eq hr

/-- The executions of a program that reveals nothing are those in which revealed results are free. -/
theorem execsB_simulated_eq : M.execsB p h.simulated = M.execsB p h :=
  funext fun _ => propext ⟨And.imp (ExecutionOfFrom.unsimulated hr) id, execsB_simulated⟩

theorem execsBFrom_simulated_eq {t0 : Ref.Ctx → TCtl} {img ua0 : Nat → Nat} :
    M.execsBFrom p h.simulated t0 img ua0 = M.execsBFrom p h t0 img ua0 :=
  funext fun _ => propext ⟨And.imp (ExecutionOfFrom.unsimulated hr) id, execsBFrom_simulated⟩

end Gabbro.Core.Goal
