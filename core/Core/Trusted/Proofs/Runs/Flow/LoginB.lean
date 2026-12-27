module

public import Core.Trusted.Proofs.Runs.Flow.Login
public import Core.Trusted.Goal.Legs2

/-
  As `Login`, over B: every execution of the hardware is one of those in which the result of a revealed comparison is
  free, so the probabilistic leg over them implies the one over the hardware alone.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx}

theorem CtrlStep.simulated {j : Nat} {t t' : TCtl} {e : Ev} (h : CtrlStep x code hw c j t e t') :
    CtrlStep x code hw.simulated c j t e t' := by
  cases h <;> constructor <;> first | assumption | exact Emits.simulated (by assumption)

theorem CtrlFold.simulated {t t' : TCtl} {evs : List (Nat × Ev)} (h : CtrlFold x code hw c t evs t') :
    CtrlFold x code hw.simulated c t evs t' := by
  induction h with
  | nil => exact .nil
  | silent h1 h2 h3 h4 _ ih => exact .silent h1 h2 h3 h4 ih
  | cons h1 _ ih => exact .cons h1.simulated ih

theorem TransientB.simulated {i : Nat} {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl}
    {w w' ds : Nat} {sc : List TChoice} (h : TransientB x code hw c i done fw n t w w' ds sc) :
    TransientB x code hw.simulated c i done fw n t w w' ds sc := by
  induction h with
  | done => exact .done
  | silent lab h1 h2 h3 h4 _ ih => exact .silent lab h1 h2 h3 h4 ih
  | emit lab h1 h2 h3 h4 h5 h6 h7 h8 _ ih => exact .emit lab h1 h2 h3 h4 h5 h6 h7 h8 ih
  | clock lab h1 h2 h3 h4 _ ih => exact .clock lab h1 h2 h3 h4 ih
  | stale => constructor <;> assumption
  | redirect => constructor <;> assumption
  | forward => constructor <;> assumption
  | pass => constructor <;> assumption
  | alloc => constructor <;> assumption
  | allocS => constructor <;> assumption
  | squash => constructor <;> assumption
  | current => constructor <;> assumption
  | allocP => constructor <;> assumption
  | regSample c' rr h1 h2 h3 _ ih =>
    obtain ⟨t0, t', evs, ha, hb, hc⟩ := h3
    exact .regSample c' rr h1 h2 ⟨t0, t', evs, ha, hb.simulated, hc⟩ ih
  | divStale c' rr h1 h2 h3 h4 _ ih =>
    refine .divStale c' rr h1 h2 h3 (h4.imp (fun ⟨k, t0, t', evs, ha, hb, hc, hd⟩ =>
      ⟨k, t0, t', evs, ha, hb, hc.simulated, hd⟩) id) ih

theorem Ended.simulated {dm n : Nat} {t : TCtl} {evs : List (Nat × Ev)} (h : Ended x hw c dm n t evs) :
    Ended x hw.simulated c dm n t evs := h

theorem Thread.simulated {t : TCtl} {evs : List (Nat × Ev)} (h : Thread x code hw c t evs) :
    Thread x code hw.simulated c t evs := by
  induction h with
  | done t => exact .done t
  | silent => constructor <;> assumption
  | emit dm w h1 h2 h3 h4 h5 _ ih => exact .emit dm w h1 h2 h3.simulated h4 h5 ih
  | tick h1 h2 _ ih => exact .tick h1 h2 ih
  | touch h1 h2 _ ih => exact .touch h1 h2 ih
  | spec dm h1 h2 h3 h4 h5 _ ih =>
    exact .spec dm h1 h2 h3 h4 (h5.imp TransientB.simulated fun ⟨a, b⟩ => ⟨a, b.simulated⟩) ih
  | stop dm h1 h2 h3 h4 => exact .stop dm h1 h2 h3 h4.simulated
  | stopCrash dm h1 h2 h3 h4 h5 _ ih => exact .stopCrash dm h1 h2 h3 h4.simulated h5 ih
  | answer _ ih => exact .answer ih
  | crash h1 _ ih => exact .crash h1 ih
  | glitch h1 h2 _ ih => exact .glitch h1 h2 ih
  | undSet h1 h2 _ ih => exact .undSet h1 h2 ih
  | stopResetDev dm h1 h2 h3 h4 _ ih => exact .stopResetDev dm h1 h2 h3 h4.simulated ih
  | resetDev _ ih => exact .resetDev ih
  | crashWarm h1 _ ih => exact .crashWarm h1 ih
  | stopCrashWarm dm h1 h2 h3 h4 h5 _ ih => exact .stopCrashWarm dm h1 h2 h3 h4.simulated h5 ih
  | glitchPc h1 h2 h3 _ ih => exact .glitchPc h1 h2 h3 ih

/-- Every execution of the hardware is one in which revealed results are free. -/
theorem ExecutionOfFrom.simulated {outside device : Ctx → Bool} {clearance dom0 : Ctx → Nat} {t0 : Ctx → TCtl}
    {img ua0 : Nat → Nat} (h : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x) :
    ExecutionOfFrom code hw.simulated outside device clearance dom0 t0 img ua0 x := by
  unfold ExecutionOfFrom at h ⊢
  repeat (refine ⟨h.1, ?_⟩; replace h := h.2)
  exact h.imp (fun k c => (k c).imp fun evs he => he.imp id fun hk => hk.imp
    (fun kt ho => (kt ho).imp Thread.simulated id) id) id

/-- An adversary of a smaller set of executions is one of a larger. -/
theorem AdversaryB.ValidF.mono {fresh : Bool} {E E' : Execution → Prop} (hE : ∀ x, E x → E' x) {decl : Decl}
    {dom0 : Ctx → Nat} {A : AdversaryB} (h : A.ValidF fresh E decl dom0) : A.ValidF fresh E' decl dom0 :=
  fun hs d hr hd => (h hs d hr hd).imp id (And.imp id (And.imp (hE _) id))

/-- The leg over more executions says at least as much. -/
theorem ProbNoninterferentB.anti {Obs : Type} {E E' : Execution → Prop} (hE : ∀ x, E x → E' x) {decl : Decl}
    {dom0 : Ctx → Nat} {ℓ : Nat} {obs : List Execution → Obs} {fresh : Bool}
    (h : ProbNoninterferentB E' decl dom0 ℓ obs fresh) : ProbNoninterferentB E decl dom0 ℓ obs fresh :=
  ⟨h.1, fun A A' hA hA' => h.2 A A' (hA.mono hE) (hA'.mono hE)⟩

/-- As over A: an adversary that decides from the observation, the told results included, agrees with itself. -/
theorem AdversaryB.sameLow_self {Obs : Type} {fresh : Bool} {decl : Decl} {dom0 : Ctx → Nat} {ℓ : Nat}
    {obs : List Execution → Obs} {A : AdversaryB} (hb : A.BlindAtF fresh decl dom0 ℓ obs) (τ : Obs → Nat)
    (ht : ∀ h v, ReachedBF fresh decl dom0 A h → (newEvent dom0 h (A h)).bind Ev.told = some v → v = τ (obs h)) :
    A.SameLowF fresh decl dom0 ℓ obs A :=
  fun h h' hr hr' ho hp => ⟨hb h h' hr hr' ho hp, fun p q hp hq => by rw [ht h p hr hp, ht h' q hr' hq, ho]⟩

end Gabbro.Core.Axiomatic

namespace Gabbro.Core.Goal

open Gabbro.Core.Axiomatic

/-- The executions of a program on the hardware are among those in which revealed results are free. -/
theorem execsB_simulated {M : CodeModel} {p : String} {h : Ref.Hw} {x : Execution} (hx : M.execsB p h x) :
    M.execsB p h.simulated x := And.imp ExecutionOfFrom.simulated id hx

theorem execsBFrom_simulated {M : CodeModel} {p : String} {h : Ref.Hw} {t0 : Ref.Ctx → TCtl} {img ua0 : Nat → Nat}
    {x : Execution} (hx : M.execsBFrom p h t0 img ua0 x) : M.execsBFrom p h.simulated t0 img ua0 x :=
  And.imp ExecutionOfFrom.simulated id hx

end Gabbro.Core.Goal
