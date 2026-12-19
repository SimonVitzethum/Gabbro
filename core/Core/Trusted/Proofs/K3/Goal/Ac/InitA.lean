module

public import Core.Trusted.Proofs.K3.Goal.LegsGoal
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.CoreInv
public import Core.Trusted.Proofs.Platform.Start

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The canonical start is a free start: `Ctl.init` is an admissible control, the model's own
  start state is admissible, and a catalogue-conformant start at domain `0` everywhere with
  no durable region satisfies the reference core of the probabilistic programs. Hence a
  free-start A-guarantees theorem at a text yields the canonical one at the same text.
-/

/-- The entry control is admissible: number and handle registers are zero, the label and
    message bookkeeping canonical. -/
theorem admissibleCtl_init (code : Code) : AdmissibleCtl code (Ctl.init code) := by
  intro c
  refine ⟨rfl, fun r => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The model's own start state is admissible. -/
theorem admissibleStart_codeModel_start {M : CodeModel} (p : String) :
    AdmissibleStart (M.start p) :=
  admissibleStart_empty _ _

/-- An admissible start at domain `0` everywhere and no durable region is a core state. -/
theorem refCore_of_admissible {s : State} (hs : AdmissibleStart s)
    (hdom : ∀ c, s.dom c = 0) (hdur : s.durRegion = none) : RefCore s := by
  obtain ⟨hcells, hword, hheld, hended, hevents, helapsed, hnonces, hkeysUsed,
    hkeysOnce, hlocks, hasked, hmarked, hdurableS, hdirty, hreceived, hprompted, haskedBy,
    hlockRank, hsecret, hwritten, hstarted, hacquiredAt, hacquiredDom, hshared, hstartDom,
    hnextTicket, hserving, hticket, hbypass, hsince, hrevoked, hcreator, hspawner,
    hforced, hshapeLab, harchElapsed, hdevCache, hdevPending, hfreshFree⟩ := hs
  have hinDur : ∀ l, s.inDurable l = false := fun l => by
    simp only [State.inDurable, hdur]
  refine ⟨fun c => congrFun hstarted c, hdom, fun c => ?_, fun l => congrFun hcells l,
    fun l => ?_, fun l => ?_, hdur, fun l => congrFun hlocks l,
    fun c l => congrFun (congrFun hticket c) l,
    fun c => congrFun hheld c, hwritten, hdirty, hsecret, fun l => congrFun hserving l,
    fun l => congrFun hnextTicket l, hmarked, ?_, ?_, ?_⟩
  · rw [congrFun hstartDom c]
    exact hdom c
  · rw [congrFun hword l]
    exact if_neg (fun h => Bool.false_ne_true (hinDur l ▸ h))
  · rw [congrFun hdurableS l]
    exact if_neg (fun h => Bool.false_ne_true (hinDur l ▸ h))
  · intro p hp
    rw [hreceived] at hp
    cases hp
  · intro p hp
    rw [hprompted] at hp
    cases hp
  · refine ⟨?_, hdevPending⟩
    intro p hp
    rw [haskedBy] at hp
    cases hp

/-- A free-start A-guarantees theorem at a text yields the canonical conjunct there: the
    model's init is an admissible start with the entry controls. -/
theorem aGuarantees_of_free {M : CodeModel} {p : String} {h : Hw}
    (hfree : ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p →
      s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
      ∀ {es u}, ReachesBy (M.step p h) ⟨s, ctl, fun _ => 0, []⟩ es u →
      M.AGuaranteesFrom p h s es)
    {es u} (hr : ReachesBy (M.step p h) (M.init p) es u) :
    M.AGuarantees p h es :=
  hfree (M.start p) (Ctl.init (M.code p)) (admissibleStart_codeModel_start p) rfl rfl
    (admissibleCtl_init _) hr

end Gabbro.Core.Goal.M1.Ac
