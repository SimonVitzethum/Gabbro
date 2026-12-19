module

public import Core.Trusted.Proofs.K3.Goal.LegsGoal
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.CoreInv
public import Core.Trusted.Proofs.Platform.Start

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The free entry controls are admissible (`Ctl.freeInit`: values zero, labels top; the model's
  empty entry control is a different, canonical start, not a free one), the model's own start
  state is admissible, and a catalogue-conformant start at domain `0` everywhere with no durable
  region satisfies the reference core of the probabilistic programs. A free-start A-guarantees
  theorem therefore yields the guarantees from the free entry controls at the model's start
  state; it does not yield the canonical conjunct at `M.init`, whose proof stands on its own.
-/

/-- The free entry control is admissible: number and handle registers zero at the top label. -/
theorem admissibleCtl_freeInit (code : Code) : AdmissibleCtl code (Ctl.freeInit code) :=
  Gabbro.Core.Ref.admissibleCtl_freeInit code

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
    hforced, hshapeLab, harchElapsed, hdevCache, hdevPending⟩ := hs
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

/-- A free-start A-guarantees theorem at a text, at the model's own start state with the free
    entry controls. The canonical conjunct at `M.init` (empty entry controls, labels `0`) does
    not follow from it and is proved separately where it is needed. -/
theorem aGuaranteesFrom_freeInit {M : CodeModel} {p : String} {h : Hw}
    (hfree : ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p →
      s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
      ∀ {es u}, ReachesBy (M.step p h) ⟨s, ctl, fun _ => 0, []⟩ es u →
      M.AGuaranteesFrom p h s es)
    {es u} (hr : ReachesBy (M.step p h)
      ⟨M.start p, Ctl.freeInit (M.code p), fun _ => 0, []⟩ es u) :
    M.AGuaranteesFrom p h (M.start p) es :=
  hfree (M.start p) (Ctl.freeInit (M.code p)) (admissibleStart_codeModel_start p) rfl rfl
    (admissibleCtl_freeInit _) hr

end Gabbro.Core.Goal.M1.Ac
