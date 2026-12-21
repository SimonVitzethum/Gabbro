module

public import Core.Trusted.Proofs.Axiomatic.Extra.Checks
public import Core.Trusted.Proofs.Axiomatic.Independence
public import Core.Trusted.Proofs.Axiomatic.Extra.CrashChecks
public import Core.Trusted.Proofs.Axiomatic.Extra.New.BuiltIn

/-
  The executions that show the nineteen guarantees of B independent keep the legs of B beyond them, under the
  neutral parameters: every one of them is checked by evaluation.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

theorem extra_xSpatial : ∀ j, j < 20 → (bExtraList xSpatial (BParams.neutral (some 0) (fun _ => some 8) (fun _ => true))).getD j True :=
  extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) (sharesConfined_of rfl) (typed_of rfl)
    (askOnce_of rfl) (spawnOnce_of rfl rfl rfl) (lockRanked_of rfl) (erasesOrdered_of rfl rfl rfl rfl) (crashScoped_noCrash rfl) (switchesDeclared_of rfl)
    (fun _ => outsideCleared_of rfl rfl _)
    (faithfulB_of rfl) (joinEnded_of rfl) (lockFifo_of rfl)
    (preemptSilent_of_noPreempt xSpatial_wf rfl)

theorem extra_runTemporal : ∀ j, j < 20 → (bExtraList runTemporal (BParams.neutral (some 0) (fun _ => none) (fun _ => true))).getD j True :=
  extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) (sharesConfined_of rfl) (typed_of rfl)
    (askOnce_of rfl) (spawnOnce_of rfl rfl rfl) (lockRanked_of rfl) (erasesOrdered_of rfl rfl rfl rfl) (crashScoped_noCrash rfl) (switchesDeclared_of rfl)
    (fun _ => outsideCleared_of rfl rfl _)
    (faithfulB_of rfl) (joinEnded_of rfl) (lockFifo_of rfl)
    (preemptSilent_of_noPreempt runTemporal_wf rfl)

theorem extra_runDisjoint : ∀ j, j < 20 → (bExtraList runDisjoint (BParams.neutral (some 0) (fun _ => none) (fun _ => true))).getD j True :=
  extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) (sharesConfined_of rfl) (typed_of rfl)
    (askOnce_of rfl) (spawnOnce_of rfl rfl rfl) (lockRanked_of rfl) (erasesOrdered_of rfl rfl rfl rfl) (crashScoped_noCrash rfl) (switchesDeclared_of rfl)
    (fun _ => outsideCleared_of rfl rfl _)
    (faithfulB_of rfl) (joinEnded_of rfl) (lockFifo_of rfl)
    (preemptSilent_of_noPreempt runDisjoint_wf rfl)

theorem runRaceFree_sharesConfined : SharesConfined runRaceFree := by
  intro i c d h shp he
  rcases runRaceFree_event i _ he with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;>
    cases heq
  refine ⟨⟨0, Hb.trans runRaceFree_hb01 runRaceFree_hb12, Or.inl ⟨10, 0, 0, .data, 0, 0, _, _, rfl, rfl⟩, fun l h1 h2 hlos => ?_⟩,
    ⟨0, 10, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, Hb.trans runRaceFree_hb01 runRaceFree_hb12, noCrashBetween_ofList rfl, fun f hf => absurd hf (runRaceFree_noEnds f 0 0)⟩⟩
  have hf1 := runRaceFree_fwd _ _ h1
  have hf2 := runRaceFree_fwd _ _ h2
  have hl : l = 1 := by omega
  subst hl
  have e1eq : runRaceFree.event 1 = some (Ev.spawn 0 1 0) := rfl
  rcases hlos with ⟨d, a, shp, hev⟩ | ⟨d, _, hev⟩ | ⟨_, hev⟩ | ⟨_, hev⟩ | ⟨_, _, hev, -, -⟩ | ⟨_, hev⟩ | hev | hev | hev | ⟨_, _, _, hev⟩ | ⟨d, _, hev⟩ <;>
    (rw [e1eq] at hev; cases hev)

theorem extra_runRaceFree : ∀ j, j < 20 → (bExtraList runRaceFree (BParams.neutral (some 0) (fun _ => none) (fun _ => true))).getD j True :=
  extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) runRaceFree_sharesConfined (typed_of rfl)
    (askOnce_of rfl) (spawnOnce_of rfl rfl rfl) (lockRanked_of rfl) (erasesOrdered_of rfl rfl rfl rfl) (crashScoped_noCrash rfl) (switchesDeclared_of rfl)
    (fun _ => outsideCleared_of rfl rfl _)
    (faithfulB_of rfl) (joinEnded_of rfl) (lockFifo_of rfl)
    (preemptSilent_of_noPreempt runRaceFree_wf rfl)

theorem extra_runCurrent : ∀ j, j < 20 → (bExtraList runCurrent (BParams.neutral (some 0) (fun _ => none) (fun _ => true))).getD j True :=
  extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) (sharesConfined_of rfl) (typed_of rfl)
    (askOnce_of rfl) (spawnOnce_of rfl rfl rfl) (lockRanked_of rfl) (erasesOrdered_of rfl rfl rfl rfl) (crashScoped_noCrash rfl) (switchesDeclared_of rfl)
    (fun _ => outsideCleared_of rfl rfl _)
    (faithfulB_of rfl) (joinEnded_of rfl) (lockFifo_of rfl)
    (preemptSilent_of_noPreempt runCurrent_wf rfl)

theorem extra_runNoLeak : ∀ j, j < 20 → (bExtraList runNoLeak (BParams.neutral (some 0) (fun _ => none) (fun _ => true))).getD j True :=
  extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) (sharesConfined_of rfl) (typed_of rfl)
    (askOnce_of rfl) (spawnOnce_of rfl rfl rfl) (lockRanked_of rfl) (erasesOrdered_of rfl rfl rfl rfl) (crashScoped_noCrash rfl) (switchesDeclared_of rfl)
    (fun _ => outsideCleared_of rfl rfl _)
    (faithfulB_of rfl) (joinEnded_of rfl) (lockFifo_of rfl)
    (preemptSilent_of_noPreempt runNoLeak_wf rfl)

theorem extra_runConfined : ∀ j, j < 20 → (bExtraList runConfined (BParams.neutral (some 0) (fun _ => none) (fun _ => true))).getD j True :=
  extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) (sharesConfined_of rfl) (typed_of rfl)
    (askOnce_of rfl) (spawnOnce_of rfl rfl rfl) (lockRanked_of rfl) (erasesOrdered_of rfl rfl rfl rfl) (crashScoped_noCrash rfl) (switchesDeclared_of rfl)
    (fun _ => outsideCleared_of rfl rfl _)
    (faithfulB_of rfl) (joinEnded_of rfl) (lockFifo_of rfl)
    (preemptSilent_of_noPreempt runConfined_wf rfl)

theorem extra_runLockDiscipline : ∀ j, j < 20 → (bExtraList runLockDiscipline (BParams.neutral (some 0) (fun _ => none) (fun _ => true))).getD j True :=
  extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) (sharesConfined_of rfl) (typed_of rfl)
    (askOnce_of rfl) (spawnOnce_of rfl rfl rfl) (lockRanked_of rfl) (erasesOrdered_of rfl rfl rfl rfl) (crashScoped_noCrash rfl) (switchesDeclared_of rfl)
    (fun _ => outsideCleared_of rfl rfl _)
    (faithfulB_of rfl) (joinEnded_of rfl) (lockFifo_of rfl)
    (preemptSilent_of_noPreempt runLockDiscipline_wf rfl)

theorem extra_runAskProvenance : ∀ j, j < 20 → (bExtraList runAskProvenance (BParams.neutral (some 0) (fun _ => none) (fun _ => true))).getD j True :=
  extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) (sharesConfined_of rfl) (typed_of rfl)
    (askOnce_of rfl) (spawnOnce_of rfl rfl rfl) (lockRanked_of rfl) (erasesOrdered_of rfl rfl rfl rfl) (crashScoped_noCrash rfl) (switchesDeclared_of rfl)
    (fun _ => outsideCleared_of rfl rfl _)
    (faithfulB_of rfl) (joinEnded_of rfl) (lockFifo_of rfl)
    (preemptSilent_of_noPreempt runAskProvenance_wf rfl)

theorem extra_xTime : ∀ j, j < 20 → (bExtraList xTime (BParams.neutral (some 0) (fun _ => some 8) (fun _ => true))).getD j True :=
  extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) (sharesConfined_of rfl) (typed_of rfl)
    (askOnce_of rfl) (spawnOnce_of rfl rfl rfl) (lockRanked_of rfl) (erasesOrdered_of rfl rfl rfl rfl) (crashScoped_noCrash rfl) (switchesDeclared_of rfl)
    (fun _ => outsideCleared_of rfl rfl _)
    (faithfulB_of rfl) (joinEnded_of rfl) (lockFifo_of rfl)
    (preemptSilent_of_noPreempt xTime_wf rfl)

theorem extra_xFlow : ∀ j, j < 20 → (bExtraList xFlow (BParams.neutral (some 0) (fun _ => some 0) (fun _ => true))).getD j True :=
  extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) (sharesConfined_of rfl) (typed_of rfl)
    (askOnce_of rfl) (spawnOnce_of rfl rfl rfl) (lockRanked_of rfl) (erasesOrdered_of rfl rfl rfl rfl) (crashScoped_noCrash rfl) (switchesDeclared_of rfl)
    (fun _ => outsideCleared_of rfl rfl _)
    (faithfulB_of rfl) (joinEnded_of rfl) (lockFifo_of rfl)
    (preemptSilent_of_noPreempt xFlow_wf rfl)

theorem extra_xKey : ∀ j, j < 20 → (bExtraList xKey (BParams.neutral (some 0) (fun _ => some 0) (fun _ => true))).getD j True :=
  extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) (sharesConfined_of rfl) (typed_of rfl)
    (askOnce_of rfl) (spawnOnce_of rfl rfl rfl) (lockRanked_of rfl) (erasesOrdered_of rfl rfl rfl rfl) (crashScoped_noCrash rfl) (switchesDeclared_of rfl)
    (fun _ => outsideCleared_of rfl rfl _)
    (faithfulB_of rfl) (joinEnded_of rfl) (lockFifo_of rfl)
    (preemptSilent_of_noPreempt xKey_wf rfl)

theorem extra_xErase : ∀ j, j < 20 → (bExtraList xErase (BParams.neutral (some 0) (fun _ => some 8) (fun _ => true))).getD j True :=
  extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) (sharesConfined_of rfl) (typed_of rfl)
    (askOnce_of rfl) (spawnOnce_of rfl rfl rfl) (lockRanked_of rfl) (erasesOrdered_of rfl rfl rfl rfl) (crashScoped_noCrash rfl) (switchesDeclared_of rfl)
    (fun _ => outsideCleared_of rfl rfl _)
    (faithfulB_of rfl) (joinEnded_of rfl) (lockFifo_of rfl)
    (preemptSilent_of_noPreempt xErase_wf rfl)

theorem extra_xBudget : ∀ j, j < 20 → (bExtraList xBudget (BParams.neutral (some 0) (fun _ => some 0) (fun _ => true))).getD j True :=
  extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) (sharesConfined_of rfl) (typed_of rfl)
    (askOnce_of rfl) (spawnOnce_of rfl rfl rfl) (lockRanked_of rfl) (erasesOrdered_of rfl rfl rfl rfl) (crashScoped_noCrash rfl) (switchesDeclared_of rfl)
    (fun _ => outsideCleared_of rfl rfl _)
    (faithfulB_of rfl) (joinEnded_of rfl) (lockFifo_of rfl)
    (preemptSilent_of_noPreempt xBudget_wf rfl)

theorem extra_xReq : ∀ j, j < 20 → (bExtraList xReq (BParams.neutral (some 0) (fun _ => some 8) (fun _ => true))).getD j True :=
  extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) (sharesConfined_of rfl) (typed_of rfl)
    (askOnce_of rfl) (spawnOnce_of rfl rfl rfl) (lockRanked_of rfl) (erasesOrdered_of rfl rfl rfl rfl) (crashScoped_noCrash rfl) (switchesDeclared_of rfl)
    (fun _ => outsideCleared_of rfl rfl _)
    (faithfulB_of rfl) (joinEnded_of rfl) (lockFifo_of rfl)
    (preemptSilent_of_noPreempt xReq_wf rfl)

theorem extra_xRf : ∀ j, j < 20 → (bExtraList xRf (BParams.neutral (some 0) (fun _ => some 0) (fun _ => true))).getD j True :=
  extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) (sharesConfined_of rfl) (typed_of rfl)
    (askOnce_of rfl) (spawnOnce_of rfl rfl rfl) (lockRanked_of rfl) (erasesOrdered_of rfl rfl rfl rfl) (crashScoped_noCrash rfl) (switchesDeclared_of rfl)
    (fun _ => outsideCleared_of rfl rfl _)
    (xRf_faithful) (joinEnded_of rfl) (lockFifo_of rfl)
    (preemptSilent_of_noPreempt xRf_wf rfl)

theorem extra_xWfBad : ∀ j, j < 20 →
    (bExtraList xWfBad (BParams.neutral (some 0) (fun _ => some 0) (fun _ => true))).getD j True := by
  have hn : ∀ i e, xWfBad.event i = some e → False := fun i e h => by cases h
  exact extra_of_neutral ⟨fun i _ _ _ _ he => (hn i _ he).elim, fun i _ _ he => (hn i _ he).elim⟩
    (fun i _ _ he => (hn i _ he).elim)
    (fun i _ _ _ _ he => (hn i _ he).elim)
    ⟨fun i _ _ _ _ he => (hn i _ he).elim, fun i _ _ _ _ he => (hn i _ he).elim, fun i _ _ he => (hn i _ he).elim,
      fun i _ _ _ _ _ _ _ _ _ _ _ he => (hn i _ he).elim,
      fun i _ _ _ _ _ _ _ _ _ _ _ _ he => (hn i _ he).elim,
      fun i _ _ he => hn i _ he, fun i _ _ he => hn i _ he,
      fun i _ _ _ _ _ _ he => hn i _ he, fun i _ _ _ he => hn i _ he,
      fun i _ _ _ he => hn i _ he, fun i _ _ _ _ he j _ _ _ hj _ _ _ _ => hn j _ hj,
      fun i _ _ he j _ _ _ hj _ _ _ _ => hn j _ hj, fun i _ hi j _ _ _ hj _ _ _ _ => hn j _ hj,
      fun i _ _ he => hn i _ he, fun i _ _ he => hn i _ he,
      fun i _ _ _ he => hn i _ he,
      fun i _ _ he => (hn i _ he).elim,
      fun i _ _ _ _ _ _ _ _ _ _ _ he => (hn i _ he).elim,
      fun i _ _ _ _ _ _ _ _ _ _ _ _ he => (hn i _ he).elim, fun i _ _ hi => hn i _ hi⟩
    (fun j c q he => (hn j _ he).elim)
    ⟨fun i _ _ he => hn i _ he, fun i _ _ _ _ _ _ he => (hn i _ he).elim, fun j _ _ _ _ he => (hn j _ he).elim⟩
    (fun i _ _ _ _ _ _ _ he => (hn i _ he).elim)
    ⟨fun i _ _ _ _ _ _ _ he => (hn i _ he).elim, fun i _ _ _ _ _ _ _ he => (hn i _ he).elim,
      fun i _ _ _ _ he => (hn i _ he).elim, fun i _ _ _ _ _ he => (hn i _ he).elim,
      fun i _ _ _ _ _ he => (hn i _ he).elim, fun i _ _ _ _ _ _ _ _ he => (hn i _ he).elim⟩
    ⟨fun i _ _ _ he => (hn i _ he).elim, fun _ _ _ _ _ _ _ _ _ _ _ hd => by cases hd⟩
    ⟨fun i _ _ _ he => (hn i _ he).elim, fun i _ _ _ he => (hn i _ he).elim⟩
    (fun _ => ⟨fun i _ _ _ _ ho => (by rcases ho with h | h <;> cases h), fun i _ _ _ _ _ he => (hn i _ he).elim,
      fun i _ _ _ _ he _ _ => (hn i _ he).elim, fun _ _ _ _ _ => rfl⟩)
    ⟨fun j _ _ _ _ hj _ _ => (hn j _ hj).elim, fun j _ _ _ _ _ hj _ => (hn j _ hj).elim⟩
    (fun j _ _ hj => (hn j _ hj).elim)
    ⟨fun i _ _ _ _ hi => (hn i _ hi).elim, fun _ _ _ _ _ _ _ h1 => (hn _ _ h1).elim,
      fun _ _ _ _ ha => (hn _ _ ha).elim, fun _ _ _ _ h1 => (hn _ _ h1).elim⟩
    (fun c _ => ⟨[], ⟨fun i e hi => (hn i e hi).elim, fun p hp => nomatch hp, List.Pairwise.nil⟩,
      fun j _ _ _ hj _ _ _ => (hn j _ hj).elim, fun j _ _ _ hj _ _ _ _ => (hn j _ hj).elim⟩)

end Gabbro.Core.Axiomatic
