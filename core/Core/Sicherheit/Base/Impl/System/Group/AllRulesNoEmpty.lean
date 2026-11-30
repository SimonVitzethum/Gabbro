module

public import Core.Sicherheit.Base.Impl.System.Group.AllRules
public import Core.Sicherheit.Base.Impl.System.Group.AllRulesCombinators
public import Core.Sicherheit.Base.Impl.System.Group.Concurrency.Satisfiable
public import Core.Sicherheit.Base.Impl.System.Group.Security.All

/-
  Structural totality of the combined rule record. Every field installed by a group fires at one
  concrete state, so no field is the closed `noRule` relation. The witnesses use `BaseSystem.empty`
  wherever a precondition fails there and a real start state where the rule has no error branch.
  Only proofs and helper lemmas live here; the definition of the claim is in `AllRules`.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref
open Gabbro.Core.Base.Impl.Group

private def neEmptySys : BaseSystem := BaseSystem.empty (fun _ => 0)

private theorem neEmpty_contexts_none (c : Ref.Ctx) : neEmptySys.contexts c = none := by
  rfl

private theorem neEmpty_noContext (c : Ref.Ctx) : ¬ hasContext neEmptySys c := by
  intro h
  rcases h with ⟨cfg, hcfg⟩
  rw [neEmpty_contexts_none] at hcfg
  cases hcfg

private theorem neEmpty_notActive (c : Ref.Ctx) : ¬ Active neEmptySys c := by
  intro h
  exact neEmpty_noContext c ⟨h.1⟩

private theorem neEmpty_usableFalse {c : Ref.Ctx} {cap : Ref.Cap}
    (h : Ref.Usable neEmptySys c cap) : False := by
  rcases h with ⟨hin, _⟩
  simpa only [neEmptySys, BaseSystem.empty, Shared.empty] using hin

private theorem memRule_neNoRule (shape : Ref.Step → Prop)
    (prop : BaseSystem → Ref.Step → Prop) (kind : BaseSystem → Ref.Step → ErrorKind) :
    Memory.memRule shape prop kind ≠ noRule := by
  let step : Ref.Step := .alloc 0 0 0 0 .data 0 0
  apply fires_neNoRule neEmptySys (some (.error (kind neEmptySys step))) neEmptySys
  refine ⟨step, Or.inr ⟨?_, rfl, rfl⟩⟩
  intro hg
  exact neEmpty_noContext step.ctx hg.1

private theorem lockAcquire_neNoRule (rank : Nat → Nat) : lockAcquireRule rank ≠ noRule := by
  apply fires_neNoRule neEmptySys (some (.error .brokenLockDiscipline)) neEmptySys
  refine ⟨0, 0, Or.inr ⟨?_, rfl, rfl⟩⟩
  intro h
  rw [neEmpty_contexts_none] at h
  exact h rfl

private theorem lockRelease_neNoRule : lockReleaseRule ≠ noRule := by
  apply fires_neNoRule neEmptySys (some (.error .releaseOfFreedOrForeign)) neEmptySys
  refine ⟨0, 0, Or.inr ⟨?_, rfl, rfl⟩⟩
  intro h
  rcases h with ⟨r, hr⟩
  change none = some (0, r) at hr
  cases hr

private theorem waitCondition_neNoRule (rank : Nat → Nat) : waitConditionRule rank ≠ noRule := by
  apply fires_neNoRule neEmptySys (some (.error .brokenLockDiscipline)) neEmptySys
  refine ⟨0, 0, Or.inr ⟨?_, rfl, rfl⟩⟩
  intro h
  rw [neEmpty_contexts_none] at h
  exact h rfl

private theorem spawn_neNoRule : spawnRule ≠ noRule := by
  apply fires_neNoRule neEmptySys (some (.error .accessWithoutHandle)) neEmptySys
  refine ⟨0, 1, c0, Or.inr ⟨?_, rfl, rfl⟩⟩
  intro h
  rw [neEmpty_contexts_none] at h
  exact h.1 rfl

private theorem join_neNoRule : joinRule ≠ noRule := by
  apply fires_neNoRule neEmptySys (some (.error .accessWithoutHandle)) neEmptySys
  refine ⟨0, 1, Or.inr ⟨?_, rfl, rfl⟩⟩
  intro h
  rw [neEmpty_contexts_none] at h
  exact h.1 rfl

private theorem inAnyContext_neNoRule (f : Ref.Ctx → GroupRule) (e : Option BaseEvent)
    (h : f 0 neEmptySys e neEmptySys) : inAnyContext f ≠ noRule := by
  apply fires_neNoRule neEmptySys e neEmptySys
  exact ⟨0, h⟩

private theorem ask_neNoRule : askRule ≠ noRule := by
  unfold askRule
  apply inAnyContext_neNoRule (fun c => askRuleAt c) (some (.error .effectFromOlderAnswer))
  exact Or.inr ⟨?_, rfl, rfl⟩
  intro h
  exact neEmpty_noContext 0 h.1

private theorem consumeAnswer_neNoRule : consumeAnswerRule ≠ noRule := by
  unfold consumeAnswerRule
  apply inAnyContext_neNoRule (fun c => consumeAnswerRuleAt c) (some (.error .effectFromOlderAnswer))
  exact Or.inr ⟨?_, rfl, rfl⟩
  intro h
  rcases h with ⟨m, hok, _⟩
  exact neEmpty_noContext 0 hok.1

private theorem emit_neNoRule : emitRule ≠ noRule := by
  unfold emitRule
  apply inAnyContext_neNoRule (fun c => emitRuleAt c) (some (.error .effectFromOlderAnswer))
  exact Or.inr ⟨?_, rfl, rfl⟩
  intro h
  rcases h with ⟨authBy, hpre⟩
  exact neEmpty_noContext 0 hpre.1

private theorem release_neNoRule : releaseRule ≠ noRule := by
  unfold releaseRule
  apply inAnyContext_neNoRule (fun c => releaseRuleAt c) (some (.error .releaseOfFreedOrForeign))
  exact Or.inr ⟨?_, rfl, rfl⟩
  intro h
  rcases h with ⟨m, hpre⟩
  exact neEmpty_noContext 0 hpre.1

private theorem deviceRead_neNoRule : deviceReadRule ≠ noRule := by
  unfold deviceReadRule
  apply inAnyContext_neNoRule (fun c => deviceReadRuleAt c) (some (.error .accessWithoutHandle))
  refine Or.inr (Or.inr ⟨?_, ?_, rfl, rfl⟩)
  · intro h
    rcases h with ⟨ev, hmem, _⟩
    simpa only [neEmptySys, BaseSystem.empty, Shared.empty] using hmem
  · intro h
    rcases h with ⟨dev, cap, _, husable, _⟩
    exact neEmpty_usableFalse husable

private theorem deviceWrite_neNoRule : deviceWriteRule ≠ noRule := by
  unfold deviceWriteRule
  apply inAnyContext_neNoRule (fun c => deviceWriteRuleAt c) (some (.error .accessWithoutHandle))
  refine Or.inr (Or.inr ⟨?_, ?_, rfl, rfl⟩)
  · intro h
    rcases h with ⟨ev, hmem, _⟩
    simpa only [neEmptySys, BaseSystem.empty, Shared.empty] using hmem
  · intro h
    rcases h with ⟨dev, cap, _, _, husable, _⟩
    exact neEmpty_usableFalse husable

private theorem deviceFallibleRead_neNoRule : deviceFallibleReadRule ≠ noRule := by
  unfold deviceFallibleReadRule
  apply inAnyContext_neNoRule (fun c => deviceFallibleReadRuleAt c) (some (.error .accessWithoutHandle))
  refine Or.inr (Or.inr (Or.inr ⟨?_, ?_, rfl, rfl⟩))
  · intro h
    rcases h with ⟨ev, hmem, _⟩
    simpa only [neEmptySys, BaseSystem.empty, Shared.empty] using hmem
  · intro h
    rcases h with ⟨dev, cap, _, husable, _⟩
    exact neEmpty_usableFalse husable

private theorem deviceTransition_neNoRule : deviceTransitionRule ≠ noRule := by
  unfold deviceTransitionRule
  apply inAnyContext_neNoRule (fun c => deviceTransitionRuleAt c) (some (.error .accessWithoutHandle))
  exact Or.inr ⟨?_, rfl, rfl⟩
  intro h
  rcases h with ⟨dev, hok, _⟩
  rcases hok.1 with ⟨cap, hloc, hwrite, husable, hcell⟩
  exact neEmpty_usableFalse husable

private theorem deviceConsume_neNoRule : deviceConsumeRule ≠ noRule := by
  unfold deviceConsumeRule
  apply inAnyContext_neNoRule (fun c => deviceConsumeRuleAt c) (some (.error .accessWithoutHandle))
  refine Or.inr (Or.inr ⟨?_, rfl, rfl⟩)
  intro h
  rcases h with ⟨dev, cap, _, husable⟩
  exact neEmpty_usableFalse husable

private theorem deviceLend_neNoRule : deviceLendRule ≠ noRule := by
  unfold deviceLendRule
  apply inAnyContext_neNoRule (fun c => deviceLendRuleAt c) (some (.error .releaseOfFreedOrForeign))
  exact Or.inr ⟨?_, rfl, rfl⟩
  intro h
  rcases h with ⟨d, cap, hok, _⟩
  exact neEmpty_noContext 0 hok.1

private theorem deviceTakeBack_neNoRule : deviceTakeBackRule ≠ noRule := by
  unfold deviceTakeBackRule
  apply inAnyContext_neNoRule (fun c => deviceTakeBackRuleAt c) (some (.error .releaseOfFreedOrForeign))
  exact Or.inr ⟨?_, rfl, rfl⟩
  intro h
  rcases h with ⟨d, cap, hok, _⟩
  exact neEmpty_noContext 0 hok.1

private theorem allocRule_neNoRule (spec : AllocSpec → Prop) (o : AllocSpec)
    (hspec : spec o) : allocRule spec ≠ noRule := by
  apply fires_neNoRule neEmptySys (some (.ref (allocStep o))) (allocApply neEmptySys o)
  refine ⟨o, hspec, Or.inl ⟨?_, rfl, rfl⟩⟩
  change allocFresh (fun _ => none) o.loc 1
  exact allocFresh_none _ _

private theorem accessRule_neNoRule (spec : AccessOp → Prop) (op : AccessOp)
    (hspec : spec op) : (fun s e t => ∃ o, spec o ∧ accessRel s o e t) ≠ noRule := by
  apply fires_neNoRule neEmptySys (some (.error accessError)) neEmptySys
  refine ⟨op, hspec, Or.inr ⟨?_, rfl, rfl⟩⟩
  intro h
  rcases h with ⟨cell, _⟩
  simpa only [neEmptySys, BaseSystem.empty, Shared.empty] using cell

private theorem wrapRule_neNoRule : wrapRule ≠ noRule := by
  unfold wrapRule
  apply fires_neNoRule neEmptySys (some (.error (wrapError neEmptySys wrapOp0))) neEmptySys
  refine ⟨wrapOp0, Or.inr ⟨?_, rfl, rfl⟩⟩
  intro h
  exact neEmpty_usableFalse h.1

private theorem attestRule_neNoRule : attestRule ≠ noRule := by
  unfold attestRule
  apply fires_neNoRule neEmptySys (some (.ref (attestStep neEmptySys attestOp0))) neEmptySys
  refine ⟨attestOp0, Or.inl ⟨?_, rfl, rfl⟩⟩
  simp only [attestCan, attestOp0, reduceCtorEq, le_refl]

private theorem eraseHigh_neNoRule : eraseHighRule ≠ noRule := by
  apply fires_neNoRule neEmptySys (some (.error .accessWithoutHandle)) neEmptySys
  refine ⟨eraseOp0, ?_, Or.inr ⟨?_, rfl, rfl⟩⟩
  · simp only [eraseHighSpec, eraseOp0, reduceCtorEq, and_self]
  · intro h
    rcases h with ⟨cell, _⟩
    simpa only [neEmptySys, BaseSystem.empty, Shared.empty] using cell

private theorem ruleFromExists_neNoRule {α : Type} (P : BaseSystem → α → Prop)
    (step : α → Ref.Step) (F : BaseSystem → α → BaseSystem) (k : ErrorKind)
    (p : α) (hnotP : ¬ P neEmptySys p) :
    (fun s e t => ∃ q, Group.ruleFrom (fun u => P u q) (some (step q))
      (fun u => F u q) k s e t) ≠ noRule := by
  apply fires_neNoRule neEmptySys (some (.error k)) neEmptySys
  exact ⟨p, Or.inr ⟨hnotP, rfl, rfl⟩⟩

private theorem map_neNoRule : Group.mapRule ≠ noRule := by
  unfold Group.mapRule
  apply ruleFromExists_neNoRule Group.mapOk Group.mapStep
    (fun u p => Group.applyStep u (Group.mapStep p)) ErrorKind.accessWithoutHandle Group.sampleMap
  intro h
  exact neEmpty_notActive Group.sampleMap.c h.1

private theorem unmap_neNoRule : Group.unmapRule ≠ noRule := by
  unfold Group.unmapRule
  apply ruleFromExists_neNoRule Group.unmapOk Group.unmapStep
    (fun u p => Group.applyStep u (Group.unmapStep p)) ErrorKind.accessWithoutHandle
    (⟨0, 0, (⟨0, 0, true, 0⟩ : Ref.Cap), 0⟩ : Group.UnmapReq)
  intro h
  exact neEmpty_notActive 0 h.1

private theorem protect_neNoRule : Group.protectRule ≠ noRule := by
  unfold Group.protectRule
  apply ruleFromExists_neNoRule Group.protectOk Group.protectStep
    (fun u p => Group.applyStep u (Group.protectStep p)) ErrorKind.accessWithoutHandle
    (⟨0, 0, (⟨0, 0, true, 0⟩ : Ref.Cap), []⟩ : Group.ProtectReq)
  intro h
  exact neEmpty_notActive 0 h.1

private theorem flush_neNoRule : Group.flushRule ≠ noRule := by
  unfold Group.flushRule
  apply ruleFromExists_neNoRule Group.flushOk Group.flushStep
    (fun u p => Group.applyStep u (Group.flushStep p)) ErrorKind.accessWithoutHandle
    (⟨0, 0, (⟨0, 0, true, 0⟩ : Ref.Cap), 0⟩ : Group.FlushReq)
  intro h
  exact neEmpty_notActive 0 h.1

private theorem stateDecl_neNoRule : Group.stateDeclRule ≠ noRule := by
  unfold Group.stateDeclRule
  apply ruleFromExists_neNoRule Group.stateDeclOk Group.stateDeclStep
    (fun u p => Group.applyStep u (Group.stateDeclStep p)) ErrorKind.accessWithoutHandle Group.sampleStateDecl
  intro h
  exact neEmpty_notActive Group.sampleStateDecl.c h

private theorem jump_neNoRule : Group.jumpRule ≠ noRule := by
  unfold Group.jumpRule
  apply ruleFromExists_neNoRule Group.jumpOk Group.jumpStep
    (fun u p => Group.applyStep u (Group.jumpStep p)) ErrorKind.accessWithoutHandle
    (⟨0, 0, 0⟩ : Group.JumpReq)
  intro h
  exact neEmpty_notActive 0 h.1

private theorem jumpLong_neNoRule : Group.jumpLongRule ≠ noRule := by
  unfold Group.jumpLongRule
  apply ruleFromExists_neNoRule Group.jumpLongOk Group.jumpLongStep
    (fun u p => Group.applyStep u (Group.jumpLongStep p)) ErrorKind.accessWithoutHandle
    (⟨0, 0, 0⟩ : Group.JumpReq)
  intro h
  exact neEmpty_notActive 0 h.1

private theorem entryDecl_neNoRule : Group.entryDeclRule ≠ noRule := by
  unfold Group.entryDeclRule
  apply ruleFromExists_neNoRule Group.entryDeclOk Group.entryDeclStep
    (fun u p => Group.applyStep u (Group.entryDeclStep p)) ErrorKind.accessWithoutHandle
    (⟨0, 0⟩ : Group.EntryDeclReq)
  intro h
  exact neEmpty_notActive 0 h

private theorem waitInterrupt_neNoRule : Group.waitInterruptRule ≠ noRule := by
  unfold Group.waitInterruptRule
  apply ruleFromExists_neNoRule Group.waitInterruptOk Group.waitInterruptStep
    (fun u p => Group.applyStep u (Group.waitInterruptStep p)) ErrorKind.accessWithoutHandle Group.sampleWait
  intro h
  exact neEmpty_notActive Group.sampleWait.c h

private theorem stopCore_neNoRule : Group.stopCoreRule ≠ noRule := by
  unfold Group.stopCoreRule
  apply ruleFromExists_neNoRule Group.stopCoreOk Group.stopCoreStep
    (fun u p => Group.applyStep u (Group.stopCoreStep p)) ErrorKind.accessWithoutHandle Group.sampleStop
  intro h
  exact neEmpty_notActive Group.sampleStop.c h.1

private theorem clockRead_neNoRule : clockReadRule ≠ noRule := by
  apply fires_neNoRule neEmptySys (some (.error .accessWithoutHandle)) neEmptySys
  exact Or.inr ⟨0, ?_, rfl, rfl⟩
  intro hctx
  exact hctx (neEmpty_contexts_none 0)

private theorem protectedRead_neNoRule : Group.protectedReadRule ≠ noRule := by
  unfold Group.protectedReadRule
  apply fires_neNoRule neEmptySys (some (.error .accessWithoutHandle)) neEmptySys
  exact Or.inr ⟨0, (⟨0, 0, true, 0⟩ : Ref.Cap), 0, none, ?_, rfl, rfl⟩
  intro h
  exact neEmpty_usableFalse h.1

private theorem persist_neNoRule : Group.persistRule ≠ noRule := by
  unfold Group.persistRule
  apply ruleFromExists_neNoRule Group.persistOk Group.persistStep
    (fun u p => Group.applyStep u (Group.persistStep p)) ErrorKind.accessWithoutHandle
    (⟨0, (⟨0, 0, true, 0⟩ : Ref.Cap), BDurabilityStep.flush⟩ : Group.PersistReq)
  intro h
  exact neEmpty_usableFalse h.2

private theorem suspendSystem_neNoRule : Group.suspendSystemRule ≠ noRule := by
  apply fires_neNoRule Group.extStart (some (.ref (Group.suspendCoreStep 0)))
    (Group.suspendSystemAfter 0 Group.extStart)
  refine ⟨0, Group.extStart_live0, Or.inl ⟨?_, rfl, rfl⟩⟩
  exact Group.extStart_live0

private theorem suspendCore_neNoRule : Group.suspendCoreRule ≠ noRule := by
  unfold Group.suspendCoreRule
  apply ruleFromExists_neNoRule Group.suspendCoreOk Group.suspendCoreStep
    (fun u c => Group.suspendCoreAfter c u) ErrorKind.brokenLockDiscipline 0
  intro h
  rw [neEmpty_contexts_none] at h
  exact h rfl

private theorem resumeArrival_neNoRule : Group.resumeArrivalRule ≠ noRule := by
  unfold Group.resumeArrivalRule
  apply ruleFromExists_neNoRule (fun u c => Group.resumeArrivalOk c u)
    (fun c => Group.resumeArrivalStep c neEmptySys)
    (fun u c => Group.resumeArrivalAfter c u) ErrorKind.brokenLockDiscipline 0
  intro h
  rcases h with ⟨reason, hreason⟩
  change Ref.Status.running = Ref.Status.held reason at hreason
  cases hreason

private theorem lane_neNoRule : Group.laneRule ≠ noRule := by
  unfold Group.laneRule
  apply ruleFromExists_neNoRule (fun u p => Group.laneOk p.1 p.2 u)
    (fun p => Group.laneStep p.1 p.2)
    (fun u p => Group.applyStep u (Group.laneStep p.1 p.2)) ErrorKind.accessWithoutHandle (0, 0)
  intro h
  exact neEmpty_notActive 0 h.1

private theorem barrier_neNoRule : Group.barrierRule ≠ noRule := by
  unfold Group.barrierRule
  apply ruleFromExists_neNoRule (fun u p => Group.barrierOk p.1 p.2 u)
    (fun p => Group.barrierStep p.1 p.2)
    (fun u p => Group.applyStep u (Group.barrierStep p.1 p.2)) ErrorKind.accessWithoutHandle (0, 0)
  intro h
  exact neEmpty_notActive 0 h.1

private theorem specialCell_neNoRule : Group.specialCellRule ≠ noRule := by
  unfold Group.specialCellRule
  apply ruleFromExists_neNoRule (fun u p => Group.specialCellOk p.1 p.2 u)
    (fun p => Group.specialCellStep p.1 p.2)
    (fun u p => Group.applyStep u (Group.specialCellStep p.1 p.2)) ErrorKind.accessWithoutHandle
    (0, BSpecialCell.matrix)
  intro h
  exact neEmpty_notActive 0 h.1

private theorem redundantCompare_neNoRule : Group.redundantCompareRule ≠ noRule := by
  unfold Group.redundantCompareRule
  apply ruleFromExists_neNoRule (fun u p => Group.redundantCompareOk p.1 p.2.1 p.2.2 u)
    (fun p => Group.redundantCompareStep p.1 p.2.1 p.2.2)
    (fun u p => Group.applyStep u (Group.redundantCompareStep p.1 p.2.1 p.2.2))
    ErrorKind.accessWithoutHandle (0, (0, 0))
  intro h
  exact neEmpty_notActive 0 h.1

/-- Every non-core field of the combined record fires and is therefore not the closed rule. -/
theorem allRules_noEmpty : AllRulesNoEmptyAussage := by
  intro name hstmt hcore
  cases name <;>
    simp only [allRules, Group.bExternalPart3Rules, Group.externalRules, externalRules,
      concurrencyRules, Memory.memoryRules, securityRules, GroupRules.rule, noRule] at hstmt hcore ⊢
  all_goals
    simp only [Base.entryFor] at hstmt hcore
  all_goals first
    | exact False.elim hstmt
    | exact False.elim hcore
    | exact memRule_neNoRule _ _ _
    | exact lockAcquire_neNoRule _
    | exact lockRelease_neNoRule
    | exact waitCondition_neNoRule _
    | exact spawn_neNoRule
    | exact join_neNoRule
    | exact ask_neNoRule
    | exact consumeAnswer_neNoRule
    | exact emit_neNoRule
    | exact release_neNoRule
    | exact deviceRead_neNoRule
    | exact deviceWrite_neNoRule
    | exact deviceFallibleRead_neNoRule
    | exact deviceTransition_neNoRule
    | exact deviceConsume_neNoRule
    | exact deviceLend_neNoRule
    | exact deviceTakeBack_neNoRule
    | exact allocRule_neNoRule keyCreateSpec keyCreateOp0 (by
        simp only [keyCreateSpec, keyCreateOp0, reduceCtorEq, and_self])
    | exact allocRule_neNoRule nonceCreateSpec nonceCreateOp0 (by
        simp only [nonceCreateSpec, nonceCreateOp0, reduceCtorEq, and_self])
    | exact accessRule_neNoRule measureSpec measureOp0 rfl
    | exact wrapRule_neNoRule
    | exact attestRule_neNoRule
    | exact eraseHigh_neNoRule
    | exact map_neNoRule
    | exact unmap_neNoRule
    | exact protect_neNoRule
    | exact flush_neNoRule
    | exact stateDecl_neNoRule
    | exact jump_neNoRule
    | exact jumpLong_neNoRule
    | exact entryDecl_neNoRule
    | exact waitInterrupt_neNoRule
    | exact stopCore_neNoRule
    | exact clockRead_neNoRule
    | exact protectedRead_neNoRule
    | exact persist_neNoRule
    | exact suspendSystem_neNoRule
    | exact suspendCore_neNoRule
    | exact resumeArrival_neNoRule
    | exact lane_neNoRule
    | exact barrier_neNoRule
    | exact specialCell_neNoRule
    | exact redundantCompare_neNoRule

end Gabbro.Core.Base.Impl
