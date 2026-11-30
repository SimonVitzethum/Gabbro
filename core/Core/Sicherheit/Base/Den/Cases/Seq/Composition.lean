module

public import Core.Sicherheit.Base.Den.Sound

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- Sequenced statements: the whole start steps once into the head's start, the head run lands at
     the tail's start, and the tail run closes the case. No block flattening is needed: the machine
     already keeps the remaining block as the frame below the head. -/
theorem denSound_seqNormal {functions : List BFunction} {result : Option (Ty .value)}
    {before middle after : Scope} (first : BStmt result before middle)
    (second : BStmt result middle after) (env : DenEnv before) (envMiddle : DenEnv middle)
    (outcome : Outcome result after)
    (headEval : Den functions (DenSubject.stmt first env) (.normal envMiddle))
    (tailEval : Den functions (DenSubject.stmt second envMiddle) outcome)
    (ihHead : DenSound headEval) (ihTail : DenSound tailEval) :
    DenSound (Den.seqNormal first second env envMiddle outcome headEval tailEval) := by
  intro rest
  let restHead : BCont middle :=
    BCont.cons (BFrame.block (BBlock.step second BBlock.done)) rest
  let headStart : BaseConfig :=
    mk env.toEnv (BCont.cons (BFrame.block (BBlock.step first BBlock.done)) restHead)
      .running functions
  let midStart : BaseConfig :=
    mk env.toEnv
      (BCont.cons (BFrame.block (BBlock.step first (BBlock.step second BBlock.done))) rest)
      .running functions
  have stepA : BaseStep (startOfSubject (DenSubject.stmt (.seq first second) env) rest functions)
      midStart := by
    unfold BaseStep
    change baseStep (mk env.toEnv
      (BCont.cons (BFrame.block (BBlock.step (.seq first second) BBlock.done)) rest)
      .running functions) = some midStart
    unfold baseStep stepFrameTotal stepFrame stepBlock stepStmt midStart
    rfl
  have stepB : BaseStep midStart headStart := by
    unfold BaseStep
    change baseStep (mk env.toEnv
      (BCont.cons (BFrame.block (BBlock.step first (BBlock.step second BBlock.done))) rest)
      .running functions) = some headStart
    unfold baseStep stepFrameTotal stepFrame stepBlock stepStmt headStart
    rfl
  rcases ihHead restHead with ⟨cHead, runHead, targetHead⟩
  simp only [DenTarget, Outcome.top] at targetHead
  subst cHead
  have hhead : startOfSubject (DenSubject.stmt first env) restHead functions = headStart := by rfl
  rcases ihTail rest with ⟨cTail, runTail, targetTail⟩
  have htail : startOfSubject (DenSubject.stmt second envMiddle) rest functions =
      mk envMiddle.toEnv restHead .running functions := by rfl
  refine ⟨cTail, ?_, targetTail⟩
  rw [hhead] at runHead
  rw [htail] at runTail
  exact (((BaseStep.steps stepA).trans (BaseStep.steps stepB)).trans runHead).trans runTail

/-- An abrupt head of a sequence unwinds through the trailing block frame; the return search skips
     that frame, so the head's witness already realises the outer target. -/
theorem denSound_seqAbrupt {functions : List BFunction} {result : Option (Ty .value)}
    {before middle after : Scope} (first : BStmt result before middle)
    (second : BStmt result middle after) (env : DenEnv before)
    (abrupt : Outcome result middle) (outcome : Outcome result after)
    (headEval : Den functions (DenSubject.stmt first env) abrupt)
    (prop : Outcome.propagate abrupt outcome) (ihHead : DenSound headEval) :
    DenSound (Den.seqAbrupt first second env abrupt outcome headEval prop) := by
  intro rest
  let restHead : BCont middle :=
    BCont.cons (BFrame.block (BBlock.step second BBlock.done)) rest
  let headStart : BaseConfig :=
    mk env.toEnv (BCont.cons (BFrame.block (BBlock.step first BBlock.done)) restHead)
      .running functions
  let midStart : BaseConfig :=
    mk env.toEnv
      (BCont.cons (BFrame.block (BBlock.step first (BBlock.step second BBlock.done))) rest)
      .running functions
  have stepA : BaseStep (startOfSubject (DenSubject.stmt (.seq first second) env) rest functions)
      midStart := by
    unfold BaseStep
    change baseStep (mk env.toEnv
      (BCont.cons (BFrame.block (BBlock.step (.seq first second) BBlock.done)) rest)
      .running functions) = some midStart
    unfold baseStep stepFrameTotal stepFrame stepBlock stepStmt midStart
    rfl
  have stepB : BaseStep midStart headStart := by
    unfold BaseStep
    change baseStep (mk env.toEnv
      (BCont.cons (BFrame.block (BBlock.step first (BBlock.step second BBlock.done))) rest)
      .running functions) = some headStart
    unfold baseStep stepFrameTotal stepFrame stepBlock stepStmt headStart
    rfl
  rcases ihHead restHead with ⟨c, run, target⟩
  refine ⟨c, ((BaseStep.steps stepA).trans (BaseStep.steps stepB)).trans run, ?_⟩
  cases prop with
  | returned value =>
      simp only [DenTarget, Outcome.top] at target ⊢
      rcases target with ⟨pack, hc⟩
      refine ⟨pack, ?_⟩
      rw [hc]
      simp only [restHead, seekReturn]
      rfl
  | broke label pack =>
      simpa only [Outcome.top, DenTarget] using target
  | error kind =>
      simpa only [Outcome.top, DenTarget] using target

/-- A block whose first statement completes normally composes the head run with the tail run: the
     whole start steps once into the head's start and the head ends at the tail's start. -/
theorem denSound_blockNormal {functions : List BFunction} {result : Option (Ty .value)}
    {before middle after : Scope} (first : BStmt result before middle)
    (tail : BBlock result middle after) (env : DenEnv before) (envMiddle : DenEnv middle)
    (outcome : Outcome result after)
    (headEval : Den functions (DenSubject.stmt first env) (.normal envMiddle))
    (tailEval : Den functions (DenSubject.block tail envMiddle) outcome)
    (ihHead : DenSound headEval) (ihTail : DenSound tailEval) :
    DenSound (Den.blockNormal first tail env envMiddle outcome headEval tailEval) := by
  intro rest
  let restHead : BCont middle := BCont.cons (BFrame.block tail) rest
  let headStart : BaseConfig :=
    mk env.toEnv (BCont.cons (BFrame.block (BBlock.step first BBlock.done)) restHead)
      .running functions
  have step1 : BaseStep (startOfSubject (DenSubject.block (BBlock.step first tail) env)) rest
      functions headStart := by
    unfold BaseStep
    change baseStep (mk env.toEnv
      (BCont.cons (BFrame.block (BBlock.step first tail)) rest)
      .running functions) = some headStart
    unfold baseStep stepFrameTotal stepFrame stepBlock stepStmt headStart
    rfl
  rcases ihHead restHead with ⟨cHead, runHead, targetHead⟩
  simp only [DenTarget, Outcome.top] at targetHead
  subst cHead
  have hhead : startOfSubject (DenSubject.stmt first env) restHead functions = headStart := by rfl
  rcases ihTail rest with ⟨cTail, runTail, targetTail⟩
  have htail : startOfSubject (DenSubject.block tail envMiddle) rest functions =
      mk envMiddle.toEnv restHead .running functions := by rfl
  refine ⟨cTail, ?_, targetTail⟩
  rw [hhead] at runHead
  rw [htail] at runTail
  exact (((BaseStep.steps stepA).trans (BaseStep.steps stepB)).trans runHead).trans runTail

/-- An abrupt first statement of a block unwinds through the remaining block; its target at the
     head continuation already realises the outer propagated target. -/
theorem denSound_blockAbrupt {functions : List BFunction} {result : Option (Ty .value)}
    {before middle after : Scope} (first : BStmt result before middle)
    (tail : BBlock result middle after) (env : DenEnv before)
    (abrupt : Outcome result middle) (outcome : Outcome result after)
    (headEval : Den functions (DenSubject.stmt first env) abrupt)
    (prop : Outcome.propagate abrupt outcome) (ihHead : DenSound headEval) :
    DenSound (Den.blockAbrupt first tail env abrupt outcome headEval prop) := by
  intro rest
  let restHead : BCont middle := BCont.cons (BFrame.block tail) rest
  let headStart : BaseConfig :=
    mk env.toEnv (BCont.cons (BFrame.block (BBlock.step first BBlock.done)) restHead)
      .running functions
  have step1 : BaseStep (startOfSubject (DenSubject.block (BBlock.step first tail) env)) rest
      functions headStart := by
    unfold BaseStep
    change baseStep (mk env.toEnv
      (BCont.cons (BFrame.block (BBlock.step first tail)) rest)
      .running functions) = some headStart
    unfold baseStep stepFrameTotal stepFrame stepBlock stepStmt headStart
    rfl
  rcases ihHead restHead with ⟨c, run, target⟩
  refine ⟨c, ((BaseStep.steps stepA).trans (BaseStep.steps stepB)).trans run, ?_⟩
  cases prop with
  | returned value =>
      simp only [DenTarget, Outcome.top] at target ⊢
      rcases target with ⟨pack, hc⟩
      refine ⟨pack, ?_⟩
      rw [hc]
      simp only [restHead, seekReturn]
      rfl
  | broke label pack =>
      simpa only [Outcome.top, DenTarget] using target
  | error kind =>
      simpa only [Outcome.top, DenTarget] using target

end Gabbro.Core.Base.Den

end
