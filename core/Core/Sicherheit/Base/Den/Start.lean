module

public import Core.Sicherheit.Base.Den.Eval

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- The configuration that starts a denotational subject below a written continuation. Every
    subject kind is placed in the continuation its operational counterpart expects: a statement or
    block runs inside one block frame, a braced body adds its scope-exit frame, a core form runs
    with an empty trailing block, a variant-arm run enters its selected arm, and a range iteration
    enters its next element (or pops the loop frame when the range is exhausted). -/
def startOfSubject (subject : DenSubject) (rest : BCont subject.scope)
    (functions : List BFunction) : BaseConfig :=
  match subject with
  | .stmt stmt env =>
      mk env.toEnv (BCont.cons (BFrame.block (BBlock.step stmt BBlock.done)) rest) .running functions
  | .block block env =>
      mk env.toEnv (BCont.cons (BFrame.block block) rest) .running functions
  | .braced (.braces block) env =>
      mk env.toEnv
        (BCont.cons (BFrame.block block)
          (BCont.cons (BFrame.braced (BBlock.bindings block) (BBlock.bindings_append block)) rest))
        .running functions
  | .core form env =>
      (stepCore env.toEnv functions form BBlock.done rest).getD
        (mk env.toEnv BCont.nil .running functions)
  | .arms index payload arms env =>
      match runVariantArms index payload env.toEnv functions rest .running arms with
      | some next => next
      | none => halt env.toEnv rest functions .ungueltigerWert
  | .range name bounds current fromStart body env =>
      if inside : current ≤ bounds.stop then
        (enterForIteration bounds.binding bounds.rlo bounds.rhi bounds.start bounds.stop current
          bounds.typeEq bounds.startLower bounds.stopUpper fromStart inside body env.toEnv
          rest functions).getD (mk env.toEnv BCont.nil .running functions)
      else mk env.toEnv rest .running functions

/-- The configuration that realises an outcome below a written continuation. A normal completion
    runs the continuation in the resulting environment; a returned value or a break is unwound by
    the machine's search; an error is a terminal held configuration. Some forms keep the written
    continuation on an error, others drop it; both shapes are admitted. -/
def DenTarget (functions : List BFunction) {scope : Scope}
    (rest : BCont scope) {result : Option (Ty .value)}
    (out : Outcome result scope) (c : BaseConfig) : Prop :=
  match out with
  | .normal env' => c = mk env'.toEnv rest .running functions
  | .error kind => c.status = .held kind ∧ baseStep c = none
  | .returned value =>
      ∃ pack : EnvPack,
        c = (seekReturn value pack.env functions rest).getD
          (mk pack.env BCont.nil (.done value) functions)
  | .broke label _ =>
      ∃ env : Umgebung scope,
        c = (seekBreak label functions rest).getD
          (halt env rest functions (.ueberlauf (some label)))

/-- The outcome read at the top of a run. An unmatched break is the overflow error, exactly what
    `Outcome.ofConfig` reports for the machine's halt. -/
def Outcome.top {result scope} : Outcome result scope → Outcome result scope
  | .broke label _ => .error (.ueberlauf (some label))
  | other => other

/-- The target of a top-level run is terminal. -/
theorem denTarget_top_terminal {functions : List BFunction} {scope : Scope}
    {result : Option (Ty .value)} (out : Outcome result scope)
    {c : BaseConfig} (target : DenTarget functions BCont.nil out c) :
    baseStep c = none := by
  cases out with
  | normal env' =>
      have hc : c = mk env'.toEnv BCont.nil .running functions := by
        simpa only [DenTarget] using target
      subst c
      rfl
  | error kind => exact target.2
  | returned value =>
      rcases (by simpa only [DenTarget] using target :
        ∃ pack : EnvPack,
          c = (seekReturn value pack.env functions BCont.nil).getD
            (mk pack.env BCont.nil (.done value) functions)) with ⟨pack, hc⟩
      subst c
      rfl
  | broke label pack =>
      rcases (by simpa only [DenTarget] using target :
        ∃ env : Umgebung scope,
          c = (seekBreak label functions BCont.nil).getD
            (halt env BCont.nil functions (.ueberlauf (some label)))) with ⟨env, hc⟩
      subst c
      rfl

/-- A top-level target realises the topped denotational outcome under scope-erased agreement. A
     normal completion wraps its environment, so the denotational round trip restores it; an abrupt
     break becomes an overflow error at the top, exactly what the halted machine reports. -/
theorem DenTarget.agrees {functions : List BFunction} {scope : Scope}
    {result : Option (Ty .value)} {out : Outcome result scope} {c : BaseConfig}
    (target : DenTarget functions BCont.nil out c) :
    OutcomeAgree (Outcome.ofConfig c) (Outcome.top out) := by
  cases out with
  | normal env' =>
      have hc : c = mk env'.toEnv BCont.nil .running functions := by
        simpa only [DenTarget] using target
      subst c
      simp only [Outcome.ofConfig, DenEnv.ofEnv_toEnv]
      exact .normal env'
  | error kind =>
      rcases (by simpa only [DenTarget] using target :
        c.status = .held kind ∧ baseStep c = none) with ⟨status, _⟩
      cases c with
      | mk env rest st funcs =>
          dsimp only [BaseConfig.status] at status
          subst st
          simp only [Outcome.ofConfig]
          exact .error kind
  | returned value =>
      rcases (by simpa only [DenTarget] using target :
        ∃ pack : EnvPack,
          c = (seekReturn value pack.env functions BCont.nil).getD
            (mk pack.env BCont.nil (.done value) functions)) with ⟨pack, hc⟩
      subst c
      simp only [seekReturn, Option.getD, Outcome.ofConfig]
      exact .returned value
  | broke label pack =>
      rcases (by simpa only [DenTarget] using target :
        ∃ env : Umgebung scope,
          c = (seekBreak label functions BCont.nil).getD
            (halt env BCont.nil functions (.ueberlauf (some label)))) with ⟨env, hc⟩
      subst c
      simp only [seekBreak, Option.getD, halt, mk, Outcome.ofConfig, Outcome.top]
      exact .error (.ueberlauf (some label))

end Gabbro.Core.Base.Den

end
