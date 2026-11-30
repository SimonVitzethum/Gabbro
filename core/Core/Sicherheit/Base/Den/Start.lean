module

public import Core.Sicherheit.Base.Den.Eval

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- The operational environment carried by a denotational subject. -/
def DenSubject.envUmgebung (subject : DenSubject) : Umgebung subject.scope := by
  cases subject with
  | stmt _ env => simpa only [DenSubject.scope] using env.toEnv
  | block _ env => simpa only [DenSubject.scope] using env.toEnv
  | braced _ env => simpa only [DenSubject.scope] using env.toEnv
  | core _ env => simpa only [DenSubject.scope] using env.toEnv
  | arms _ _ _ env => simpa only [DenSubject.scope] using env.toEnv
  | range _ _ _ _ _ env => simpa only [DenSubject.scope] using env.toEnv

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
def DenTarget (functions : List BFunction) {scope : Scope} (env : Umgebung scope)
    (rest : BCont scope) {result : Option (Ty .value)}
    (out : Outcome result scope) (c : BaseConfig) : Prop :=
  match out with
  | .normal env' => c = mk env'.toEnv rest .running functions
  | .error kind =>
      c = mk env rest (.held kind) functions ∨ c = mk env BCont.nil (.held kind) functions
  | .returned value => c = seekReturn value env functions rest
  | .broke label _ =>
      c = (seekBreak label functions rest).getD
        (halt env rest functions (.ueberlauf (some label)))

/-- The outcome read at the top of a run. An unmatched break is the overflow error, exactly what
    `Outcome.ofConfig` reports for the machine's halt. -/
def Outcome.top {result scope} : Outcome result scope → Outcome result scope
  | .broke label _ => .error (.ueberlauf (some label))
  | other => other

/-- The target of a top-level run is terminal. -/
theorem denTarget_top_terminal {functions : List BFunction} {scope : Scope}
    (env : Umgebung scope) {result : Option (Ty .value)} (out : Outcome result scope)
    {c : BaseConfig} (target : DenTarget functions env BCont.nil out c) :
    baseStep c = none := by
  cases out with
  | normal env' =>
      have hc : c = mk env'.toEnv BCont.nil .running functions := by
        simpa only [DenTarget] using target
      subst c
      rfl
  | error kind =>
      rcases (by simpa only [DenTarget] using target :
        c = mk env BCont.nil (.held kind) functions ∨
        c = mk env BCont.nil (.held kind) functions) with hc | hc <;> subst c <;> rfl
  | returned value =>
      have hc : c = seekReturn value env functions (BCont.nil : BCont scope) := by
        simpa only [DenTarget] using target
      subst c
      rfl
  | broke label pack =>
      have hc : c = (seekBreak label functions (BCont.nil : BCont scope)).getD
        (halt env BCont.nil functions (.ueberlauf (some label))) := by
        simpa only [DenTarget] using target
      subst c
      rfl

/-- Reading the target of a top-level run gives the normalised outcome. -/
theorem Outcome.ofConfig_denTarget_top {functions : List BFunction} {scope : Scope}
    (env : Umgebung scope) {result : Option (Ty .value)} (out : Outcome result scope)
    {c : BaseConfig} (hs : c.scope = scope)
    (target : DenTarget functions env BCont.nil out c) :
    Outcome.ofConfig c = Outcome.top out := by
  subst scope
  cases out with
  | normal env' =>
      have hc : c = mk env'.toEnv BCont.nil .running functions := by
        simpa only [DenTarget] using target
      subst c
      rfl
  | error kind =>
      rcases (by simpa only [DenTarget] using target :
        c = mk env BCont.nil (.held kind) functions ∨
        c = mk env BCont.nil (.held kind) functions) with hc | hc <;> subst c <;> rfl
  | returned value =>
      have hc : c = seekReturn value env functions (BCont.nil : BCont scope) := by
        simpa only [DenTarget] using target
      subst c
      rfl
  | broke label pack =>
      have hc : c = (seekBreak label functions (BCont.nil : BCont scope)).getD
        (halt env BCont.nil functions (.ueberlauf (some label))) := by
        simpa only [DenTarget] using target
      subst c
      rfl

end Gabbro.Core.Base.Den

end
