module

public import Core.Trusted.Model.OpStep
public import Core.Trusted.Realization

/-
  The step relation of the model machine. Some started, not ended context makes one step: a local
  instruction, or an operation whose named reference step happens exactly when all per-step guarantees
  of `Ref` hold in the reference state before it (`stepGuarantees` with the program's declared duration
  and budgets). Otherwise the operation is an error step that stops the machine; so is a failed
  operation and running past the last instruction. In a persistence domain a crash is a step of the
  outside, under the same rule. Nothing else changes the reference state.
-/

@[expose] public section

namespace Gabbro.Core.Model

open Gabbro.Core.Ref

/-- An event of the model machine: a visible reference step, or an error. -/
inductive Ev where
  | visible (r : Step)
  | error

/-- The reference step an event stands for: a visible step stands for itself, anything else for none. -/
def emit : Option Ev → Option Step
  | some (.visible r) => some r
  | _ => none

/-- Only the error event is an error. -/
def Ev.IsError : Ev → Prop
  | .error => True
  | .visible _ => False

/-- The stopped machine after an error step. -/
def Sys.stop (s : Sys) : Sys := { s with halted := true }

/-- One step of program `p`. -/
inductive MStep (p : Program) : Sys → Option Ev → Sys → Prop where
  /-- A local instruction of a runnable context. -/
  | internal {s : Sys} {c : Ctx} {cs cs' : CtxState} {i : Instr} :
      s.Runnable c cs → p.code[cs.pc]? = some i → stepLocal cs i = some cs' →
      MStep p s none { s with ctxs := upd s.ctxs c (some cs') }
  /-- An operation whose reference step keeps every guarantee happens. -/
  | visible {s : Sys} {c : Ctx} {cs : CtxState} {o : Op} {r : Step}
      {ctxs : Ctx → Option CtxState} {next : Ctx} :
      s.Runnable c cs → p.code[cs.pc]? = some (.op o) → opOutcome s c cs (p.inputs s.taken) o = .go r ctxs next →
      stepGuarantees p.ctDuration p.budget s.ref r →
      MStep p s (some (.visible r))
        { ref := Step.apply s.ref r, ctxs := ctxs, next := next, halted := false, taken := s.taken + o.inputs }
  /-- An operation whose reference step would break a guarantee is an error. -/
  | refused {s : Sys} {c : Ctx} {cs : CtxState} {o : Op} {r : Step}
      {ctxs : Ctx → Option CtxState} {next : Ctx} :
      s.Runnable c cs → p.code[cs.pc]? = some (.op o) → opOutcome s c cs (p.inputs s.taken) o = .go r ctxs next →
      ¬ stepGuarantees p.ctDuration p.budget s.ref r → MStep p s (some .error) s.stop
  /-- An operation that reads an empty handle or message register is an error. -/
  | failed {s : Sys} {c : Ctx} {cs : CtxState} {o : Op} :
      s.Runnable c cs → p.code[cs.pc]? = some (.op o) → opOutcome s c cs (p.inputs s.taken) o = .fail →
      MStep p s (some .error) s.stop
  /-- Running past the last instruction is an error. -/
  | fellOff {s : Sys} {c : Ctx} {cs : CtxState} :
      s.Runnable c cs → p.code[cs.pc]? = none → MStep p s (some .error) s.stop
  /-- In a persistence domain, the outside may crash a running machine that keeps the guarantees. -/
  | crash {s : Sys} :
      p.persistent = true → ¬ s.Final → stepGuarantees p.ctDuration p.budget s.ref .crash →
      MStep p s (some (.visible .crash)) { s with ref := Step.apply s.ref .crash }
  /-- A crash in a state that would break a guarantee is an error. -/
  | crashRefused {s : Sys} :
      p.persistent = true → ¬ s.Final → ¬ stepGuarantees p.ctDuration p.budget s.ref .crash →
      MStep p s (some .error) s.stop

end Gabbro.Core.Model
