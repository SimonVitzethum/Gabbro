module

public import Core.Trusted.Model.Program

/-
  The state of the model machine: the reference state `Ref.State`, which every visible step changes
  exactly as `Ref.Step.apply` does, and beside it the control of each context, which `Ref` does not
  see. A stopped machine (`halted`) is the result of an error step and makes no further step.
-/

@[expose] public section

namespace Gabbro.Core.Model

open Gabbro.Core.Ref

/-- The control of one context: its next instruction, its number, handle and message registers, the
    handles given to it and not yet taken, and whether it has ended. -/
structure CtxState where
  pc : Nat
  regs : Nat → Nat
  caps : Nat → Option Cap
  msgs : Nat → Option Msg
  inbox : List Cap
  done : Bool

/-- A fresh context starting at instruction `entry`: all registers zero or empty. -/
def CtxState.start (entry : Nat) : CtxState where
  pc := entry
  regs := fun _ => 0
  caps := fun _ => none
  msgs := fun _ => none
  inbox := []
  done := false

/-- The value of an operand in a context. -/
def Val.eval (cs : CtxState) : Val → Nat
  | .imm n => n
  | .reg r => cs.regs r

/-- The state of the model machine: the reference state, the control of every started context, the
    name the next spawned context gets, whether an error step stopped the machine, and how many
    answers of the outside were taken. -/
structure Sys where
  ref : State
  ctxs : Ctx → Option CtxState
  next : Ctx
  halted : Bool
  taken : Nat

/-- The start of a program: the empty reference state with the declared barrier groups and every
    context in domain `dom0`, context `0` at instruction `0`, nothing else started. -/
def Sys.init (p : Program) : Sys where
  ref := { State.empty (fun _ => p.dom0) with groupMembers := p.groups }
  ctxs := upd (fun _ => none) 0 (some (CtxState.start 0))
  next := 1
  halted := false
  taken := 0

/-- A final state: an error stopped the machine, or every started context (numbered below `next`)
    has ended. -/
def Sys.Final (s : Sys) : Prop :=
  s.halted = true ∨ ∀ c, c < s.next → ∀ cs, s.ctxs c = some cs → cs.done = true

/-- Context `c` may act: the machine runs and `c` is started (numbered below `next`) and not ended. -/
def Sys.Runnable (s : Sys) (c : Ctx) (cs : CtxState) : Prop :=
  s.halted = false ∧ s.ctxs c = some cs ∧ cs.done = false ∧ c < s.next

end Gabbro.Core.Model
