module

public import Core.Trusted.Decl.Text

/-
  The thin forms of the second stage and one flag for each. A form that is off cannot be built: the constructors
  that carry forms (`Body.more`, `Item`, `Atom.more`, `HLine.more`) hold the proof that their form is on. So the closed
  lists have their last constructor now, a proof about a form that is off is `Thin.off`, and an accepted text has no
  instruction without a rule. To switch a form on, change its line in `Thin.on`; what still has no case for it stops
  compiling, at each use of `Thin.off`, `Form.off`, `ItemKind.off`, `Extra.off` and `declOff`.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The thin forms of the stage: `contexts` start, wait and stop; `waiting` for an answer without end; `locks`;
    `atomics`; `windows` for an outside party; `durable` memory; `secrets`; `keys`; the `order` of start; several
    `domains`; `time`; declared `bounds`; `sessions`. -/
inductive Thin where
  | contexts | waiting | locks | atomics | windows | durable | secrets | keys | order | domains | time | bounds
  | sessions
  deriving DecidableEq, Repr

/-- Whether the stage has the form. -/
def Thin.on : Thin → Bool
  | .contexts => false
  | .waiting => false
  | .locks => false
  | .atomics => false
  | .windows => false
  | .durable => false
  | .secrets => false
  | .keys => false
  | .order => false
  | .domains => false
  | .time => false
  | .bounds => false
  | .sessions => false

theorem Thin.off (t : Thin) : ¬ t.on = true := by cases t <;> exact Bool.false_ne_true

/-- The form a declaration of a core text belongs to, beyond those every header has. -/
def declThin : DeclLine → Option Thin
  | .constTime _ | .label .. => some .secrets
  | .privacy .. | .guess .. | .random .. | .release .. | .reveal .. | .openFrequency => some .secrets
  | .budget .. | .share .. | .expected .. | .ends .. | .terminates _ | .deterministic | .faults .. => some .bounds
  | .holdLimit .. => some .locks
  | .recover _ | .durable .. => some .durable
  | .protocol .. | .session .. => some .sessions
  | .device .. | .deviceBase _ => some .windows
  | .switch .. | .isolated _ => some .domains
  | .entry .. => some .contexts
  | .memLimit .. | .outside .. | .domain .. | .row _ | .level .. | .sends .. | .asks .. | .os _ | .channel .. => none

/-- The form of the declaration is on. -/
def declOn (d : DeclLine) : Bool := (declThin d).elim false Thin.on

theorem declOff (d : DeclLine) : ¬ declOn d = true := by
  unfold declOn
  cases declThin d with
  | none => exact Bool.false_ne_true
  | some t => exact t.off

end Gabbro.Core.Lang.M0a
