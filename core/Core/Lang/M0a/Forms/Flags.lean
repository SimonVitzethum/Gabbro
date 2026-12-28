module

public import Core.Trusted.Decl.Text

/-
  The thin forms of the second stage and one flag for each. A form that is off cannot be built: the constructors that
  carry forms (`Body.more`, `Item`, `Atom.more`, `HLine.more`) hold the proof that their form is on. So the closed
  lists have their last constructor now, and an accepted text has no instruction without a rule. Three forms are on
  (`Thin.on_cases`), `contexts`, `locks` and `ending`: the lowering writes their lines. To switch a form on, change
  its line in `Thin.on`; what still has no case for it stops compiling, at each use of `Thin.on_cases`.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The thin forms of the stage: `contexts` start, wait and stop; `waiting` for an answer without end; `locks`;
    `atomics`; `windows` for an outside party; `durable` memory; `secrets`; `keys`; the `order` of start; several
    `domains`; `time`; declared `bounds`; `sessions`; the `ending` of the entry: that it ends, and in how many steps. -/
inductive Thin where
  | contexts | waiting | locks | atomics | windows | durable | secrets | keys | order | domains | time | bounds
  | sessions | ending
  deriving DecidableEq, Repr

/-- Whether the stage has the form. -/
def Thin.on : Thin → Bool
  | .contexts => true
  | .waiting => false
  | .locks => true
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
  | .ending => true

theorem Thin.on_cases {t : Thin} (h : t.on = true) : t = .contexts ∨ t = .locks ∨ t = .ending := by
  cases t <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) | cases h

/-- The form a declaration of a core text belongs to, beyond those every header has. -/
def declThin : DeclLine → Option Thin
  | .constTime _ | .label .. => some .secrets
  | .privacy .. | .guess .. | .random .. | .release .. | .reveal .. | .opens _ => some .secrets
  | .budget .. | .share .. | .ends .. | .endless _ | .deterministic | .faults .. => some .bounds
  | .terminates _ | .expected .. => some .ending
  | .holdLimit .. => some .locks
  | .recover _ | .durable .. => some .durable
  | .protocol .. | .session .. => some .sessions
  | .device .. | .deviceBase _ => some .windows
  | .switch .. | .isolated _ => some .domains
  | .entry .. => some .contexts
  | .memLimit .. | .outside .. | .domain .. | .row _ | .level .. | .sends .. | .asks .. | .items _ | .os _
  | .channel .. => none

/-- The header has the declaration: its form is on, and a rule writes the line, which none does for `holdLimit` yet. -/
def declOn (d : DeclLine) : Bool := (declThin d).elim false fun t => t.on && t != .locks

end Gabbro.Core.Lang.M0a
