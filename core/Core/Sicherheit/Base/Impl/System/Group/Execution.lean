module

public import Core.Sicherheit.Base.Impl.System.Group.CommonRef

/-
  Execution-state rules: `stateDecl`, `jump`, `jumpLong`, `entryDecl`. None of these has a
  counterpart in `Ref.Step`: `Ref.State` has no declared states, entries or privileges, and
  `Shared` has no field for them either. Their success is therefore a silent step (no event, no
  state change) and is marked as invisible to `Ref`; the needed reference extension is reported to
  the lead. The only decidable premise here is that the acting context is live and, for a jump,
  holds a handle to the target address space. The declaration of the jump target itself is not yet
  representable and is recorded as a gap, not silently assumed.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Group

open Gabbro.Core.Ref

/-- A state declaration by a live context. -/
structure StateDeclReq where
  c : Ref.Ctx

def stateDeclOk (s : BaseSystem) (p : StateDeclReq) : Prop :=
  Active s p.c

def stateDeclRule : GroupRule := fun s e t =>
  ∃ p : StateDeclReq, ruleFrom (fun u => stateDeclOk u p) none (fun u => u)
    ErrorKind.accessWithoutHandle s e t

def stateDeclCase : Prop := SilentRuleCase stateDeclOk stateDeclRule

theorem stateDecl_case : stateDeclCase := by
  exact silentRule_case (fun _ _ _ => Iff.rfl)

def stateDeclErrorIff : Prop :=
  RuleErrorIff stateDeclOk ErrorKind.accessWithoutHandle stateDeclRule

theorem stateDecl_errorIff : stateDeclErrorIff := by
  exact silentRule_errorIff (fun _ _ _ => Iff.rfl)

def stateDeclFrame : Prop := RuleFrame stateDeclRule

theorem stateDecl_frame : stateDeclFrame := by
  exact silentRule_frame (fun _ _ _ => Iff.rfl)

/-- A long jump uses the same premise; only the reach differs, which `Ref` cannot observe. -/
structure JumpReq where
  c : Ref.Ctx
  target : Nat
  space : Nat

def jumpOk (s : BaseSystem) (p : JumpReq) : Prop :=
  Active s p.c ∧ ∃ cap ∈ s.shared.held p.c, cap.loc = p.space

def jumpRule : GroupRule := fun s e t =>
  ∃ p : JumpReq, ruleFrom (fun u => jumpOk u p) none (fun u => u)
    ErrorKind.accessWithoutHandle s e t

def jumpCase : Prop := SilentRuleCase jumpOk jumpRule

theorem jump_case : jumpCase := by
  exact silentRule_case (fun _ _ _ => Iff.rfl)

def jumpErrorIff : Prop := RuleErrorIff jumpOk ErrorKind.accessWithoutHandle jumpRule

theorem jump_errorIff : jumpErrorIff := by
  exact silentRule_errorIff (fun _ _ _ => Iff.rfl)

def jumpFrame : Prop := RuleFrame jumpRule

theorem jump_frame : jumpFrame := by
  exact silentRule_frame (fun _ _ _ => Iff.rfl)

def jumpLongOk (s : BaseSystem) (p : JumpReq) : Prop := jumpOk s p

def jumpLongRule : GroupRule := fun s e t =>
  ∃ p : JumpReq, ruleFrom (fun u => jumpLongOk u p) none (fun u => u)
    ErrorKind.accessWithoutHandle s e t

def jumpLongCase : Prop := SilentRuleCase jumpLongOk jumpLongRule

theorem jumpLong_case : jumpLongCase := by
  exact silentRule_case (fun _ _ _ => Iff.rfl)

def jumpLongErrorIff : Prop :=
  RuleErrorIff jumpLongOk ErrorKind.accessWithoutHandle jumpLongRule

theorem jumpLong_errorIff : jumpLongErrorIff := by
  exact silentRule_errorIff (fun _ _ _ => Iff.rfl)

def jumpLongFrame : Prop := RuleFrame jumpLongRule

theorem jumpLong_frame : jumpLongFrame := by
  exact silentRule_frame (fun _ _ _ => Iff.rfl)

/-- An arrival entry declared by a live context. -/
structure EntryDeclReq where
  c : Ref.Ctx

def entryDeclOk (s : BaseSystem) (p : EntryDeclReq) : Prop :=
  Active s p.c

def entryDeclRule : GroupRule := fun s e t =>
  ∃ p : EntryDeclReq, ruleFrom (fun u => entryDeclOk u p) none (fun u => u)
    ErrorKind.accessWithoutHandle s e t

def entryDeclCase : Prop := SilentRuleCase entryDeclOk entryDeclRule

theorem entryDecl_case : entryDeclCase := by
  exact silentRule_case (fun _ _ _ => Iff.rfl)

def entryDeclErrorIff : Prop :=
  RuleErrorIff entryDeclOk ErrorKind.accessWithoutHandle entryDeclRule

theorem entryDecl_errorIff : entryDeclErrorIff := by
  exact silentRule_errorIff (fun _ _ _ => Iff.rfl)

def entryDeclFrame : Prop := RuleFrame entryDeclRule

theorem entryDecl_frame : entryDeclFrame := by
  exact silentRule_frame (fun _ _ _ => Iff.rfl)

end Gabbro.Core.Base.Impl.Group
