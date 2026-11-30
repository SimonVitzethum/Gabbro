module

public import Core.Sicherheit.Base.Impl.System.Group.CommonRef
public import Core.Sicherheit.Base.Impl.Satisfiable
public import Core.Sicherheit.Ref.Properties2

/-
  Execution-state rules: `stateDecl` and `entryDecl` declare a jump target with `Ref.Step.declare`;
  `jump` and `jumpLong` jump to a declared target with `Ref.Step.jump`. The jump premise includes that
  the target is on record in the reference state, so `Ref.jumpDeclaredAt` follows. Privileges and
  reach remain outside `Ref.State` and are not invented here.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Group

open Gabbro.Core.Ref

/-- A state declaration by a live context. -/
structure StateDeclReq where
  c : Ref.Ctx
  state : Nat

def stateDeclOk (s : BaseSystem) (p : StateDeclReq) : Prop :=
  Active s p.c

def stateDeclStep (p : StateDeclReq) : Ref.Step := Ref.Step.declare p.c p.state

def stateDeclRule : GroupRule := fun s e t =>
  ∃ p : StateDeclReq, ruleFrom (fun u => stateDeclOk u p) (some (stateDeclStep p))
    (fun u => applyStep u (stateDeclStep p)) ErrorKind.accessWithoutHandle s e t

def stateDeclCase : Prop := StepRuleCase stateDeclOk stateDeclStep stateDeclRule

theorem stateDecl_case : stateDeclCase := by
  exact stepRule_case (fun _ _ _ => by
    simp only [stateDeclStep, RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt, Ref.leakFreeAt,
      Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt, and_self])
    (fun _ _ _ => Iff.rfl)

def stateDeclErrorIff : Prop :=
  RuleErrorIff stateDeclOk ErrorKind.accessWithoutHandle stateDeclRule

theorem stateDecl_errorIff : stateDeclErrorIff := by
  exact stepRule_errorIff (fun _ _ _ => Iff.rfl)

def stateDeclFrame : Prop := RuleFrame stateDeclRule

theorem stateDecl_frame : stateDeclFrame := by
  exact stepRule_frame (fun _ _ _ => Iff.rfl)

/-- The parameters of a jump. -/
structure JumpReq where
  c : Ref.Ctx
  target : Nat
  space : Nat

/-- A jump needs a live context, a handle to the target space and a previously declared target. -/
def jumpOk (s : BaseSystem) (p : JumpReq) : Prop :=
  Active s p.c ∧ ∃ cap ∈ s.shared.held p.c, cap.loc = p.space ∧ p.target ∈ s.toRef.declared

def jumpStep (p : JumpReq) : Ref.Step := Ref.Step.jump p.c p.target

theorem jump_declared (s : BaseSystem) (p : JumpReq) (h : jumpOk s p) :
    Ref.jumpDeclaredAt s.toRef (jumpStep p) := by
  rcases h with ⟨_, _, _, _, hdecl⟩
  simp only [jumpStep, Ref.jumpDeclaredAt]
  exact hdecl

def jumpRule : GroupRule := fun s e t =>
  ∃ p : JumpReq, ruleFrom (fun u => jumpOk u p) (some (jumpStep p))
    (fun u => applyStep u (jumpStep p)) ErrorKind.accessWithoutHandle s e t

def jumpCase : Prop := StepRuleCase jumpOk jumpStep jumpRule

theorem jump_case : jumpCase := by
  exact stepRule_case (fun _ _ _ => by
    simp only [jumpStep, RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt, Ref.leakFreeAt,
      Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt, and_self])
    (fun _ _ _ => Iff.rfl)

/-- The jump premise implies the reference jump-declaration guarantee. -/
def JumpDeclaredAussage : Prop :=
  ∀ s e t, jumpRule s e t →
    (∃ p : JumpReq, jumpOk s p ∧ Ref.jumpDeclaredAt s.toRef (jumpStep p)) ∨
    (e = some (.error ErrorKind.accessWithoutHandle) ∧ t = s)

theorem jump_declared_aussage : JumpDeclaredAussage := by
  intro s e t hr
  rcases hr with ⟨p, hp | hp⟩
  · exact Or.inl ⟨p, hp.1, jump_declared s p hp.1⟩
  · exact Or.inr ⟨hp.2.1, hp.2.2⟩

def jumpErrorIff : Prop := RuleErrorIff jumpOk ErrorKind.accessWithoutHandle jumpRule

theorem jump_errorIff : jumpErrorIff := by
  exact stepRule_errorIff (fun _ _ _ => Iff.rfl)

def jumpFrame : Prop := RuleFrame jumpRule

theorem jump_frame : jumpFrame := by
  exact stepRule_frame (fun _ _ _ => Iff.rfl)

def jumpLongOk (s : BaseSystem) (p : JumpReq) : Prop := jumpOk s p

def jumpLongStep (p : JumpReq) : Ref.Step := jumpStep p

def jumpLongRule : GroupRule := fun s e t =>
  ∃ p : JumpReq, ruleFrom (fun u => jumpLongOk u p) (some (jumpLongStep p))
    (fun u => applyStep u (jumpLongStep p)) ErrorKind.accessWithoutHandle s e t

def jumpLongCase : Prop := StepRuleCase jumpLongOk jumpLongStep jumpLongRule

theorem jumpLong_case : jumpLongCase := by
  exact stepRule_case (fun _ _ _ => by
    simp only [jumpLongStep, jumpStep, RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt,
      Ref.leakFreeAt, Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt,
      and_self])
    (fun _ _ _ => Iff.rfl)

def jumpLongErrorIff : Prop :=
  RuleErrorIff jumpLongOk ErrorKind.accessWithoutHandle jumpLongRule

theorem jumpLong_errorIff : jumpLongErrorIff := by
  exact stepRule_errorIff (fun _ _ _ => Iff.rfl)

def jumpLongFrame : Prop := RuleFrame jumpLongRule

theorem jumpLong_frame : jumpLongFrame := by
  exact stepRule_frame (fun _ _ _ => Iff.rfl)

/-- An arrival entry declared by a live context. -/
structure EntryDeclReq where
  c : Ref.Ctx
  state : Nat

def entryDeclOk (s : BaseSystem) (p : EntryDeclReq) : Prop :=
  Active s p.c

def entryDeclStep (p : EntryDeclReq) : Ref.Step := Ref.Step.declare p.c p.state

def entryDeclRule : GroupRule := fun s e t =>
  ∃ p : EntryDeclReq, ruleFrom (fun u => entryDeclOk u p) (some (entryDeclStep p))
    (fun u => applyStep u (entryDeclStep p)) ErrorKind.accessWithoutHandle s e t

def entryDeclCase : Prop := StepRuleCase entryDeclOk entryDeclStep entryDeclRule

theorem entryDecl_case : entryDeclCase := by
  exact stepRule_case (fun _ _ _ => by
    simp only [entryDeclStep, RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt, Ref.leakFreeAt,
      Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt, and_self])
    (fun _ _ _ => Iff.rfl)

def entryDeclErrorIff : Prop :=
  RuleErrorIff entryDeclOk ErrorKind.accessWithoutHandle entryDeclRule

theorem entryDecl_errorIff : entryDeclErrorIff := by
  exact stepRule_errorIff (fun _ _ _ => Iff.rfl)

def entryDeclFrame : Prop := RuleFrame entryDeclRule

theorem entryDecl_frame : entryDeclFrame := by
  exact stepRule_frame (fun _ _ _ => Iff.rfl)

/-- The declaration and jump premises are jointly satisfiable: a context declares a target and then
    jumps to it with a held handle. -/
theorem execution_erfuellbar :
    (∃ (s : BaseSystem) (p : StateDeclReq), stateDeclOk s p) ∧
    (∃ (s : BaseSystem) (p : JumpReq), jumpOk s p) := by
  let cap : Ref.Cap := { loc := 10, gen := 0, write := true }
  let s : BaseSystem :=
    { contexts := fun c => if c = 0 then some c0 else none
      domain := fun c => c
      status := fun _ => .running
      shared := { (Shared.empty (fun c => c)) with
        held := fun c => if c = 0 then [cap] else []
        declared := [7] } }
  constructor
  · refine ⟨s, ⟨0, 7⟩, ?_⟩
    refine ⟨?_, ?_⟩
    · change (if (0 : Nat) = 0 then some c0 else none) ≠ none
      rw [if_pos rfl]
      exact Option.some_ne_none c0
    · rfl
  · refine ⟨s, ⟨0, 7, 10⟩, ?_⟩
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · change (if (0 : Nat) = 0 then some c0 else none) ≠ none
        rw [if_pos rfl]
        exact Option.some_ne_none c0
      · rfl
    · refine ⟨cap, ?_, rfl, ?_⟩
      · simp only [s, cap, if_pos, List.mem_singleton]
      · simp only [s, BaseSystem.toRef, List.mem_singleton]
end Gabbro.Core.Base.Impl.Group
