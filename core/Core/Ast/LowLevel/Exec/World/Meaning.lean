module

public import Core.Ast.LowLevel.Exec.World.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog

/-- Total meaning of a world form. A missing declaration, an undeclared entry, an absent saved
    context, a contract not proved inside the image or a conflicting physical binding all take the
    `none` branch: the program's `else` handler runs, and no world form halts. -/
def worldEvaluate {form : WorldForm} (tree : WorldTree form) (s : WorldState) : Option WorldResult :=
  match tree with
  | .monitorState name world width =>
      if 0 < width then some (.stateDeclared name world) else none
  | .monitorCall entry _ world _ =>
      if s.hasEntry entry = true && s.hasState world = true then some (.callAccepted entry world) else none
  | .returnToWorld world target _ _ =>
      if s.inMonitor = true && s.hasState world = true then some (.worldEntered world target) else none
  | .resumeWorld world _ _ =>
      if s.inMonitor = true then
        match s.saved with
        | some saved => some (.worldResumed world saved)
        | none => none
      else none
  | .protectPhysical region world _ =>
      if s.protectAdmitted region world = true then
        match s.regionBinding region with
        | some (_, span) => some (.memoryProtected region world span)
        | none => none
      else none
  | .provideEnvironment name _ contract _ =>
      if s.contractProved contract = true then some (.environmentProvided name contract) else none

/-- The declared specification of a world form is its value function; no registry entry may
    substitute another reading of the same tree. -/
def worldSpec (tree : WorldTree form) (s : WorldState) : Option WorldResult :=
  worldEvaluate tree s

theorem worldMeaning (tree : WorldTree form) (s : WorldState) :
    worldEvaluate tree s = worldSpec tree s := rfl

theorem worldEvaluate_total (tree : WorldTree form) (s : WorldState) :
    (worldEvaluate tree s).isSome = true ∨ worldEvaluate tree s = none := by
  cases h : worldEvaluate tree s with
  | none => exact Or.inr rfl
  | some _ => exact Or.inl rfl

/-- A successful form replaces only the field it names; a failed form leaves the frame untouched so
    the explicit else handler can take over. -/
def worldApply {form : WorldForm} (tree : WorldTree form) (s : WorldState) : WorldState :=
  match worldEvaluate tree s with
      | none => s
      | some result =>
          match result with
          | .stateDeclared name world => { s with declarations := (name, world) :: s.declarations }
          | .callAccepted _ world => { s with inMonitor := true, active := world }
          | .worldEntered world _ => { s with inMonitor := false, active := world }
          | .worldResumed world _ => { s with inMonitor := false, active := world, saved := none }
          | .memoryProtected region world span =>
              { s with installed := (region, world, span) :: s.installed }
          | .environmentProvided name contract =>
              { s with environments := (name, contract) :: s.environments }

theorem worldApply_else (tree : WorldTree form) (s : WorldState)
    (h : worldEvaluate tree s = none) : worldApply tree s = s := by
  unfold worldApply
  rw [h]

/-- The frame theorem: every world form preserves the contracts proved in the image and every
    protection already installed for a world. No form can silently drop a guarantee. -/
theorem worldApply_preserves (tree : WorldTree form) (s : WorldState) :
    (worldApply tree s).contracts = s.contracts ∧
      (∀ entry, entry ∈ s.installed → entry ∈ (worldApply tree s).installed) := by
  unfold worldApply
  cases h : worldEvaluate tree s with
  | none =>
      refine ⟨rfl, ?_⟩
      intro entry member
      exact member
  | some result =>
      cases result with
      | memoryProtected region world span =>
          refine ⟨rfl, ?_⟩
          intro entry member
          exact List.mem_cons_of_mem _ member
      | _ =>
          refine ⟨rfl, ?_⟩
          intro entry member
          exact member

/-- Isolation: a physical protection admitted by the checker is disjoint from every span another
    world already holds. The counterexample for a refusal is the conflicting region. -/
theorem worldEvaluate_protectPhysical (region : Identifier) (world : WorldKind)
    (otherwise : Identifier) (s : WorldState) :
    worldEvaluate (.protectPhysical region world otherwise) s =
      if s.protectAdmitted region world = true then
        match s.regionBinding region with
        | some (_, boundSpan) => some (.memoryProtected region world boundSpan)
        | none => none
      else none := by
  rfl

theorem world_protect_isolated (region : Identifier) (world : WorldKind) (otherwise : Identifier)
    (s : WorldState) (span : Strecke)
    (h : worldEvaluate (.protectPhysical region world otherwise) s =
      some (.memoryProtected region world span)) :
    ∀ other otherWorld otherSpan, (other, otherWorld, otherSpan) ∈ s.regions →
      other.val != region.val → otherWorld ≠ world → otherSpan.getrennt span := by
  rw [worldEvaluate_protectPhysical] at h
  by_cases admitted : s.protectAdmitted region world = true
  · simp only [admitted, if_true] at h
    obtain ⟨admittedSpan, binding, disjoint⟩ := WorldState.protectAdmitted_disjoint admitted
    cases bound : s.regionBinding region with
    | none =>
        have impossible : none = some (world, admittedSpan) := bound.symm.trans binding
        cases impossible
    | some pair =>
        rcases pair with ⟨boundWorld, boundSpan⟩
        rw [bound] at binding
        have pairs : (boundWorld, boundSpan) = (world, admittedSpan) := Option.some.inj binding
        have spanEqBound : admittedSpan = boundSpan := (congrArg Prod.snd pairs).symm
        simp only [bound, Option.some.injEq] at h
        have boundSpanEq : boundSpan = span := by
          cases h
          rfl
        subst boundSpanEq
        subst spanEqBound
        exact disjoint
  · simp only [admitted, Bool.false_eq_true, if_false] at h
    cases h

end Gabbro.Core.Ast.LowLevel
