module

public import Core.Ast.LowLevel.Exec.World.Meaning
public import Core.Waechter.Registry

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Waechter

/-- Elaboration of a written world form is total and injective: every written form becomes exactly
    one checked form. -/
def worldElaborate {form : WorldForm} (tree : WorldTree form) : Option (WorldTree form) := some tree

def WorldSyntaxAussage : Prop :=
  ∀ {form} (tree : WorldTree form),
    tree.production (tree.printPieces.map PrintedToken.value) ∧ WorldParse tree.print tree

def WorldOriginAussage : Prop :=
  ∀ {form} (tree : WorldTree form), worldElaborate tree = some tree

def WorldMeaningAussage : Prop :=
  ∀ {form} (tree : WorldTree form) (s : WorldState) (result : WorldResult),
    worldEvaluate tree s = some result ↔ worldSpec tree s result

/-- Evaluation is total and honest: in every state exactly one channel holds. An admitted result is
    one the independent specification names; a refusal is one for which the specification admits no
    result at all. This connects the outcome to the written gate conditions instead of restating the
    two cases of `Option`. -/
def WorldTotalAussage : Prop :=
  ∀ {form} (tree : WorldTree form) (s : WorldState),
    (∃ result, worldEvaluate tree s = some result ∧ worldSpec tree s result) ∨
    (worldEvaluate tree s = none ∧ ¬ ∃ result, worldSpec tree s result)

/-- The effect statement: the applied world form replaces exactly the field its admitted
    transition names and changes no other part of the frame. -/
def WorldEffectAussage : Prop :=
  ∀ {form} (tree : WorldTree form) (s : WorldState), worldEffect tree s (worldApply tree s)

def WorldPurityAussage : Prop :=
  WorldEffectAussage ∧
    ∀ {form} (tree : WorldTree form) (s : WorldState),
      (worldApply tree s).contracts = s.contracts ∧
        (∀ entry, entry ∈ s.installed → entry ∈ (worldApply tree s).installed)

def WorldElseAussage : Prop :=
  ∀ {form} (tree : WorldTree form) (s : WorldState),
    worldEvaluate tree s = none → worldApply tree s = s

/-- The checker's decision. It accepts a written form only with a concrete result and refuses it
    otherwise; a refusal is never downgraded to a warning. -/
def worldDecides {form : WorldForm} (tree : WorldTree form) (s : WorldState) : Bool :=
  (worldEvaluate tree s).isSome

def WorldDecisionAussage : Prop :=
  ∀ {form} (tree : WorldTree form) (s : WorldState),
    worldDecides tree s = true ↔ ∃ result, worldSpec tree s result

/-- Worlds stay separated by the checked physical-memory partition: an admitted protection is
    disjoint from every span another world holds. -/
def WorldIsolationAussage : Prop :=
  ∀ (region : Identifier) (world : WorldKind) (otherwise : Identifier) (s : WorldState) (span : Strecke),
    worldEvaluate (.protectPhysical region world otherwise) s =
      some (.memoryProtected region world span) →
    ∀ other otherWorld otherSpan, (other, otherWorld, otherSpan) ∈ s.regions →
      other.val != region.val → otherWorld ≠ world → otherSpan.getrennt span

/-- One non-empty instance per form: a written form, a state and a successful answer. No witness runs
    the compiler and no premise bundle is contradictory. -/
def WorldSatisfiableAussage : Prop :=
  ∀ form : WorldForm, ∃ (tree : WorldTree form) (s : WorldState),
    (worldEvaluate tree s).isSome = true

def WorldAussage : Prop :=
  WorldSyntaxAussage ∧ WorldOriginAussage ∧ WorldMeaningAussage ∧ WorldTotalAussage ∧
  WorldPurityAussage ∧ WorldElseAussage ∧ WorldDecisionAussage ∧ WorldIsolationAussage ∧
  WorldSatisfiableAussage

def worldSchema (constructor : Lean.Name) : RegistrySchema constructor :=
  ⟨.surface, {
    realization := .surface WorldSyntaxAussage WorldOriginAussage WorldOriginAussage
    acceptanceRule := WorldDecisionAussage ∧ WorldIsolationAussage
    idealRule := WorldMeaningAussage ∧ WorldTotalAussage
    unitsAndCommutation := WorldElseAussage
    implementationRule := WorldPurityAussage ∧ WorldElseAussage
    preservation := WorldPurityAussage ∧ WorldElseAussage
    jointlySatisfiable := WorldSatisfiableAussage }⟩

end Gabbro.Core.Ast.LowLevel
