module

public import Core.Ast.LowLevel.Auswahl.Baum

/-
  Theorems for compile-time selection (L14): total resolution, finiteness of the declared
  configuration set, joint satisfiability of two configurations choosing different branches,
  and acceptance of a unit under every declared configuration.
-/
@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Auswahl

/-- Every configuration resolves every selection tree to exactly one value. -/
def ResolveAtTotalAussage (α : Type) : Prop :=
  ∀ (t : SelTree α) (c : Config),
    (∃ v : α, resolveAt t c = v) ∧ ∀ w : α, resolveAt t c = w → w = resolveAt t c

theorem resolveAt_total (α : Type) : ResolveAtTotalAussage α := by
  intro t c
  constructor
  · exact ⟨resolveAt t c, rfl⟩
  · intro w hw
    exact hw.symm

/-- The declared configurations form a finite, enumerated list. -/
def ConfigsFiniteAussage (α : Type) : Prop :=
  ∀ (E : SelUnit α), (Configs E).length = E.configs.length ∧
    ∀ c, c ∈ Configs E ↔ c ∈ E.configs

theorem configs_finite (α : Type) : ConfigsFiniteAussage α := by
  intro E
  exact ⟨rfl, fun _ => Iff.rfl⟩

/-- A unit with two configurations that select different branches is jointly satisfiable. -/
def SelectionErfuellbarAussage : Prop :=
  ∃ (E : SelUnit Bool) (cTrue cFalse : Config),
    cTrue ∈ Configs E ∧ cFalse ∈ Configs E ∧
    E.at cTrue = true ∧ E.at cFalse = false

theorem selection_erfuellbar : SelectionErfuellbarAussage := by
  let smp : Flag := ⟨"smp", .boolean, .bool true⟩
  let cTrue : Config := fun f => if f = smp then .bool true else f.default
  let cFalse : Config := fun f => if f = smp then .bool false else f.default
  let tree : SelTree Bool :=
    .selectItem (.atom smp (.bool true)) (.leaf true) (.leaf false)
  let E : SelUnit Bool :=
    { flags := [smp]
      configs := [cTrue, cFalse]
      configsWf := by
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · intro f hf
          simp only [List.mem_singleton] at hf
          subst f
          simp only [FlagDomain.contains, cTrue, if_pos, smp]
        · intro f hf
          simp only [List.mem_singleton] at hf
          subst f
          simp only [FlagDomain.contains, cFalse, if_pos, smp]
      tree := tree }
  refine ⟨E, cTrue, cFalse, ?_, ?_, ?_, ?_⟩
  · simp only [E, Configs, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or]
  · simp only [E, Configs, List.mem_cons, List.not_mem_nil, or_false, or_true, false_or, true_or]
  · rfl
  · rfl

section

variable {α : Type} (acc : α → Prop)

/-- Acceptance of a unit under every declared configuration: `AcceptedAllConfigs E :=
    ∀ c ∈ Configs E, acc (E.at c)`, with `acc` the existing acceptance relation. -/
def AcceptedAllConfigs (E : SelUnit α) : Prop :=
  ∀ c ∈ Configs E, acc (E.at c)

/-- Acceptance under every declared configuration is jointly satisfiable. -/
def AcceptedAllConfigsErfuellbarAussage : Prop :=
  ∃ (E : SelUnit α), AcceptedAllConfigs acc E

theorem acceptedAllConfigs_erfuellbar (witness : α) (hacc : acc witness) :
    AcceptedAllConfigsErfuellbarAussage acc := by
  let c : Config := fun _ => .bool true
  let E : SelUnit α :=
    { flags := []
      configs := [c]
      configsWf := by
        intro c' hc'
        simp only [List.mem_singleton] at hc'
        subst c'
        intro f hf
        simp only [List.not_mem_nil] at hf
      tree := .leaf witness }
  refine ⟨E, ?_⟩
  intro c' hc'
  simp only [E, Configs, List.mem_singleton] at hc'
  subst c'
  simpa only [E, SelUnit.at, resolveAt] using hacc

theorem AcceptedAllConfigs_satisfiable (witness : α) (hacc : acc witness) :
    AcceptedAllConfigsErfuellbarAussage acc :=
  acceptedAllConfigs_erfuellbar acc witness hacc

end

end Gabbro.Core.Ast.LowLevel.Auswahl
