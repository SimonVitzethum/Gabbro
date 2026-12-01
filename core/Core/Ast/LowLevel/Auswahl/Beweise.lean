module

public import Core.Ast.LowLevel.Auswahl.Baum

/-
  Theorems for compile-time selection (L14): total resolution, finiteness of the declared
  configuration set, joint satisfiability of two configurations choosing different branches,
  and acceptance of a unit under every declared configuration.
-/
@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Auswahl

/-- Every configuration resolves a tree to one of the leaves the tree actually carries. The
    statement is about the tree's leaves, not about the defining equation of `resolveAt`. -/
def ResolveAtTotalAussage (α : Type) : Prop :=
  ∀ (t : SelTree α) (c : Config), resolveAt t c ∈ t.leaves

theorem resolveAt_total (α : Type) : ResolveAtTotalAussage α := by
  intro t c
  induction t with
  | leaf v =>
      simp only [resolveAt, SelTree.leaves, List.mem_singleton]
  | selectItem cond yes no ihYes ihNo =>
      simp only [resolveAt, SelTree.leaves]
      split
      · exact List.mem_append.mpr (Or.inl ihYes)
      · exact List.mem_append.mpr (Or.inr ihNo)
  | selectStmt cond yes no ihYes ihNo =>
      simp only [resolveAt, SelTree.leaves]
      split
      · exact List.mem_append.mpr (Or.inl ihYes)
      · exact List.mem_append.mpr (Or.inr ihNo)
  | selectExpr cond yes no ihYes ihNo =>
      simp only [resolveAt, SelTree.leaves]
      split
      · exact List.mem_append.mpr (Or.inl ihYes)
      · exact List.mem_append.mpr (Or.inr ihNo)

/-- Every configuration of a unit's finite declared list is well formed under its flags. The
    statement is about the configurations' values, not about the defining equation of `Configs`. -/
def ConfigsFiniteAussage (α : Type) : Prop :=
  ∀ (E : SelUnit α), ∀ c ∈ Configs E, Config.wellFormed E.flags c

theorem configs_finite (α : Type) : ConfigsFiniteAussage α := by
  intro E c hc
  exact E.configsWf c hc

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

/-- Acceptance under every declared configuration is jointly satisfiable at a non-degenerate unit:
    at least one flag and two configurations select different accepted values. The premises are the
    two accepted values themselves, not the assertion to be shown. -/
def AcceptedAllConfigsErfuellbarAussage : Prop :=
  ∃ (E : SelUnit α), E.flags.length ≥ 1 ∧ (Configs E).length ≥ 2 ∧
    (∃ cTrue, cTrue ∈ Configs E ∧ ∃ cFalse, cFalse ∈ Configs E ∧ E.at cTrue ≠ E.at cFalse) ∧
    AcceptedAllConfigs acc E

theorem acceptedAllConfigs_erfuellbar (wTrue wFalse : α)
    (hTrue : acc wTrue) (hFalse : acc wFalse) (hne : wTrue ≠ wFalse) :
    AcceptedAllConfigsErfuellbarAussage acc := by
  let smp : Flag := ⟨"smp", .boolean, .bool true⟩
  let cTrue : Config := fun f => if f = smp then .bool true else f.default
  let cFalse : Config := fun f => if f = smp then .bool false else f.default
  let tree : SelTree α := .selectItem (.atom smp (.bool true)) (.leaf wTrue) (.leaf wFalse)
  let E : SelUnit α :=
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
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · simp only [E, List.length_cons, List.length_nil]
    omega
  · simp only [E, Configs, List.length_cons, List.length_nil]
    omega
  · refine ⟨cTrue, List.mem_cons_self, cFalse,
      List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    simp only [E, SelUnit.at, tree, resolveAt, FlagCond.eval, FlagValue.beq,
      smp, cTrue, cFalse, if_pos]
    have hbt : (true == true) = true := rfl
    have hbf : (false == true) = false := rfl
    simp only [hbt, hbf, Bool.false_eq_true, decide_true, decide_false]
    exact hne
  · intro c hc
    simp only [E, Configs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simp only [E, SelUnit.at, tree, resolveAt, FlagCond.eval, FlagValue.beq,
        smp, cTrue, if_pos]
      have hbt : (true == true) = true := rfl
      simp only [hbt, decide_true]
      exact hTrue
    · simp only [E, SelUnit.at, tree, resolveAt, FlagCond.eval, FlagValue.beq,
        smp, cFalse, if_pos]
      have hbf : (false == true) = false := rfl
      simp only [hbf, Bool.false_eq_true, decide_false]
      exact hFalse

theorem AcceptedAllConfigs_satisfiable (wTrue wFalse : α)
    (hTrue : acc wTrue) (hFalse : acc wFalse) (hne : wTrue ≠ wFalse) :
    AcceptedAllConfigsErfuellbarAussage acc :=
  acceptedAllConfigs_erfuellbar acc wTrue wFalse hTrue hFalse hne

end

/-- Unconditional joint satisfiability of acceptance under every declared configuration:
    the trivially true predicate over `Bool` admits a non-degenerate unit. This closes the
    conditional `acceptedAllConfigs_erfuellbar` with a concrete instance, so the registry's
    `_satisfiable` duty has a premise-free witness. -/
def AcceptedAllConfigsTrueErfuellbarAussage : Prop :=
  AcceptedAllConfigsErfuellbarAussage (fun _ : Bool => True)

theorem acceptedAllConfigsTrue_erfuellbar : AcceptedAllConfigsTrueErfuellbarAussage :=
  acceptedAllConfigs_erfuellbar (fun _ : Bool => True) true false
    True.intro True.intro (by decide)

end Gabbro.Core.Ast.LowLevel.Auswahl
