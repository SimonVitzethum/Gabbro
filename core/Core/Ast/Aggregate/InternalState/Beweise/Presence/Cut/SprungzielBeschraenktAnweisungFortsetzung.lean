/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/SprungzielBeschraenktAnweisungFortsetzung.lean
  Subject:   Statement, block, braced-block and arm jump targets stay inside
              their own code; back edges are valid. No definition, model or
              pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SprungzielBeschraenktAnweisung
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

private theorem szgArmsBranches {result scope allowed labels payloads}
    (tree : VariantArms result scope allowed labels payloads) :
    ∀ o ∈ (variantArms tree).branches.map Prod.fst, o ≤ (variantArms tree).body.code.length :=
  match tree with
  | .done => by
      simp only [variantArms, List.map_nil]
      intro o mem
      cases mem
  | .nullary _ _ body rest => by
      simp only [variantArms, MatchCode.prepend, List.map_cons, List.mem_cons, List.map_map,
        Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
      intro o mem
      rcases mem with rfl | mem
      · simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
      · rcases List.mem_map.mp mem with ⟨⟨o0, p0⟩, o0mem, hEq⟩
        have hle := szgArmsBranches rest o0 (List.mem_map.mpr ⟨⟨o0, p0⟩, o0mem, rfl⟩)
        simp only [Function.comp_apply, Prod.fst] at hEq
        rw [← hEq]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
  | .payload _ _ _ body rest => by
      simp only [variantArms, MatchCode.prepend, List.map_cons, List.mem_cons, List.map_map,
        Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
      intro o mem
      rcases mem with rfl | mem
      · simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
      · rcases List.mem_map.mp mem with ⟨⟨o0, p0⟩, o0mem, hEq⟩
        have hle := szgArmsBranches rest o0 (List.mem_map.mpr ⟨⟨o0, p0⟩, o0mem, rfl⟩)
        simp only [Function.comp_apply, Prod.fst] at hEq
        rw [← hEq]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
  | .wildcard body _ _ => by
      simp only [variantArms]
      intro o mem
      simp only [List.mem_map] at mem
      rcases mem with ⟨⟨o', p'⟩, o'mem, ho'⟩
      have ho : o' = 1 := congrArg Prod.fst (List.eq_of_mem_replicate o'mem)
      subst o
      subst o'
      cases body with
      | braces b =>
          simp only [bracedBlock, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
            List.length_append, List.length_singleton, Nat.add_zero]
          omega
termination_by structural tree


/-- Every static jump target of statement, block, braced-block or arm code stays
    inside that code and every back edge is valid. -/
theorem anweisungsZieleBeschraenkt :
    (∀ result before after (t : Stmt result before after),
      schnittZieleBeschraenkt (stmt t).code) ∧
    (∀ result before after (t : Block result before after),
      schnittZieleBeschraenkt (block t).code) ∧
    (∀ result before (t : BracedBlock result before),
      schnittZieleBeschraenkt (bracedBlock t).code) ∧
    (∀ result scope allowed labels payloads (t : VariantArms result scope allowed labels payloads),
      schnittZieleBeschraenkt (variantArms t).body.code) :=
  ⟨@szgStmt, @szgBlock, @szgBraced, @szgArms⟩

end Gabbro.Core.Ast.InternalState
