module

public import Core.Annahme.Klausel.Vertrag.Pruefung
public import Core.Ast.Program.Progress

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vertrag

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme.Klausel
open Vc

/-- The ensures data of the named function: parameter count with the
    requires/ensures pair and its condition, walked in parallel with the collector. -/
def suchtGibt : UnitBody before after → Identifier → Option (Nat × Formula × Formula × VC)
  | .done, _ => none
  | .step (.function name _ params _ _ _ body _ _ _ vertrag) rest, target =>
      if name.val == target.val then
        if vertragLeer vertrag then suchtGibt rest target
        else
          match brauchtFormel params vertrag, gibtFormel params vertrag with
          | some braucht, some gibt =>
              match gibtVC params body braucht gibt with
              | none => none
              | some vc => some (params.length, braucht, gibt, vc)
          | _, _ => none
      else suchtGibt rest target
  | .step (.asyncFunction args) rest, target =>
      if args.1.name.val == target.val then
        if vertragLeer args.1.vertrag then suchtGibt rest target
        else
          match brauchtFormel args.1.parameters args.1.vertrag,
              gibtFormel args.1.parameters args.1.vertrag with
          | some braucht, some gibt =>
              match gibtVC args.1.parameters args.1.body braucht gibt with
              | none => none
              | some vc => some (args.1.parameters.length, braucht, gibt, vc)
          | _, _ => none
      else suchtGibt rest target
  | .step (.constant ..) rest, target | .step (.record ..) rest, target
  | .step (.tagged ..) rest, target | .step (.table ..) rest, target
  | .step (.effectGroup ..) rest, target | .step (.environment ..) rest, target =>
      suchtGibt rest target

/-- A found ensures condition is among the collected ones. -/
theorem suchtGibt_mem {before after : Scope} (u : UnitBody before after) (out : List VC)
    (hout : gibtVCsGehen u = some out) (target : Identifier)
    (n : Nat) (braucht gibt : Formula) (vc : VC)
    (hsucht : suchtGibt u target = some (n, braucht, gibt, vc)) : vc ∈ out := by
  revert out hout hsucht
  induction u with
  | done =>
      intro out hout hsucht
      simp only [suchtGibt] at hsucht
      cases hsucht
  | step d rest' ih =>
      intro out hout hsucht
      cases d with
      | function name _ params _ _ _ body _ _ _ vertrag =>
          by_cases hmatch : (name.val == target.val) = true
          · simp only [suchtGibt] at hsucht
            rw [if_pos hmatch] at hsucht
            by_cases hleer : (vertragLeer vertrag) = true
            · rw [if_pos hleer] at hsucht
              cases htail : gibtVCsGehen rest' with
              | none =>
                  simp only [gibtVCsGehen, htail] at hout
                  cases hout
              | some tail =>
                  simp only [gibtVCsGehen, htail] at hout
                  rw [if_pos hleer] at hout
                  obtain rfl := Option.some_inj.mp hout
                  exact ih tail htail hsucht
            · rw [if_neg hleer] at hsucht
              cases hb : brauchtFormel params vertrag with
              | none =>
                  simp only [hb] at hsucht
                  cases hsucht
              | some braucht' =>
                  cases hg : gibtFormel params vertrag with
                  | none =>
                      simp only [hb, hg] at hsucht
                      cases hsucht
                  | some gibt' =>
                      simp only [hb, hg] at hsucht
                      cases hv : gibtVC params body braucht' gibt' with
                      | none =>
                          simp only [hv] at hsucht
                          cases hsucht
                      | some vc' =>
                          simp only [hv] at hsucht
                          obtain ⟨rfl, rfl, rfl, rfl⟩ := Option.some_inj.mp hsucht
                          cases htail : gibtVCsGehen rest' with
                          | none =>
                              simp only [gibtVCsGehen, htail] at hout
                              cases hout
                          | some tail =>
                              simp only [gibtVCsGehen, htail, if_neg hleer, hb, hg, hv] at hout
                              obtain rfl := Option.some_inj.mp hout
                              exact List.mem_cons.mpr (Or.inl rfl)
          · simp only [suchtGibt] at hsucht
            rw [if_neg hmatch] at hsucht
            cases htail : gibtVCsGehen rest' with
            | none =>
                simp only [gibtVCsGehen, htail] at hout
                cases hout
            | some tail =>
                try rw [htail] at h
                try dsimp only [] at h
                have hsub : ∀ x ∈ tail, x ∈ out := by
                  intro x hmem
                  simp only [gibtVCsGehen, htail] at hout
                  by_cases hleer : (vertragLeer vertrag) = true
                  · rw [if_pos hleer] at hout
                    obtain rfl := Option.some_inj.mp hout
                    exact hmem
                  · rw [if_neg hleer] at hout
                    cases hb : brauchtFormel params vertrag with
                    | none =>
                        simp only [hb] at hout
                        cases hout
                    | some braucht' =>
                        cases hg : gibtFormel params vertrag with
                        | none =>
                            simp only [hb, hg] at hout
                            cases hout
                        | some gibt' =>
                            cases hv : gibtVC params body braucht' gibt' with
                            | none =>
                                simp only [hb, hg, hv] at hout
                                cases hout
                            | some vc' =>
                                simp only [hb, hg, hv] at hout
                                obtain rfl := Option.some_inj.mp hout
                                exact List.mem_cons.mpr (Or.inr hmem)
                exact hsub _ (ih tail htail hsucht)
      | asyncFunction args =>
          by_cases hmatch : (args.1.name.val == target.val) = true
          · simp only [suchtGibt] at hsucht
            rw [if_pos hmatch] at hsucht
            by_cases hleer : (vertragLeer args.1.vertrag) = true
            · rw [if_pos hleer] at hsucht
              cases htail : gibtVCsGehen rest' with
              | none =>
                  simp only [gibtVCsGehen, htail] at hout
                  cases hout
              | some tail =>
                  simp only [gibtVCsGehen, htail] at hout
                  rw [if_pos hleer] at hout
                  obtain rfl := Option.some_inj.mp hout
                  exact ih tail htail hsucht
            · rw [if_neg hleer] at hsucht
              cases hb : brauchtFormel args.1.parameters args.1.vertrag with
              | none =>
                  simp only [hb] at hsucht
                  cases hsucht
              | some braucht' =>
                  cases hg : gibtFormel args.1.parameters args.1.vertrag with
                  | none =>
                      simp only [hb, hg] at hsucht
                      cases hsucht
                  | some gibt' =>
                      simp only [hb, hg] at hsucht
                      cases hv : gibtVC args.1.parameters args.1.body braucht' gibt' with
                      | none =>
                          simp only [hv] at hsucht
                          cases hsucht
                      | some vc' =>
                          simp only [hv] at hsucht
                          obtain ⟨rfl, rfl, rfl, rfl⟩ := Option.some_inj.mp hsucht
                          cases htail : gibtVCsGehen rest' with
                          | none =>
                              simp only [gibtVCsGehen, htail] at hout
                              cases hout
                          | some tail =>
                              simp only [gibtVCsGehen, htail, if_neg hleer, hb, hg, hv] at hout
                              obtain rfl := Option.some_inj.mp hout
                              exact List.mem_cons.mpr (Or.inl rfl)
          · simp only [suchtGibt] at hsucht
            rw [if_neg hmatch] at hsucht
            cases htail : gibtVCsGehen rest' with
            | none =>
                simp only [gibtVCsGehen, htail] at hout
                cases hout
            | some tail =>
                try rw [htail] at h
                try dsimp only [] at h
                have hsub : ∀ x ∈ tail, x ∈ out := by
                  intro x hmem
                  simp only [gibtVCsGehen, htail] at hout
                  by_cases hleer : (vertragLeer args.1.vertrag) = true
                  · rw [if_pos hleer] at hout
                    obtain rfl := Option.some_inj.mp hout
                    exact hmem
                  · rw [if_neg hleer] at hout
                    cases hb : brauchtFormel args.1.parameters args.1.vertrag with
                    | none =>
                        simp only [hb] at hout
                        cases hout
                    | some braucht' =>
                        cases hg : gibtFormel args.1.parameters args.1.vertrag with
                        | none =>
                            simp only [hb, hg] at hout
                            cases hout
                        | some gibt' =>
                            cases hv : gibtVC args.1.parameters args.1.body braucht' gibt' with
                            | none =>
                                simp only [hb, hg, hv] at hout
                                cases hout
                            | some vc' =>
                                simp only [hb, hg, hv] at hout
                                obtain rfl := Option.some_inj.mp hout
                                exact List.mem_cons.mpr (Or.inr hmem)
                exact hsub _ (ih tail htail hsucht)
      | constant | record | tagged | table | effectGroup | environment =>
          simp only [suchtGibt] at hsucht
          simp only [gibtVCsGehen] at hout
          exact ih out hout hsucht

end Gabbro.Core.Annahme.Klausel.Vertrag
