module

public import Core.Annahme.Klausel.Vertrag.Pruefung

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vertrag

open Gabbro.Core.Ast
open Vc

/-- The full ensures data of the named function: parameter count, body-end
    surplus, requires/ensures pair and its condition, walked in parallel with
    the collector. The surplus `k` is the body's end length above the entry
    scope; the checker postcondition is shifted by it. The condition itself is
    exactly the collector's `gibtVC` result. -/
def suchtVoll : UnitBody before after → Identifier → Option (Nat × Nat × Formula × Formula × VC)
  | .done, _ => none
  | .step (.function name _ parameters _ _ _ body _ _ _ vertrag) rest, target =>
      if name.val == target.val then
        if vertragLeer vertrag then suchtVoll rest target
        else
          match brauchtFormel parameters vertrag, gibtFormel parameters vertrag with
          | some braucht, some gibt =>
              match gibtVC parameters body braucht gibt with
              | none => none
              | some vc =>
                  let k := bracedEndLen body.toBase - (functionScope before parameters).length
                  some (parameters.length, k, braucht, gibt, vc)
          | _, _ => none
      else suchtVoll rest target
  | .step (.asyncFunction args) rest, target =>
      if args.1.name.val == target.val then
        if vertragLeer args.1.vertrag then suchtVoll rest target
        else
          match brauchtFormel args.1.parameters args.1.vertrag,
              gibtFormel args.1.parameters args.1.vertrag with
          | some braucht, some gibt =>
              match gibtVC args.1.parameters args.1.body braucht gibt with
              | none => none
              | some vc =>
                  let k := bracedEndLen args.1.body.toBase -
                    (functionScope before args.1.parameters).length
                  some (args.1.parameters.length, k, braucht, gibt, vc)
          | _, _ => none
      else suchtVoll rest target
  | .step (.constant ..) rest, target | .step (.record ..) rest, target
  | .step (.tagged ..) rest, target | .step (.table ..) rest, target
  | .step (.effectGroup ..) rest, target | .step (.environment ..) rest, target =>
      suchtVoll rest target

/-- A found full ensures condition is among the collected ones. -/
theorem suchtVoll_mem {before after : Scope} (u : UnitBody before after) (out : List VC)
    (hout : gibtVCsGehen u = some out) (target : Identifier)
    (n k : Nat) (braucht gibt : Formula) (vc : VC)
    (hsucht : suchtVoll u target = some (n, k, braucht, gibt, vc)) : vc ∈ out := by
  revert out hout hsucht
  induction u with
  | done =>
      intro out hout hsucht
      simp only [suchtVoll] at hsucht
      cases hsucht
  | step d rest' ih =>
      intro out hout hsucht
      cases d with
      | function name _ parameters _ _ _ body _ _ _ vertrag =>
          by_cases hmatch : (name.val == target.val) = true
          · simp only [suchtVoll] at hsucht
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
              cases hb : brauchtFormel parameters vertrag with
              | none =>
                  simp only [hb] at hsucht
                  cases hsucht
              | some braucht' =>
                  cases hg : gibtFormel parameters vertrag with
                  | none =>
                      simp only [hb, hg] at hsucht
                      cases hsucht
                  | some gibt' =>
                      simp only [hb, hg] at hsucht
                      cases hv : gibtVC parameters body braucht' gibt' with
                      | none =>
                          simp only [hv] at hsucht
                          cases hsucht
                      | some vc' =>
                          simp only [hv] at hsucht
                          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Option.some_inj.mp hsucht
                          cases htail : gibtVCsGehen rest' with
                          | none =>
                              simp only [gibtVCsGehen, htail] at hout
                              cases hout
                          | some tail =>
                              simp only [gibtVCsGehen, htail, if_neg hleer, hb, hg, hv] at hout
                              obtain rfl := Option.some_inj.mp hout
                              exact List.mem_cons.mpr (Or.inl rfl)
          · simp only [suchtVoll] at hsucht
            rw [if_neg hmatch] at hsucht
            cases htail : gibtVCsGehen rest' with
            | none =>
                simp only [gibtVCsGehen, htail] at hout
                cases hout
            | some tail =>
                have hsub : ∀ x ∈ tail, x ∈ out := by
                  intro x hmem
                  simp only [gibtVCsGehen, htail] at hout
                  by_cases hleer : (vertragLeer vertrag) = true
                  · rw [if_pos hleer] at hout
                    obtain rfl := Option.some_inj.mp hout
                    exact hmem
                  · rw [if_neg hleer] at hout
                    cases hb : brauchtFormel parameters vertrag with
                    | none =>
                        simp only [hb] at hout
                        cases hout
                    | some braucht' =>
                        cases hg : gibtFormel parameters vertrag with
                        | none =>
                            simp only [hb, hg] at hout
                            cases hout
                        | some gibt' =>
                            simp only [hb, hg] at hout
                            cases hv : gibtVC parameters body braucht' gibt' with
                            | none =>
                                simp only [hv] at hout
                                cases hout
                            | some vc' =>
                                simp only [hv] at hout
                                obtain rfl := Option.some_inj.mp hout
                                exact List.mem_cons.mpr (Or.inr hmem)
                exact hsub _ (ih tail htail hsucht)
      | asyncFunction args =>
          by_cases hmatch : (args.1.name.val == target.val) = true
          · simp only [suchtVoll] at hsucht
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
                          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Option.some_inj.mp hsucht
                          cases htail : gibtVCsGehen rest' with
                          | none =>
                              simp only [gibtVCsGehen, htail] at hout
                              cases hout
                          | some tail =>
                              simp only [gibtVCsGehen, htail, if_neg hleer, hb, hg, hv] at hout
                              obtain rfl := Option.some_inj.mp hout
                              exact List.mem_cons.mpr (Or.inl rfl)
          · simp only [suchtVoll] at hsucht
            rw [if_neg hmatch] at hsucht
            cases htail : gibtVCsGehen rest' with
            | none =>
                simp only [gibtVCsGehen, htail] at hout
                cases hout
            | some tail =>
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
                            simp only [hb, hg] at hout
                            cases hv : gibtVC args.1.parameters args.1.body braucht' gibt' with
                            | none =>
                                simp only [hv] at hout
                                cases hout
                            | some vc' =>
                                simp only [hv] at hout
                                obtain rfl := Option.some_inj.mp hout
                                exact List.mem_cons.mpr (Or.inr hmem)
                exact hsub _ (ih tail htail hsucht)
      | constant | record | tagged | table | effectGroup | environment =>
          simp only [suchtVoll] at hsucht
          simp only [gibtVCsGehen] at hout
          exact ih out hout hsucht

end Gabbro.Core.Annahme.Klausel.Vertrag
