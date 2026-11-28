module

public import Core.Ast.Aggregate.Runtime

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

def variantActual : (type : Option (Ty .value)) → Option Dynamisch → Option (Wert (type.getD .productEnd))
  | none, _value => some PUnit.unit
  | some type, value => value.bind (wertAls type)

def variantPayload : (type : Option (Ty .value)) → Wert (type.getD .productEnd) → Option Dynamisch
  | none, _value => none
  | some type, value => some ⟨type, value⟩

def variantCase : (types : List (Option (Ty .value))) → Wert (variantLayout types) → Nat × Option Dynamisch
  | [], value => Empty.elim value
  | head :: tail, value =>
    let sum : Sum (Wert (head.getD .productEnd)) (Wert (variantLayout tail)) := value
    match sum with
    | .inl payload => (0, variantPayload head payload)
    | .inr rest =>
      let (index, payload) := variantCase tail rest
      (index + 1, payload)

/-- Dispatch recovers both the selected arm and exactly its packed payload. -/
theorem variantCase_inject (cases : List (Option (Ty .value))) (index : Fin cases.length)
    (payload : Wert ((cases.get index).getD .productEnd)) :
    variantCase cases (variantInject cases index payload) =
      (index.val, variantPayload (cases.get index) payload) := by
  induction cases with
  | nil => exact Fin.elim0 index
  | cons head tail ih =>
    rcases index with ⟨n, bound⟩
    cases n with
    | zero => rfl
    | succ n =>
      have decoded := ih ⟨n, Nat.lt_of_succ_lt_succ bound⟩ payload
      simp only [variantCase, variantInject, decoded, Nat.succ_eq_add_one, List.get_eq_getElem,
        List.getElem_cons_succ]

end Gabbro.Core.Ast.Semantik
