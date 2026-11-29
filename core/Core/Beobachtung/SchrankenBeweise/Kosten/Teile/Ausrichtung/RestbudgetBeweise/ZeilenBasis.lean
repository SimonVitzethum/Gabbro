module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restprofil
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RufProfil

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The first slot of a straight-line reservation followed by further rows. -/
private theorem erste_vor_append (tail : KostenRestZeile) {n : Nat} (pos : 0 < n)
    (extra : List KostenRestZeile) :
    ((tail.vor n) ++ extra)[0]? = some (tail.zahle n) := by
  rw [List.getElem?_append_left (by rw [kostenRestZeile_vor_laenge]; exact pos)]
  simp only [KostenRestZeile.vor, List.getElem?_map, List.getElem?_range pos, Option.map_some, Nat.sub_zero]

/-- The first slot of a straight-line reservation. -/
private theorem vor_an_null (tail : KostenRestZeile) {n : Nat} (pos : 0 < n) :
    (tail.vor n)[0]? = some (tail.zahle n) := by
  simp only [KostenRestZeile.vor, List.getElem?_map, List.getElem?_range pos, Option.map_some, Nat.sub_zero]

/-- Every source statement emits at least one instruction. -/
private theorem stmt_code_pos (tree : Stmt result before after) :
    0 < (stmt tree).code.length := by
  cases tree with
  | access form =>
      cases form <;>
        simp only [stmt, accessCode, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero] <;> omega
  | variantMatch value arms =>
      cases arms <;>
        simp only [stmt, variantArms, MatchCode.prepend, bracedBlock, block,
          Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code, Fragment.leer,
          List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero] <;> omega
  | letOption _ _ _ _ _ value =>
      cases value <;>
        simp only [stmt, optionCode, optionOperand, Fragment.anhaengen, Fragment.einzel,
          Fragment.mitScope_code, Fragment.leer, List.length_append, List.length_cons,
          List.length_nil, Nat.zero_add, Nat.add_zero] <;> omega
  | retOption _ value =>
      cases value <;>
        simp only [stmt, optionCode, optionOperand, Fragment.anhaengen, Fragment.einzel,
          Fragment.mitScope_code, Fragment.leer, List.length_append, List.length_cons,
          List.length_nil, Nat.zero_add, Nat.add_zero] <;> omega
  | _ =>
      simp only [stmt, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
        Fragment.leer, callCode, releaseFragment, bracedBlock, block, optionCode, optionOperand,
        argsCode, List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_replicate, Nat.zero_add, Nat.add_zero, Nat.succ_eq_add_one] <;> omega

end Gabbro.Core.Beobachtung
