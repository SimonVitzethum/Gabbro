module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.ErsteZeile
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestProfilBasis

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A depth table charges the call site on top of the callee's own cost. -/
private theorem tabelle_oracleGut (table : KostenTabelle) :
    oracleGut (fun callee site => (table.lookup callee).map (site + ·)) := by
  intro name site value found
  cases lookup : table.lookup name with
  | none => simp only [lookup, Option.map_none, reduceCtorEq] at found
  | some cost =>
      simp only [lookup, Option.map_some, Option.some.injEq] at found
      subst value
      omega

private theorem zahle_zahle (row : KostenRestZeile) (a b : Nat) :
    (row.zahle a).zahle b = row.zahle (a + b) := by
  simp only [KostenRestZeile.zahle]
  congr 1
  omega

private theorem bracedRestProfil_pos {oracle : Identifier → Nat → Option Nat}
    {pc : Nat} {tail : KostenRestZeile} {body : BracedBlock result scope}
    {rows : KostenRestProfil} (profile : bracedRestProfil oracle pc tail body = some rows) :
    0 < rows.length := by
  cases body with
  | braces block =>
      simp only [bracedRestProfil] at profile
      obtain ⟨inner, hinner, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

/-- At a positive depth the slot of the measure check and the first body slot
    are consecutive: the body row releases exactly one fixed tick and keeps the
    prologue's pass list. -/
theorem funktionRestProfil_prologAbfall {inner : Option KostenTabelle} {pc : Nat}
    {scope : Scope} {result : Option (Ty .value)} {measure : Option (Measure scope)} {body : BracedBlock result scope}
    {functionRows : List (Option KostenRestZeile)}
    (profile : funktionRestProfil inner pc measure body = some functionRows)
    (table : KostenTabelle) (innerEq : inner = some table)
    {m : Measure scope} (measured : measure = some m)
    {bodyCost : Nat}
    (estimate : schaetzeBracedBlock (fun callee site => (table.lookup callee).map (site + ·))
      body = some bodyCost) :
    let prolog := (measurePrologue measure).code.length
    ∃ row next,
      functionRows[prolog - 1]? = some (some row) ∧
      functionRows[prolog]? = some (some next) ∧
      next.fest + 1 ≤ row.fest ∧ row.paesse = next.paesse := by
  subst inner
  subst measure
  dsimp only
  let returnRow : KostenRestZeile := ⟨1, []⟩
  let prolog := (measurePrologue (some m)).code.length
  have prologPos : 0 < prolog := by
    simp only [prolog, measurePrologue, Fragment.anhaengen, Fragment.einzel,
      List.length_append, List.length_cons, List.length_nil, List.length_singleton,
      Nat.zero_add, Nat.add_zero]
    omega
  have prologueLength :
      ((returnRow.zahle bodyCost).vor (measurePrologue (some m)).code.length).length =
        (measurePrologue (some m)).code.length :=
    KostenRestZeile.vor_laenge _ _
  simp only [funktionRestProfil] at profile
  obtain ⟨cost', hcost', profile⟩ := Option.bind_eq_some_iff.mp profile
  have costEq : cost' = bodyCost := Option.some.inj (hcost'.symm.trans estimate)
  subst cost'
  obtain ⟨rows, hrows, same⟩ := Option.bind_eq_some_iff.mp profile
  cases same
  have firstRow := bracedRestProfil_ersteZeile
    (fun callee site => (table.lookup callee).map (site + ·)) (tabelle_oracleGut table)
    (pc + prolog) returnRow body hrows estimate
  refine ⟨(returnRow.zahle bodyCost).zahle 1, returnRow.zahle bodyCost, ?_, ?_, ?_, ?_⟩
  · rw [List.getElem?_map, List.getElem?_append_left
      (by simp only [List.length_append, KostenRestZeile.vor_laenge]; omega)]
    rw [List.getElem?_append_left (by simp only [KostenRestZeile.vor_laenge]; omega)]
    rw [KostenRestZeile.vor_an _ _ _ (by omega)]
    simp only [Option.map_some, Option.some.injEq]
    congr 1
    have hp : 0 < (measurePrologue (some m)).code.length := by
      simpa only [prolog] using prologPos
    omega
  · rw [List.getElem?_map]
    rw [List.append_assoc]
    rw [List.getElem?_append_right (by simp only [KostenRestZeile.vor_laenge]; omega)]
    have idx : (measurePrologue (some m)).code.length -
        ((returnRow.zahle bodyCost).vor (measurePrologue (some m)).code.length).length = 0 := by
      simp only [prologueLength, Nat.sub_self]
    rw [idx]
    rw [List.getElem?_append_left (bracedRestProfil_pos hrows)]
    rw [firstRow]
    rfl
  · simp only [KostenRestZeile.zahle]
    omega
  · simp only [KostenRestZeile.zahle]

end Gabbro.Core.Beobachtung
