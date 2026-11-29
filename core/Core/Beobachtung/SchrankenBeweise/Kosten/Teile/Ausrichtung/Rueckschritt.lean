module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Profil

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Ast

private theorem schleifenRestZeilen_bedingungskopf (tail : KostenRestZeile)
    (test init condition body cleanup passes : Nat) :
    let layout := schleifenRestZeilen tail test init condition body cleanup passes
    let atTest : KostenRestZeile :=
      ⟨1 + cleanup + tail.fest, (test, body + 1 + condition + 1) :: tail.paesse⟩
    layout.1[init]? = some (atTest.zahle condition) ∧
      layout.2 = (atTest.zahle condition).zahle 1 := by
  dsimp only
  unfold schleifenRestZeilen
  dsimp only
  constructor
  · rw [List.append_assoc,
      List.getElem?_append_right (by rw [KostenRestZeile.vor_laenge]),
      KostenRestZeile.vor_laenge, Nat.sub_self]
    by_cases nonempty : 0 < condition
    · rw [List.getElem?_append_left (by rwa [KostenRestZeile.vor_laenge]),
        KostenRestZeile.vor_an _ _ _ nonempty, Nat.sub_zero]
    · have zero : condition = 0 := by omega
      subst condition
      simp only [KostenRestZeile.vor, List.range_zero, List.map_nil, List.nil_append,
        List.getElem?_cons_zero, KostenRestZeile.zahle, Nat.zero_add]
  · simp only [KostenRestZeile.zahle, Nat.add_assoc]

/-- At either generated loop back edge the target is the first condition
    instruction, or the test when the condition code is empty. Both rows
    preserve the same absolute pass keys and the edge pays one fixed tick. -/
theorem schleifenRestZeilen_rueckkante (tail : KostenRestZeile)
    (test init condition body cleanup passes : Nat) (bodyRows suffix : KostenRestProfil) :
    let layout := schleifenRestZeilen tail test init condition body cleanup passes
    let rows := layout.1 ++ bodyRows ++ [layout.2] ++ suffix
    let edge := layout.1.length + bodyRows.length
    let target := edge - (condition + bodyRows.length + 1)
    ∃ next, rows[target]? = some next ∧ rows[edge]? = some (next.zahle 1) ∧
      ∀ counts, next.wert counts + 1 = (next.zahle 1).wert counts := by
  dsimp only
  let layout := schleifenRestZeilen tail test init condition body cleanup passes
  have length : layout.1.length = init + condition + 1 :=
    schleifenRestZeilen_kopf_laenge _ _ _ _ _ _ _
  have target : layout.1.length + bodyRows.length - (condition + bodyRows.length + 1) = init := by
    omega
  have inside : init < layout.1.length := by omega
  obtain ⟨atCondition, atEdge⟩ :=
    schleifenRestZeilen_bedingungskopf tail test init condition body cleanup passes
  change ∃ next, (layout.1 ++ bodyRows ++ [layout.2] ++ suffix)
      [layout.1.length + bodyRows.length - (condition + bodyRows.length + 1)]? = some next ∧
    (layout.1 ++ bodyRows ++ [layout.2] ++ suffix)[layout.1.length + bodyRows.length]? =
      some (next.zahle 1) ∧ ∀ counts, next.wert counts + 1 = (next.zahle 1).wert counts
  rw [target]
  refine ⟨_, ?_, ?_, ?_⟩
  · rw [List.append_assoc layout.1 bodyRows, List.append_assoc layout.1,
      List.getElem?_append_left inside]
    exact atCondition
  · have edge : layout.1.length + bodyRows.length = (layout.1 ++ bodyRows).length :=
      List.length_append.symm
    rw [edge, List.append_assoc (layout.1 ++ bodyRows), List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.singleton_append, List.getElem?_cons_zero]
    exact congrArg some atEdge
  · intro counts
    rw [KostenRestZeile.zahle_wert, Nat.add_comm 1]

/-- A known loop edge keeps both rows when relocated under a frame owner.
    The subtraction takes place inside the same part of the code. -/
theorem restProfilRueckkante_verlegt (prefix suffix : List (Option KostenRestOrt))
    (owner : Option Identifier) (rows : KostenRestProfil) {edge distance : Nat}
    (within : distance ≤ edge) {next : KostenRestZeile}
    (current : rows[edge]? = some (next.zahle 1))
    (target : rows[edge - distance]? = some next) :
    let places := prefix ++ rows.map (fun row => some ⟨owner, row⟩) ++ suffix
    places[prefix.length + edge]? = some (some ⟨owner, next.zahle 1⟩) ∧
      places[prefix.length + edge - distance]? = some (some ⟨owner, next⟩) := by
  have relocated {i : Nat} {row : KostenRestZeile} (lookup : rows[i]? = some row) :
      (prefix ++ rows.map (fun r => some (KostenRestOrt.mk owner r)) ++ suffix)[prefix.length + i]? =
        some (some ⟨owner, row⟩) := by
    have inside := (List.getElem?_eq_some_iff.mp lookup).1
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left (by rwa [List.length_map]),
      List.getElem?_map, lookup, Option.map_some]
  dsimp only
  refine ⟨relocated current, ?_⟩
  rw [show prefix.length + edge - distance = prefix.length + (edge - distance) by omega]
  exact relocated target

end Gabbro.Core.Beobachtung
