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
  change ∃ next,
    (layout.1 ++ bodyRows ++ [layout.2] ++ suffix)[layout.1.length + bodyRows.length -
      (condition + bodyRows.length + 1)]? = some next ∧
    (layout.1 ++ bodyRows ++ [layout.2] ++ suffix)[layout.1.length + bodyRows.length]? =
      some (next.zahle 1) ∧ ∀ counts, next.wert counts + 1 = (next.zahle 1).wert counts
  rw [target]
  let atTest : KostenRestZeile :=
    ⟨1 + cleanup + tail.fest, (test, body + 1 + condition + 1) :: tail.paesse⟩
  refine ⟨atTest.zahle condition, ?_, ?_, ?_⟩
  · rw [List.append_assoc layout.1 bodyRows, List.append_assoc layout.1,
      List.getElem?_append_left inside]
    exact atCondition
  · have edge : layout.1.length + bodyRows.length = (layout.1 ++ bodyRows).length :=
      List.length_append.symm
    rw [edge, List.append_assoc (layout.1 ++ bodyRows), List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.singleton_append, List.getElem?_cons_zero]
    exact congrArg some atEdge
  · intro counts
    simp only [KostenRestZeile.zahle_wert]
    omega

/-- A known loop edge keeps both rows when relocated under a frame owner.
    The subtraction takes place inside the same part of the code. -/
theorem restProfilRueckkante_verlegt (pre suffix : List (Option KostenRestOrt))
    (owner : Option Identifier) (rows : KostenRestProfil) {edge distance : Nat}
    (within : distance ≤ edge) {next : KostenRestZeile}
    (current : rows[edge]? = some (next.zahle 1))
    (target : rows[edge - distance]? = some next) :
    let places := pre ++ rows.map (fun row => some ⟨owner, row⟩) ++ suffix
    places[pre.length + edge]? = some (some ⟨owner, next.zahle 1⟩) ∧
      places[pre.length + edge - distance]? = some (some ⟨owner, next⟩) := by
  have relocated {i : Nat} {row : KostenRestZeile} (lookup : rows[i]? = some row) :
      (pre ++ rows.map (fun r => some (KostenRestOrt.mk owner r)) ++ suffix)[pre.length + i]? =
        some (some ⟨owner, row⟩) := by
    have inside := (List.getElem?_eq_some_iff.mp lookup).1
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left (by rwa [List.length_map]),
      List.getElem?_map, lookup, Option.map_some]
  dsimp only
  refine ⟨relocated current, ?_⟩
  rw [show pre.length + edge - distance = pre.length + (edge - distance) by omega]
  exact relocated target

/-- A while's emitted back instruction selects the two charged rows at its
    actual source and destination offsets. -/
theorem whileRestProfil_rueckkante (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (a : Surface.BoundedWhileArgs scope result) {rows : KostenRestProfil}
    (profile : stmtRestProfil oracle pc tail
      (.whileBounded a.condition a.bound a.staticBound a.nonnegative a.overflow a.body) = some rows) :
    let tree := Stmt.whileBounded a.condition a.bound a.staticBound a.nonnegative a.overflow a.body
    ∃ edge next,
      let jump := (expr 0 a.condition).code.length + (bracedBlock a.body).code.length + 1
      (stmt tree).code[edge]? = some (.zurueckSprung jump) ∧
        jump ≤ edge ∧ rows[edge - jump]? = some next ∧ rows[edge]? = some (next.zahle 1) := by
  dsimp only
  simp only [stmtRestProfil] at profile
  obtain ⟨bodyCost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
  obtain ⟨bodyRows, bodyProfile, same⟩ := Option.bind_eq_some_iff.mp profile
  cases same
  let init := (expr 0 a.bound).code.length + 1
  let cond := (expr 0 a.condition).code.length
  let jump := cond + (bracedBlock a.body).code.length + 1
  let layout := schleifenRestZeilen tail (pc + init + cond) init cond bodyCost 0 (boundSchranke a.bound)
  have bodyLength := bracedRestProfil_laenge _ _ _ a.body bodyProfile
  obtain ⟨next, target, current, _⟩ :=
    schleifenRestZeilen_rueckkante tail (pc + init + cond) init cond bodyCost 0
      (boundSchranke a.bound) bodyRows []
  rw [List.append_nil, bodyLength] at target current
  let pre := (expr 0 a.bound).code ++ [.setzePasszahl 0 (cond + 1)] ++
    (expr 0 a.condition).code ++ [whileInstruction a.condition (bracedBlock a.body) a.overflow] ++
    (bracedBlock a.body).code
  have edge : layout.1.length + (bracedBlock a.body).code.length = pre.length := by
    simp only [layout, schleifenRestZeilen_kopf_laenge, pre, init, cond,
      List.length_append, List.length_singleton]
  refine ⟨layout.1.length + (bracedBlock a.body).code.length, next, ?_, ?_, target, current⟩
  · rw [edge]
    change (pre ++ [.zurueckSprung jump])[pre.length]? = some (.zurueckSprung jump)
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  · simp only [layout, schleifenRestZeilen_kopf_laenge, init, cond]
    omega

/-- A range's emitted back instruction targets its test row, because its
    separate condition fragment has length zero. -/
theorem forRestProfil_rueckkante (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (a : Surface.ForRangeArgs scope result) {rows : KostenRestProfil}
    (profile : stmtRestProfil oracle pc tail
      (.forRange a.name a.ordinary a.lower a.upper a.staticBounds a.overflow a.body) = some rows) :
    let tree := Stmt.forRange a.name a.ordinary a.lower a.upper a.staticBounds a.overflow a.body
    ∃ edge next,
      let jump := (bracedBlock a.body).code.length + 1
      (stmt tree).code[edge]? = some (.forNaechster jump (rangeBinding a.name a.lo a.hi).type) ∧
        jump ≤ edge ∧ rows[edge - jump]? = some next ∧ rows[edge]? = some (next.zahle 1) := by
  dsimp only
  simp only [stmtRestProfil] at profile
  obtain ⟨bodyCost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
  obtain ⟨bodyRows, bodyProfile, same⟩ := Option.bind_eq_some_iff.mp profile
  cases same
  let endpoints := (expr 0 a.lower).code ++ (expr 1 a.upper).code
  let init := (expr 0 a.lower).code.length + (expr 1 a.upper).code.length + 1
  let bodyCode := (bracedBlock a.body).code
  let index := (rangeBinding a.name a.lo a.hi).type
  let setup := Befehl.forAnfang 0 1 index (bodyCode.length + 4)
    (BracedBlock.rangeUses a.name a.body).1 ((BracedBlock.rangeUses a.name a.body).2 && a.overflow.isNone)
  let jump := bodyCode.length + 1
  let layout := schleifenRestZeilen tail (pc + init) init 0 bodyCost 1 (forSchranke a.lower a.upper)
  have bodyLength := bracedRestProfil_laenge _ _ _ a.body bodyProfile
  obtain ⟨next, target, current, _⟩ :=
    schleifenRestZeilen_rueckkante tail (pc + init) init 0 bodyCost 1
      (forSchranke a.lower a.upper) bodyRows [tail.zahle 1]
  simp only [bodyLength, Nat.zero_add, List.append_assoc, List.singleton_append] at target current
  let pre := endpoints ++ [setup] ++ [forInstruction (bracedBlock a.body) a.overflow] ++ bodyCode
  have edge : layout.1.length + bodyCode.length = pre.length := by
    simp only [layout, schleifenRestZeilen_kopf_laenge, pre, init, endpoints, Nat.add_zero,
      List.length_append, List.length_singleton]
  refine ⟨layout.1.length + bodyCode.length, next, ?_, ?_, ?_, ?_⟩
  · rw [edge]
    change (pre ++ [.forNaechster jump index] ++ [.blockEnde 1])[pre.length]? =
      some (.forNaechster jump index)
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.singleton_append, List.getElem?_cons_zero]
  · simp only [layout, schleifenRestZeilen_kopf_laenge, init, Nat.add_zero, bodyCode]
    omega
  · simpa only [List.append_assoc, List.singleton_append] using target
  · simpa only [List.append_assoc, List.singleton_append] using current

end Gabbro.Core.Beobachtung
