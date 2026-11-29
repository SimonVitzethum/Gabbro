module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.ErsteZeile
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.SchleifenStartZeilen

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The rows surrounding a loop, at offsets in its containing profile slice.
    `testPC` is the absolute counter key, independent of these offsets. -/
structure SchleifenProfilNachbarn (rows : KostenRestProfil) (tail : KostenRestZeile)
    (testPC init cond bodyLength bodyCost cleanup passes : Nat) : Prop where
  setup : rows[init - 1]? =
    some (tail.zahle (cond + schleifenTestRest cond bodyCost cleanup passes + 1))
  bedingung : rows[init]? = some
    (⟨1 + cleanup + tail.fest + cond, (testPC, bodyCost + 1 + cond + 1) :: tail.paesse⟩ :
      KostenRestZeile)
  test : rows[init + cond]? =
    some ⟨1 + cleanup + tail.fest, (testPC, bodyCost + 1 + cond + 1) :: tail.paesse⟩
  rumpf : rows[init + cond + 1]? =
    some ⟨1 + cleanup + tail.fest + (bodyCost + 1 + cond),
      (testPC, bodyCost + 1 + cond + 1) :: tail.paesse⟩
  ausgang : rows[init + cond + bodyLength + 2]? = some (tail.zahle cleanup)
  fortsetzung : rows[init + cond + bodyLength + 2 + cleanup]? = some tail

private theorem get_append_at {α : Type} {pre post : List α} {i : Nat} {a : α}
    (atPost : post[i]? = some a) : (pre ++ post)[pre.length + i]? = some a := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  exact atPost

/-- Lookup all rows used by a loop's setup and test. The block estimate determines
    the body entry debit, while the code length determines the exit offset. -/
theorem schleifenRestZeilen_nachbarn
    (tail : KostenRestZeile) (testPC init cond bodyCost cleanup passes : Nat)
    (positive : 0 < init) {bodyRows suffix : KostenRestProfil}
    (firstBody : bodyRows[0]? =
      some ((schleifenRestZeilen tail testPC init cond bodyCost cleanup passes).2.zahle bodyCost))
    (firstSuffix : suffix[0]? = some tail) :
    let layout := schleifenRestZeilen tail testPC init cond bodyCost cleanup passes
    SchleifenProfilNachbarn (layout.1 ++ bodyRows ++ [layout.2] ++ tail.vor cleanup ++ suffix)
      tail testPC init cond bodyRows.length bodyCost cleanup passes := by
  dsimp only
  let layout := schleifenRestZeilen tail testPC init cond bodyCost cleanup passes
  have length : layout.1.length = init + cond + 1 :=
    schleifenRestZeilen_kopf_laenge _ _ _ _ _ _ _
  obtain ⟨start, condition, test⟩ :=
    schleifenRestZeilen_startTest tail testPC init cond bodyCost cleanup passes positive
  let rows := layout.1 ++ bodyRows ++ [layout.2] ++ tail.vor cleanup ++ suffix
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change rows[init - 1]? = _
    simp only [rows, List.append_assoc]
    rw [List.getElem?_append_left (by omega : init - 1 < layout.1.length)]
    exact start
  · change rows[init]? = _
    simp only [rows, List.append_assoc]
    rw [List.getElem?_append_left (by omega : init < layout.1.length)]
    simpa only [KostenRestZeile.zahle, Nat.add_comm] using condition
  · change rows[init + cond]? = _
    simp only [rows, List.append_assoc]
    rw [List.getElem?_append_left (by omega : init + cond < layout.1.length)]
    exact test
  · change rows[init + cond + 1]? = _
    have first : (bodyRows ++ ([layout.2] ++ tail.vor cleanup ++ suffix))[0]? =
        some (layout.2.zahle bodyCost) :=
      (List.getElem?_append_left (List.getElem?_eq_some_iff.mp firstBody).1).trans firstBody
    rw [← length, ← Nat.add_zero layout.1.length]
    have found := get_append_at (pre := layout.1) first
    simp only [rows, List.append_assoc] at found ⊢
    rw [found]
    simp only [layout, schleifenRestZeilen, KostenRestZeile.zahle]
    congr 2
    omega
  · change rows[init + cond + bodyRows.length + 2]? = _
    let pre := layout.1 ++ bodyRows ++ [layout.2]
    have edge : init + cond + bodyRows.length + 2 = pre.length + 0 := by
      simp only [pre, List.length_append, List.length_singleton, length]
      omega
    have tailHead : (tail.vor cleanup ++ suffix)[0]? = some (tail.zahle cleanup) := by
      by_cases nonzero : 0 < cleanup
      · rw [List.getElem?_append_left (by rwa [KostenRestZeile.vor_laenge]),
          KostenRestZeile.vor_an _ _ _ nonzero, Nat.sub_zero]
      · have zero : cleanup = 0 := by omega
        subst cleanup
        simpa only [KostenRestZeile.vor, KostenRestZeile.zahle, List.range_zero,
          List.map_nil, List.nil_append, Nat.zero_add] using firstSuffix
    rw [edge]
    simpa only [rows, pre, List.append_assoc] using get_append_at (pre := pre) tailHead
  · change rows[init + cond + bodyRows.length + 2 + cleanup]? = _
    have edge : init + cond + bodyRows.length + 2 + cleanup =
        (layout.1 ++ bodyRows ++ [layout.2] ++ tail.vor cleanup).length + 0 := by
      simp only [List.length_append, List.length_singleton, KostenRestZeile.vor_laenge, length]
      omega
    rw [edge]
    exact get_append_at firstSuffix

/-- At a bounded while the test precedes a braced block and its back edge.
    A false test reaches the next statement in the enclosing block. -/
theorem whileRestProfil_nachbarn (oracle : Identifier → Nat → Option Nat)
    (oracleBound : oracleGut oracle) (pc : Nat) (tail : KostenRestZeile)
    (a : Surface.BoundedWhileArgs scope result) {rows suffix : KostenRestProfil}
    (profile : stmtRestProfil oracle pc tail
      (.whileBounded a.condition a.bound a.staticBound a.nonnegative a.overflow a.body) = some rows)
    (continuation : suffix[0]? = some tail) :
    let init := (expr 0 a.bound).code.length + 1
    let cond := (expr 0 a.condition).code.length
    ∃ bodyCost, SchleifenProfilNachbarn (rows ++ suffix) tail (pc + init + cond)
      init cond (bracedBlock a.body).code.length bodyCost 0 (boundSchranke a.bound) := by
  dsimp only
  simp only [stmtRestProfil] at profile
  obtain ⟨bodyCost, estimate, profile⟩ := Option.bind_eq_some_iff.mp profile
  obtain ⟨bodyRows, computed, same⟩ := Option.bind_eq_some_iff.mp profile
  cases same
  let init := (expr 0 a.bound).code.length + 1
  let cond := (expr 0 a.condition).code.length
  have first := bracedRestProfil_ersteZeile oracle oracleBound _ _ a.body computed estimate
  have length := bracedRestProfil_laenge oracle _ _ a.body computed
  have aligned := schleifenRestZeilen_nachbarn tail (pc + init + cond) init cond bodyCost 0
    (boundSchranke a.bound) (by omega) first continuation
  exact ⟨bodyCost, by
    simpa only [length, KostenRestZeile.vor, List.range_zero, List.map_nil, List.append_nil]
      using aligned⟩

/-- A range test exits via its local cleanup row. A range setup with empty
    bounds instead continues directly after that row. -/
theorem forRestProfil_nachbarn (oracle : Identifier → Nat → Option Nat)
    (oracleBound : oracleGut oracle) (pc : Nat) (tail : KostenRestZeile)
    (a : Surface.ForRangeArgs scope result) {rows suffix : KostenRestProfil}
    (profile : stmtRestProfil oracle pc tail
      (.forRange a.name a.ordinary a.lower a.upper a.staticBounds a.overflow a.body) = some rows)
    (continuation : suffix[0]? = some tail) :
    let init := (expr 0 a.lower).code.length + (expr 1 a.upper).code.length + 1
    ∃ bodyCost, SchleifenProfilNachbarn (rows ++ suffix) tail (pc + init)
      init 0 (bracedBlock a.body).code.length bodyCost 1 (forSchranke a.lower a.upper) := by
  dsimp only
  simp only [stmtRestProfil] at profile
  obtain ⟨bodyCost, estimate, profile⟩ := Option.bind_eq_some_iff.mp profile
  obtain ⟨bodyRows, computed, same⟩ := Option.bind_eq_some_iff.mp profile
  cases same
  let init := (expr 0 a.lower).code.length + (expr 1 a.upper).code.length + 1
  have first := bracedRestProfil_ersteZeile oracle oracleBound _ _ a.body computed estimate
  have length := bracedRestProfil_laenge oracle _ _ a.body computed
  have aligned := schleifenRestZeilen_nachbarn tail (pc + init) init 0 bodyCost 1
    (forSchranke a.lower a.upper) (by omega) first continuation
  have cleanup : tail.vor 1 = [tail.zahle 1] := rfl
  exact ⟨bodyCost, by
    simpa only [length, cleanup, List.append_assoc, List.singleton_append] using aligned⟩

end Gabbro.Core.Beobachtung
