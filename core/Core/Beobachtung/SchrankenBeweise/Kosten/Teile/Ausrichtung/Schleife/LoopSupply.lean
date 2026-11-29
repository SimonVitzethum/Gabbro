module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.SchleifenZeilen
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.SchleifenStartRest
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.SchleifenTestRest

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The exit offset written into a generated loop test. -/
def kostenTestWeite : Befehl → Nat
  | .whileTest _ skip _ => skip
  | .forTest skip _ => skip
  | _ => 0

theorem kostenTaktart_schleifenTest_iff (b : Befehl) :
    kostenTaktart b = .schleifenTest ↔
      (∃ src skip handler, b = .whileTest src skip handler) ∨
        ∃ skip handler, b = .forTest skip handler := by
  constructor
  · intro art
    cases b with
    | whileTest src skip handler => exact Or.inl ⟨src, skip, handler, rfl⟩
    | forTest skip handler => exact Or.inr ⟨skip, handler, rfl⟩
    | _ =>
        simp only [kostenTaktart] at art
        cases art
  · rintro (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩) <;> rfl

/-- A band with no generated loop instruction needs no row supply. -/
def KeinLoopbefehl (code : List Befehl) : Prop :=
  ∀ (i : Nat) (b : Befehl), code[i]? = some b →
    kostenTaktart b ≠ .schleifenStart ∧ kostenTaktart b ≠ .schleifenTest

theorem KeinLoopbefehl.nil : KeinLoopbefehl [] := by
  unfold KeinLoopbefehl
  intro i b lookup
  simp only [List.getElem?_nil] at lookup
  cases lookup

theorem KeinLoopbefehl.append {code tail : List Befehl}
    (front : KeinLoopbefehl code) (back : KeinLoopbefehl tail) :
    KeinLoopbefehl (code ++ tail) := by
  unfold KeinLoopbefehl at front back ⊢
  intro i b lookup
  by_cases inside : i < code.length
  · exact front i b ((List.getElem?_append_left inside).symm.trans lookup)
  · exact back (i - code.length) b
      ((List.getElem?_append_right (Nat.le_of_not_gt inside)).symm.trans lookup)

theorem KeinLoopbefehl.einzel {b : Befehl}
    (noStart : kostenTaktart b ≠ .schleifenStart)
    (noTest : kostenTaktart b ≠ .schleifenTest) : KeinLoopbefehl [b] := by
  unfold KeinLoopbefehl
  intro i inst lookup
  cases i with
  | zero =>
      cases Option.some.inj lookup
      exact ⟨noStart, noTest⟩
  | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil] at lookup; cases lookup

private theorem get_append {α : Type} {pre post : List α} {i : Nat} {a : α}
    (lower : pre.length ≤ i) (found : post[i - pre.length]? = some a) :
    (pre ++ post)[i]? = some a := by
  rw [List.getElem?_append_right lower]
  exact found

/-- At a loop test the body entry and the exit row share its pass key and pay
    for one tick. All three rows are owned by the same frame. -/
def LoopTestSupplyOrt (start : Nat) (code : List Befehl)
    (places suffix : List (Option KostenRestOrt)) : Prop :=
  places.length = code.length ∧
  ∀ i b, code[i]? = some b → kostenTaktart b = .schleifenTest →
    ∀ place, places[i]? = some (some place) →
      ∃ bodyRow exitRow cycle outer,
        place.zeile.paesse = (start + i, cycle) :: outer ∧
        bodyRow.paesse = place.zeile.paesse ∧
        bodyRow.fest + 1 ≤ place.zeile.fest + cycle ∧
        exitRow.paesse = outer ∧ exitRow.fest + 1 ≤ place.zeile.fest ∧
        (places ++ suffix)[i + 1]? = some (some ⟨place.name, bodyRow⟩) ∧
        (places ++ suffix)[i + kostenTestWeite b]? = some (some ⟨place.name, exitRow⟩)

/-- At a loop setup the reserved row decomposes into the initial pass budget;
    the condition entry and the empty-range exit carry the same pass key. -/
def LoopStartSupplyOrt (u : Ast.Unit) (start : Nat) (code : List Befehl)
    (places suffix : List (Option KostenRestOrt)) : Prop :=
  places.length = code.length ∧
  ∀ i b, code[i]? = some b → kostenTaktart b = .schleifenStart →
    ∀ place, places[i]? = some (some place) →
      ∃ (base : KostenRestZeile) (test cond body cleanup passes : Nat),
        place.zeile = base.zahle (cond + schleifenTestRest cond body cleanup passes) ∧
        (∀ p ∈ base.paesse, p.1 ≠ test) ∧
        (∀ n, (kostenGrenzen u).zaehler test n → n ≤ passes) ∧
        (∀ src distance, b = .setzePasszahl src distance → test = start + i + distance) ∧
        (places ++ suffix)[i + 1]? = some (some ⟨place.name,
          ⟨1 + cleanup + base.fest + cond, (test, body + 1 + cond + 1) :: base.paesse⟩⟩) ∧
        (∀ lower upper index skip shadow missing,
          b = .forAnfang lower upper index skip shadow missing →
            test = start + i + 1 ∧ ∃ exit : KostenRestZeile,
              exit.paesse = base.paesse ∧ exit.fest ≤ base.fest ∧
              (places ++ suffix)[i + skip]? = some (some ⟨place.name, exit⟩))

theorem LoopTestSupplyOrt.append {start : Nat} {code tail : List Befehl}
    {places tailPlaces suffix : List (Option KostenRestOrt)}
    (front : LoopTestSupplyOrt start code places (tailPlaces ++ suffix))
    (back : LoopTestSupplyOrt (start + code.length) tail tailPlaces suffix) :
    LoopTestSupplyOrt start (code ++ tail) (places ++ tailPlaces) suffix := by
  obtain ⟨len, step⟩ := front
  obtain ⟨tailLen, tailStep⟩ := back
  constructor
  · simp only [List.length_append, len, tailLen]
  · intro i b lookup art place here
    by_cases inside : i < code.length
    · obtain ⟨bodyRow, exitRow, cycle, outer, key, bodyShape, bodyTicks, exitShape,
          exitTicks, atBody, atExit⟩ :=
        step i b ((List.getElem?_append_left inside).symm.trans lookup) art place
          ((List.getElem?_append_left (by rwa [len])).symm.trans here)
      refine ⟨bodyRow, exitRow, cycle, outer, key, bodyShape, bodyTicks, exitShape,
        exitTicks, ?_, ?_⟩
      · simpa only [List.append_assoc] using atBody
      · simpa only [List.append_assoc] using atExit
    · have lower := Nat.le_of_not_gt inside
      have lower' : places.length ≤ i := by rw [len]; exact lower
      have here' : tailPlaces[i - code.length]? = some (some place) := by
        rw [List.getElem?_append_right lower'] at here
        simpa only [len] using here
      obtain ⟨bodyRow, exitRow, cycle, outer, key, bodyShape, bodyTicks, exitShape,
          exitTicks, atBody, atExit⟩ :=
        tailStep (i - code.length) b
          ((List.getElem?_append_right lower).symm.trans lookup) art place here'
      refine ⟨bodyRow, exitRow, cycle, outer, ?_, bodyShape, bodyTicks, exitShape,
        exitTicks, ?_, ?_⟩
      · rw [show start + i = start + code.length + (i - code.length) by omega]
        exact key
      · rw [List.append_assoc]
        apply get_append (by rw [len]; omega)
        have idx : i + 1 - places.length = (i - code.length) + 1 := by rw [len]; omega
        rw [idx]
        exact atBody
      · rw [List.append_assoc]
        apply get_append (by rw [len]; omega)
        have idx : i + kostenTestWeite b - places.length =
            (i - code.length) + kostenTestWeite b := by rw [len]; omega
        rw [idx]
        exact atExit

theorem LoopTestSupplyOrt.of_keinLoop {start : Nat} {code : List Befehl}
    {places suffix : List (Option KostenRestOrt)} (len : places.length = code.length)
    (clean : KeinLoopbefehl code) : LoopTestSupplyOrt start code places suffix := by
  refine ⟨len, ?_⟩
  intro i b lookup art place here
  unfold KeinLoopbefehl at clean
  exact False.elim ((clean i b lookup).2 art)

theorem LoopStartSupplyOrt.append {u : Ast.Unit} {start : Nat} {code tail : List Befehl}
    {places tailPlaces suffix : List (Option KostenRestOrt)}
    (front : LoopStartSupplyOrt u start code places (tailPlaces ++ suffix))
    (back : LoopStartSupplyOrt u (start + code.length) tail tailPlaces suffix) :
    LoopStartSupplyOrt u start (code ++ tail) (places ++ tailPlaces) suffix := by
  obtain ⟨len, step⟩ := front
  obtain ⟨tailLen, tailStep⟩ := back
  constructor
  · simp only [List.length_append, len, tailLen]
  · intro i b lookup art place here
    by_cases inside : i < code.length
    · obtain ⟨base, test, cond, body, cleanup, passes, row, fresh, bound, whileAddr,
          successor, rangeAddr⟩ :=
        step i b ((List.getElem?_append_left inside).symm.trans lookup) art place
          ((List.getElem?_append_left (by rwa [len])).symm.trans here)
      refine ⟨base, test, cond, body, cleanup, passes, row, fresh, bound, ?_, ?_, ?_⟩
      · intro src distance eq
        exact whileAddr src distance eq
      · simpa only [List.append_assoc] using successor
      · intro lower upper index skip shadow missing eq
        obtain ⟨testAddr, exit, paesse, fest, atExit⟩ :=
          rangeAddr lower upper index skip shadow missing eq
        refine ⟨testAddr, exit, paesse, fest, ?_⟩
        simpa only [List.append_assoc] using atExit
    · have lower := Nat.le_of_not_gt inside
      have lower' : places.length ≤ i := by rw [len]; exact lower
      have here' : tailPlaces[i - code.length]? = some (some place) := by
        rw [List.getElem?_append_right lower'] at here
        simpa only [len] using here
      obtain ⟨base, test, cond, body, cleanup, passes, row, fresh, bound, whileAddr,
          successor, rangeAddr⟩ :=
        tailStep (i - code.length) b
          ((List.getElem?_append_right lower).symm.trans lookup) art place here'
      refine ⟨base, test, cond, body, cleanup, passes, row, fresh, bound, ?_, ?_, ?_⟩
      · intro src distance eq
        rw [show start + i = start + code.length + (i - code.length) by omega]
        exact whileAddr src distance eq
      · rw [List.append_assoc]
        apply get_append (by rw [len]; omega)
        have idx : i + 1 - places.length = (i - code.length) + 1 := by rw [len]; omega
        rw [idx]
        exact successor
      · intro lower upper index skip shadow missing eq
        obtain ⟨testAddr, exit, paesse, fest, atExit⟩ :=
          rangeAddr lower upper index skip shadow missing eq
        refine ⟨?_, exit, paesse, fest, ?_⟩
        · rw [show start + i = start + code.length + (i - code.length) by omega]
          exact testAddr
        · rw [List.append_assoc]
          apply get_append (by rw [len]; omega)
          have idx : i + skip - places.length = (i - code.length) + skip := by rw [len]; omega
          rw [idx]
          exact atExit

theorem LoopStartSupplyOrt.of_keinLoop {u : Ast.Unit} {start : Nat} {code : List Befehl}
    {places suffix : List (Option KostenRestOrt)} (len : places.length = code.length)
    (clean : KeinLoopbefehl code) : LoopStartSupplyOrt u start code places suffix := by
  refine ⟨len, ?_⟩
  intro i b lookup art place here
  unfold KeinLoopbefehl at clean
  exact False.elim ((clean i b lookup).1 art)

end Gabbro.Core.Beobachtung
