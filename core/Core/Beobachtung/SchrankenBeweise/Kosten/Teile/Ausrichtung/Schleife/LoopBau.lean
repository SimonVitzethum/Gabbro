module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.LoopSupply
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.LoopKein
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.SchleifenZeilen
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.ErsteZeile
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.RueckkantenLiftung
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Rueckkante.ProfilLaenge

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The start-side supply without the runtime pass bound. The bound is added at
    the tick, where the installed operand and the static table are available. -/
def LoopStartSupplyOrtBasis (start : Nat) (code : List Befehl)
    (places suffix : List (Option KostenRestOrt)) : Prop :=
  places.length = code.length ∧
  ∀ i b, code[i]? = some b → kostenTaktart b = .schleifenStart →
    ∀ place, places[i]? = some (some place) →
      ∃ (base : KostenRestZeile) (test cond body cleanup passes : Nat),
        place.zeile = base.zahle (cond + schleifenTestRest cond body cleanup passes) ∧
        (∀ p ∈ base.paesse, p.1 ≠ test) ∧
        (∀ src distance, b = .setzePasszahl src distance → test = start + i + distance) ∧
        (places ++ suffix)[i + 1]? = some (some ⟨place.name,
          ⟨1 + cleanup + base.fest + cond, (test, body + 1 + cond + 1) :: base.paesse⟩⟩) ∧
        (∀ lower upper index skip shadow missing,
          b = .forAnfang lower upper index skip shadow missing →
            test = start + i + 1 ∧ ∃ exit : KostenRestZeile,
              exit.paesse = base.paesse ∧ exit.fest ≤ base.fest ∧
              (places ++ suffix)[i + skip]? = some (some ⟨place.name, exit⟩))

/-- Both loop classes at once, so that one structural walk supplies both ticks. -/
def LoopSupplyOrtBasis (start : Nat) (code : List Befehl)
    (places suffix : List (Option KostenRestOrt)) : Prop :=
  LoopTestSupplyOrt start code places suffix ∧
  LoopStartSupplyOrtBasis start code places suffix

/-- The pass keys a continuation carries lie outside the slice that follows it. -/
def PassFrei (pc codeLen : Nat) (tail : KostenRestZeile) : Prop :=
  ∀ p ∈ tail.paesse, p.1 < pc ∨ pc + codeLen ≤ p.1

private theorem get_append {α : Type} {pre post : List α} {i : Nat} {a : α}
    (lower : pre.length ≤ i) (found : post[i - pre.length]? = some a) :
    (pre ++ post)[i]? = some a := by
  rw [List.getElem?_append_right lower]
  exact found

private theorem get_append_at {α : Type} {pre post : List α} {i : Nat} {a : α}
    (found : post[i]? = some a) : (pre ++ post)[pre.length + i]? = some a := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  exact found

private theorem mapOwner_get {places suffix : List (Option KostenRestOrt)} {i : Nat}
    {place : KostenRestOrt} {name : Option Identifier}
    (found : (places ++ suffix)[i]? = some (some place)) :
    ((places.map (Option.map (fun p => { p with name := name }))) ++
      (suffix.map (Option.map (fun p => { p with name := name }))))[i]? =
      some (some { place with name := name }) := by
  rw [← List.map_append, List.getElem?_map, found]
  rfl

/-- A straight-line band supplies nothing, whatever its owners are. -/
theorem LoopSupplyOrtBasis.of_keinLoop {start : Nat} {code : List Befehl}
    {places suffix : List (Option KostenRestOrt)} (len : places.length = code.length)
    (clean : KeinLoopbefehl code) : LoopSupplyOrtBasis start code places suffix := by
  refine ⟨LoopTestSupplyOrt.of_keinLoop len clean, ?_⟩
  refine ⟨len, ?_⟩
  intro i b lookup art place here
  exact False.elim ((clean i b lookup).1 art)

theorem LoopSupplyOrtBasis.append {start : Nat} {code tail : List Befehl}
    {places tailPlaces suffix : List (Option KostenRestOrt)}
    (front : LoopSupplyOrtBasis start code places (tailPlaces ++ suffix))
    (back : LoopSupplyOrtBasis (start + code.length) tail tailPlaces suffix) :
    LoopSupplyOrtBasis start (code ++ tail) (places ++ tailPlaces) suffix := by
  exact ⟨LoopTestSupplyOrt.append front.1 back.1, ?_⟩
  obtain ⟨len, step⟩ := front.2
  obtain ⟨tailLen, tailStep⟩ := back.2
  refine ⟨by simp only [List.length_append, len, tailLen], ?_⟩
  intro i b lookup art place here
  by_cases inside : i < code.length
  · obtain ⟨base, test, cond, body, cleanup, passes, row, fresh, whileAddr,
        successor, rangeAddr⟩ :=
      step i b ((List.getElem?_append_left inside).symm.trans lookup) art place
        ((List.getElem?_append_left (by rwa [len])).symm.trans here)
    refine ⟨base, test, cond, body, cleanup, passes, row, fresh, ?_, ?_, ?_⟩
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
    obtain ⟨base, test, cond, body, cleanup, passes, row, fresh, whileAddr,
        successor, rangeAddr⟩ :=
      tailStep (i - code.length) b
        ((List.getElem?_append_right lower).symm.trans lookup) art place here'
    refine ⟨base, test, cond, body, cleanup, passes, row, fresh, ?_, ?_, ?_⟩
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

theorem LoopSupplyOrtBasis.mapOwner {start : Nat} {code : List Befehl}
    {places suffix : List (Option KostenRestOrt)} (name : Option Identifier)
    (supply : LoopSupplyOrtBasis start code places suffix) :
    LoopSupplyOrtBasis start code
      (places.map (Option.map (fun place => { place with name := name })))
      (suffix.map (Option.map (fun place => { place with name := name }))) := by
  obtain ⟨testSupply, startSupply⟩ := supply
  refine ⟨?_, ?_⟩
  · obtain ⟨len, step⟩ := testSupply
    refine ⟨by simp only [List.length_map, len], ?_⟩
    intro i b lookup art place here
    have here' : places[i]? = some (some place) := by
      rw [List.getElem?_map] at here
      cases hslot : places[i]? with
      | none => simp only [hslot, Option.map_none] at here; cases here
      | some slot =>
          simp only [hslot, Option.map_some] at here
          cases slot with
          | none => cases here
          | some old =>
              cases Option.some.inj here
              simp only [KostenRestOrt.mk.injEq] at *
              simp only [hslot]
              exact rfl
    obtain ⟨bodyRow, exitRow, cycle, outer, shape, bodyShape, bodyTicks, exitShape,
      exitTicks, atBody, atExit⟩ := step i b lookup art place here'
    refine ⟨bodyRow, exitRow, cycle, outer, shape, bodyShape, bodyTicks, exitShape,
      exitTicks, ?_, ?_⟩
    · exact mapOwner_get atBody
    · exact mapOwner_get atExit
  · obtain ⟨len, step⟩ := startSupply
    refine ⟨by simp only [List.length_map, len], ?_⟩
    intro i b lookup art place here
    have here' : places[i]? = some (some place) := by
      rw [List.getElem?_map] at here
      cases hslot : places[i]? with
      | none => simp only [hslot, Option.map_none] at here; cases here
      | some slot =>
          simp only [hslot, Option.map_some] at here
          cases slot with
          | none => cases here
          | some old =>
              cases Option.some.inj here
              simp only [hslot]
              rfl
    obtain ⟨base, test, cond, body, cleanup, passes, row, fresh, whileAddr,
      successor, rangeAddr⟩ := step i b lookup art place here'
    refine ⟨base, test, cond, body, cleanup, passes, row, fresh, whileAddr, ?_, ?_⟩
    · exact mapOwner_get successor
    · intro lower upper index skip shadow missing eq
      obtain ⟨testAddr, exit, paesse, fest, atExit⟩ :=
        rangeAddr lower upper index skip shadow missing eq
      refine ⟨testAddr, exit, paesse, fest, ?_⟩
      exact mapOwner_get atExit

end Gabbro.Core.Beobachtung
