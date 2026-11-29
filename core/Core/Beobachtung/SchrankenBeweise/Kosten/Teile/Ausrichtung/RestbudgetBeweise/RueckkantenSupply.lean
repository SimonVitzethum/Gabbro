module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.RueckkantenBau
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Funktionsort

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A back-edge supply restricted to rows that are owned by a named function.
    Nameless rows belong to the loader band and to generated poll code; a frame
    that reads a nameless row cannot be inside a named activation. -/
def BackPairSupplyOrtNamed (code : List Befehl) (places : List (Option KostenRestOrt)) : Prop :=
  places.length = code.length ∧
  ∀ (i d : Nat) (b : Befehl) (owner : Identifier) (row : KostenRestZeile),
    code[i]? = some b → Rueckkantenbefehl d b → Beweglich b →
    places[i]? = some (some ⟨some owner, row⟩) →
    ∃ next, row = next.zahle 1 ∧ d ≤ i ∧
      places[i - d]? = some (some ⟨some owner, next⟩)

theorem BackPairSupplyOrt.named {code : List Befehl} {places : List (Option KostenRestOrt)}
    (supply : BackPairSupplyOrt code places) : BackPairSupplyOrtNamed code places := by
  obtain ⟨len, step⟩ := supply
  refine ⟨len, ?_⟩
  intro i d b owner row lookup edge moving here
  obtain ⟨slot, target, here', bound, there', pair⟩ := step i d b lookup edge moving
  have slotEq : slot = some ⟨some owner, row⟩ := by
    apply Option.some.inj
    rw [← here']
    exact here
  rcases pair with ⟨owner', next', slotPair, targetPair⟩ | ⟨noneSlot, noneTarget⟩
  · rw [slotEq] at slotPair
    simp only [Option.some.injEq, KostenRestOrt.mk.injEq] at slotPair
    rcases slotPair with ⟨ownerEq, rowEq⟩
    subst owner'
    subst row
    rw [targetPair] at there'
    exact ⟨next', rfl, bound, there'⟩
  · rw [slotEq] at noneSlot
    cases noneSlot

theorem BackPairSupplyOrtNamed.nil : BackPairSupplyOrtNamed [] [] := by
  refine ⟨rfl, ?_⟩
  intro i d b owner row lookup
  simp only [List.getElem?_nil] at lookup
  cases lookup

theorem BackPairSupplyOrtNamed.append {code tail : List Befehl}
    {places tailPlaces : List (Option KostenRestOrt)}
    (front : BackPairSupplyOrtNamed code places)
    (back : BackPairSupplyOrtNamed tail tailPlaces) :
    BackPairSupplyOrtNamed (code ++ tail) (places ++ tailPlaces) := by
  obtain ⟨len, step⟩ := front
  obtain ⟨tailLen, tailStep⟩ := back
  constructor
  · simp only [List.length_append, len, tailLen]
  · intro i d b owner row lookup edge moving here
    by_cases inside : i < code.length
    · have here' : places[i]? = some (some ⟨some owner, row⟩) := by
        rw [List.getElem?_append_left (by simpa only [len] using inside)] at here
        exact here
      obtain ⟨next, rowEq, bound, target⟩ := step i d b owner row
        ((List.getElem?_append_left inside).symm.trans lookup) edge moving here'
      refine ⟨next, rowEq, bound, ?_⟩
      · rw [List.getElem?_append_left (by rw [len]; omega : i - d < places.length)]
        exact target
    · have lower : code.length ≤ i := Nat.le_of_not_gt inside
      have here' : tailPlaces[i - code.length]? = some (some ⟨some owner, row⟩) := by
        rw [List.getElem?_append_right (by simpa only [len] using lower)] at here
        simpa only [len] using here
      obtain ⟨next, rowEq, bound, target⟩ := tailStep (i - code.length) d b owner row
        ((List.getElem?_append_right lower).symm.trans lookup) edge moving here'
      refine ⟨next, rowEq, ?_, ?_⟩
      · omega
      · rw [List.getElem?_append_right (by rw [len]; omega : places.length ≤ i - d)]
        have idx : i - d - places.length = (i - code.length) - d := by omega
        rw [idx]
        exact target

theorem BackPairSupplyOrtNamed.nameless {code : List Befehl}
    (owner : Option Identifier) (rows : List (Option KostenRestZeile))
    (len : rows.length = code.length) (allNone : ∀ i, i < rows.length → rows[i]? = some none) :
    BackPairSupplyOrtNamed code (rows.map (Option.map (fun row => KostenRestOrt.mk owner row))) := by
  refine ⟨by simp only [List.length_map, len], ?_⟩
  intro i d b namedOwner row lookup edge moving here
  have inside := (List.getElem?_eq_some_iff.mp lookup).1
  have empty := allNone i (by simpa only [len] using inside)
  simp only [List.getElem?_map, empty, Option.map_none] at here
  cases here

/-- The prologue of a measured function reserves straight-line code only. -/
private theorem measurePrologue_keinBack (measure : Option (Measure scope)) :
    KeinBackbefehl (measurePrologue measure).code := by
  cases measure with
  | none => simpa only [measurePrologue, Fragment.leer] using (KeinBackbefehl.nil)
  | some m =>
    simp only [measurePrologue, Fragment.anhaengen, Fragment.einzel]
    exact KeinBackbefehl.append (expr_keinBack 0 m.expression)
      (keinBack_einzel_von _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))

/-- The body of a function at depth zero is a disabled band: its back edges
    point inside the band and require no pair. -/
private theorem functionBody_gesperrt (measure : Option (Measure scope))
    (body : BracedBlock result scope) (name : Identifier) :
    BackPairSupplyOrtNamed
      ((measurePrologue measure).code ++ (bracedBlock body).code ++ [.rueckVoid])
      ((((⟨0, []⟩ : KostenRestZeile).vor (measurePrologue measure).code.length).map some ++
        List.replicate ((bracedBlock body).code.length + 1) none).map
          (fun row => Option.map (KostenRestOrt.mk (some name)) row)) := by
  have prolog : BackPairSupplyOrtNamed (measurePrologue measure).code
      (((⟨0, []⟩ : KostenRestZeile).vor (measurePrologue measure).code.length).map
        (fun row => some (KostenRestOrt.mk (some name) row))) := by
    apply BackPairSupplyOrt.named
    exact (BackPairSupply.of_keinBack (by simp only [KostenRestZeile.vor_laenge])
      (measurePrologue_keinBack measure)).mapOwner (some name)
  have tail : BackPairSupplyOrtNamed ((bracedBlock body).code ++ [.rueckVoid])
      ((List.replicate ((bracedBlock body).code.length + 1) none).map
        (fun row => Option.map (KostenRestOrt.mk (some name)) row)) := by
    apply BackPairSupplyOrtNamed.nameless (some name)
    · simp only [List.length_replicate, List.length_append, List.length_singleton]
    · intro i inside
      simp only [List.length_replicate] at inside
      simp only [List.getElem?_replicate, if_pos (by omega)]
  have mapSome (rows : List KostenRestZeile) :
      List.map (fun row => Option.map (KostenRestOrt.mk (some name)) row) (List.map some rows) =
        List.map (fun row => some (KostenRestOrt.mk (some name) row)) rows := by
    induction rows with
    | nil => rfl
    | cons row rest ih => simp only [List.map_cons, Option.map_some, ih]
  rw [List.map_append]
  rw [mapSome]
  simpa [List.map_append, Nat.add_assoc] using
    (BackPairSupplyOrtNamed.append prolog tail)

/-- The profile of one function supplies a pair at every back edge whose row is
    owned by that function. The disabled band at depth zero owns no row. -/
theorem funktionRestProfil_supplyOrtNamed (inner : Option KostenTabelle) (pc : Nat)
    (measure : Option (Measure scope)) (body : BracedBlock result scope) (name : Identifier)
    {rows : List (Option KostenRestZeile)}
    (profile : funktionRestProfil inner pc measure body = some rows) :
    BackPairSupplyOrtNamed
      ((measurePrologue measure).code ++ (bracedBlock body).code ++ [.rueckVoid])
      (rows.map (fun row => Option.map (KostenRestOrt.mk (some name)) row)) := by
  unfold funktionRestProfil at profile
  cases inner with
  | none =>
    cases profile
    exact functionBody_gesperrt measure body name
  | some table =>
    dsimp only at profile
    obtain ⟨bodyCost, hcost, profile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨bodyRows, bodyProfile, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    let returnRow : KostenRestZeile := ⟨1, []⟩
    have prolog : BackPairSupplyOrtNamed (measurePrologue measure).code
        (((returnRow.zahle bodyCost).vor (measurePrologue measure).code.length).map
          (fun row => some (KostenRestOrt.mk (some name) row))) := by
      apply BackPairSupplyOrt.named
      exact (BackPairSupply.of_keinBack (by simp only [KostenRestZeile.vor_laenge])
        (measurePrologue_keinBack measure)).mapOwner (some name)
    have bodySupply : BackPairSupplyOrtNamed (bracedBlock body).code
        (bodyRows.map (fun row => some (KostenRestOrt.mk (some name) row))) := by
      exact (bracedRestProfil_supply _ body _ _ bodyProfile).mapOwner (some name) |>.named
    have retSupply : BackPairSupply [.rueckVoid] [returnRow] := by
      apply BackPairSupply.of_keinBack
      · rfl
      · apply keinBack_singleton
        intro d h
        rcases h with h | ⟨_, h⟩ <;> cases h
    have ret : BackPairSupplyOrtNamed [.rueckVoid]
        ([some (KostenRestOrt.mk (some name) returnRow)]) :=
      (retSupply.mapOwner (some name)).named
    have mapSome (rows : List KostenRestZeile) :
        List.map (fun row => Option.map (KostenRestOrt.mk (some name)) row) (List.map some rows) =
          List.map (fun row => some (KostenRestOrt.mk (some name) row)) rows := by
      induction rows with
      | nil => rfl
      | cons row rest ih => simp only [List.map_cons, Option.map_some, ih]
    rw [List.map_append, List.map_append, mapSome, mapSome]
    simpa [List.append_assoc, returnRow] using
      (BackPairSupplyOrtNamed.append (BackPairSupplyOrtNamed.append prolog bodySupply) ret)

end Gabbro.Core.Beobachtung
