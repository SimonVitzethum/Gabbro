module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.Vor.VorSupplyOrt
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.Vor.VorSupplySemantik

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A forward step between two named reservation rows keeps the owner and
    releases exactly one tick. -/
def VorSprung (p p' : KostenRestOrt) (counts : Nat → Option Nat) : Prop :=
  p'.name.map Subtype.val = p.name.map Subtype.val ∧
  p'.zeile.wert counts + 1 ≤ p.zeile.wert counts

/-- A suffix-carrying forward supply. Every named row of a forward command in
    `places` has a named target row in `places ++ suffix`, with the same owner
    and one tick less. The suffix holds the rows that follow this band in the
    enclosing fragment; forward edges that leave the band are then still paid
    from a real row instead of an abstract tail reservation. -/
def VorSupplySuffix (code : List Befehl) (places suffix : List (Option KostenRestOrt))
    (pcStart : Nat) (counts : Nat → Option Nat) : Prop :=
  places.length = code.length ∧
  ∀ i b target p,
    code[i]? = some b → kostenTaktart b = .vorwaertskante →
    target ∈ Vorziel.vorZiele (pcStart + i) b → pcStart + i < target →
    places[i]? = some (some p) →
    ∃ p', (places ++ suffix)[target - pcStart]? = some (some p') ∧ VorSprung p p' counts

theorem VorSupplySuffix.nil (suffix : List (Option KostenRestOrt)) (pc : Nat)
    (counts : Nat → Option Nat) : VorSupplySuffix [] [] suffix pc counts := by
  refine ⟨rfl, ?_⟩
  intro i b target p head
  simp only [List.getElem?_nil, reduceCtorEq] at head

/-- Consecutive bands compose when the left supply already carries the right
    band (and everything behind it) as its suffix. This is the analogue of
    `RufSupply.append`: a target reached from the left is looked up in the same
    concatenation, and a target reached from the right is shifted by the left
    band's length. -/
theorem VorSupplySuffix.append {codeL codeR : List Befehl}
    {placesL placesR suffix : List (Option KostenRestOrt)} {pcStart : Nat}
    {counts : Nat → Option Nat}
    (front : VorSupplySuffix codeL placesL (placesR ++ suffix) pcStart counts)
    (back : VorSupplySuffix codeR placesR suffix (pcStart + placesL.length) counts) :
    VorSupplySuffix (codeL ++ codeR) (placesL ++ placesR) suffix pcStart counts := by
  obtain ⟨lenL, stepL⟩ := front
  obtain ⟨lenR, stepR⟩ := back
  refine ⟨by simp only [List.length_append, lenL, lenR], ?_⟩
  intro i b target p head art member advance place
  by_cases inside : i < codeL.length
  · have headL : codeL[i]? = some b := by
      rw [← List.getElem?_append_left inside]
      exact head
    have placeL : placesL[i]? = some (some p) := by
      have placeIdx : i < placesL.length := by simpa only [lenL] using inside
      rw [List.getElem?_append_left placeIdx] at place
      exact place
    obtain ⟨p', found, sprung⟩ := stepL i b target p headL art member advance placeL
    refine ⟨p', ?_, sprung⟩
    simpa only [List.append_assoc] using found
  · have lower : codeL.length ≤ i := Nat.le_of_not_gt inside
    have headR : codeR[i - codeL.length]? = some b := by
      rw [← List.getElem?_append_right lower]
      exact head
    have pcEq : (pcStart + placesL.length) + (i - placesL.length) = pcStart + i := by
      rw [lenL]
      omega
    have member' : target ∈ Vorziel.vorZiele
        ((pcStart + placesL.length) + (i - placesL.length)) b := by
      rw [pcEq]
      exact member
    have lowerPlaces : placesL.length ≤ i := by simpa only [lenL] using lower
    have headR' : codeR[i - placesL.length]? = some b := by simpa only [lenL] using headR
    have placeR : placesR[i - placesL.length]? = some (some p) := by
      rw [List.getElem?_append_right lowerPlaces] at place
      exact place
    have advance' : pcStart + placesL.length + (i - placesL.length) < target := by
      rw [pcEq]
      exact advance
    obtain ⟨p', found, sprung⟩ :=
      stepR (i - placesL.length) b target p headR' art member' advance' placeR
    refine ⟨p', ?_, sprung⟩
    rw [List.append_assoc, List.getElem?_append_right (by omega : placesL.length ≤ target - pcStart)]
    have idx : target - pcStart - placesL.length = target - (pcStart + placesL.length) := by omega
    rw [idx]
    exact found

/-- A band with no named rows imposes no forward obligation. -/
theorem VorSupplySuffix.keinNamed {code : List Befehl} {places suffix : List (Option KostenRestOrt)}
    {pcStart : Nat} {counts : Nat → Option Nat}
    (len : places.length = code.length)
    (allNone : ∀ i, i < places.length → places[i]? = some none) :
    VorSupplySuffix code places suffix pcStart counts := by
  refine ⟨len, ?_⟩
  intro i b target p head art member advance place
  have iLt : i < code.length := (List.getElem?_eq_some_iff.mp head).1
  have inside : i < places.length := by omega
  rw [allNone i inside] at place
  cases place

/-- The unnamed counterpart: every forward row finds a cheaper target row in
    the band plus its suffix. -/
def VorSupplySuffixPlain (code : List Befehl) (rows suffix : KostenRestProfil)
    (pcStart : Nat) (counts : Nat → Option Nat) : Prop :=
  rows.length = code.length ∧
  ∀ i b target row,
    code[i]? = some b → kostenTaktart b = .vorwaertskante →
    target ∈ Vorziel.vorZiele (pcStart + i) b → pcStart + i < target →
    rows[i]? = some row →
    ∃ row', (rows ++ suffix)[target - pcStart]? = some row' ∧
      row'.wert counts + 1 ≤ row.wert counts

/-- Attaching one owner turns a plain supply into a named one. -/
theorem VorSupplySuffixPlain.mapOrt (code : List Befehl) (rows suffix : KostenRestProfil)
    (pcStart : Nat) (owner : Option Identifier) (counts : Nat → Option Nat)
    (supply : VorSupplySuffixPlain code rows suffix pcStart counts) :
    VorSupplySuffix code (rows.map (fun row => some ⟨owner, row⟩))
      (suffix.map (fun row => some ⟨owner, row⟩)) pcStart counts := by
  obtain ⟨len, step⟩ := supply
  refine ⟨by simpa only [List.length_map] using len, ?_⟩
  intro i b target p head art member advance place
  rw [List.getElem?_map] at place
  cases hrow : rows[i]? with
  | none => simp only [hrow, Option.map_none, reduceCtorEq] at place
  | some row =>
      simp only [hrow, Option.map_some, Option.some.injEq] at place
      subst p
      obtain ⟨row', found, drop⟩ := step i b target row head art member advance hrow
      refine ⟨⟨owner, row'⟩, ?_, ?_⟩
      · rw [← List.map_append, List.getElem?_map, found]
        rfl
      · exact ⟨rfl, drop⟩

/-- An empty band imposes no forward obligation. -/
theorem VorSupplySuffixPlain.nil (suffix : KostenRestProfil) (pc : Nat)
    (counts : Nat → Option Nat) : VorSupplySuffixPlain [] [] suffix pc counts := by
  unfold VorSupplySuffixPlain
  refine ⟨rfl, ?_⟩
  intro i b target row head
  simp only [List.getElem?_nil, reduceCtorEq] at head

theorem VorSupplySuffixPlain.append {codeL codeR : List Befehl}
    {rowsL rowsR suffix : KostenRestProfil} {pcStart : Nat} {counts : Nat → Option Nat}
    (front : VorSupplySuffixPlain codeL rowsL (rowsR ++ suffix) pcStart counts)
    (back : VorSupplySuffixPlain codeR rowsR suffix (pcStart + rowsL.length) counts) :
    VorSupplySuffixPlain (codeL ++ codeR) (rowsL ++ rowsR) suffix pcStart counts := by
  obtain ⟨lenL, stepL⟩ := front
  obtain ⟨lenR, stepR⟩ := back
  refine ⟨by simp only [List.length_append, lenL, lenR], ?_⟩
  intro i b target row head art member advance here
  by_cases inside : i < codeL.length
  · have headL : codeL[i]? = some b := by
      rw [← List.getElem?_append_left inside]
      exact head
    have hereL : rowsL[i]? = some row := by
      rw [List.getElem?_append_left (by simpa only [lenL] using inside)] at here
      exact here
    obtain ⟨row', found, drop⟩ := stepL i b target row headL art member advance hereL
    refine ⟨row', ?_, drop⟩
    simpa only [List.append_assoc] using found
  · have lower : codeL.length ≤ i := Nat.le_of_not_gt inside
    have headR : codeR[i - codeL.length]? = some b := by
      rw [← List.getElem?_append_right lower]
      exact head
    have pcEq : (pcStart + rowsL.length) + (i - rowsL.length) = pcStart + i := by
      rw [lenL]
      omega
    have member' : target ∈ Vorziel.vorZiele
        ((pcStart + rowsL.length) + (i - rowsL.length)) b := by
      rw [pcEq]
      exact member
    have lowerRows : rowsL.length ≤ i := by simpa only [lenL] using lower
    have headR' : codeR[i - rowsL.length]? = some b := by simpa only [lenL] using headR
    have hereR : rowsR[i - rowsL.length]? = some row := by
      rw [List.getElem?_append_right lowerRows] at here
      exact here
    obtain ⟨row', found, drop⟩ :=
      stepR (i - rowsL.length) b target row headR' art member'
        (by rw [pcEq]; exact advance) hereR
    refine ⟨row', ?_, drop⟩
    rw [List.append_assoc, List.getElem?_append_right (by omega : rowsL.length ≤ target - pcStart)]
    have idx : target - pcStart - rowsL.length = target - (pcStart + rowsL.length) := by omega
    rw [idx]
    exact found

end Gabbro.Core.Beobachtung
