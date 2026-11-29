module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.VorZielInnen
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.Restgrundlagen

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A generated band of rows with one owner, priced above a tail reservation. -/
def vorBand (tail : KostenRestZeile) (extra ticks : Nat) (owner : Option Identifier) :
    List (Option KostenRestOrt) :=
  ((tail.zahle extra).vor ticks).map (fun row => some ⟨owner, row⟩)

theorem vorBand_laenge (tail : KostenRestZeile) (extra ticks : Nat) (owner : Option Identifier) :
    (vorBand tail extra ticks owner).length = ticks := by
  simp only [vorBand, List.length_map, KostenRestZeile.laengeVor]

theorem vorBand_get? (tail : KostenRestZeile) (extra ticks i : Nat)
    (owner : Option Identifier) :
    (vorBand tail extra ticks owner)[i]? =
      if i < ticks then some (some ⟨owner, (tail.zahle extra).zahle (ticks - i)⟩) else none := by
  unfold vorBand
  rw [List.getElem?_map, KostenRestZeile.vor_get?]
  split <;> rfl

/-- The forward supply of one aligned band with a fixed owner. A forward edge
    that stays inside the band reaches a cheaper row; one that leaves it pays
    the tail tick. -/
def VorSupplyOrtBand (code : List Befehl) (rows : List (Option KostenRestOrt))
    (pcStart : Nat) (tail : KostenRestZeile) (cost : Nat) (owner : Option Identifier)
    (counts : Nat → Option Nat) : Prop :=
  rows.length = code.length ∧
  (∀ i, i < rows.length → ∃ row, rows[i]? = some (some ⟨owner, row⟩) ∧
    row.wert counts ≤ tail.wert counts + cost) ∧
  ∀ i b target row,
    code[i]? = some b → kostenTaktart b = .vorwaertskante →
    target ∈ Vorziel.vorZiele (pcStart + i) b → pcStart + i < target →
    rows[i]? = some (some ⟨owner, row⟩) →
    ((target < pcStart + rows.length →
      ∃ row', rows[target - pcStart]? = some (some ⟨owner, row'⟩) ∧
        row'.wert counts + 1 ≤ row.wert counts) ∧
     (pcStart + rows.length ≤ target → tail.wert counts + 1 ≤ row.wert counts))

theorem VorSupplyOrtBand.vor (code : List Befehl) (tail : KostenRestZeile)
    (extra pc cost : Nat) (owner : Option Identifier) (counts : Nat → Option Nat)
    (costBound : extra + code.length ≤ cost) :
    VorSupplyOrtBand code (vorBand tail extra code.length owner) pc tail cost owner counts := by
  unfold VorSupplyOrtBand
  refine ⟨vorBand_laenge _ _ _ _, ?_, ?_⟩
  · intro i below
    rw [vorBand_laenge] at below
    rw [vorBand_get?]
    rw [if_pos below]
    refine ⟨(tail.zahle extra).zahle (code.length - i), rfl, ?_⟩
    rw [KostenRestZeile.wertZahle, KostenRestZeile.wertZahle]
    have hle : code.length - i ≤ code.length := Nat.sub_le _ _
    omega
  · intro i b target row head art targetMember advance slot
    have iBelow : i < code.length := by
      by_contra h
      rw [vorBand_get?, if_neg h] at slot
      cases slot
    rw [vorBand_get?, if_pos iBelow] at slot
    simp only [Option.some.injEq, KostenRestOrt.mk.injEq] at slot
    rcases slot with ⟨_, hrow⟩
    subst row
    constructor
    · intro inside
      rw [vorBand_laenge] at inside
      have dstBelow : target - pc < code.length := by omega
      rw [vorBand_get?]
      rw [if_pos dstBelow]
      refine ⟨(tail.zahle extra).zahle (code.length - (target - pc)), rfl, ?_⟩
      simp only [KostenRestZeile.wertZahle]
      have hle : code.length - (target - pc) ≤ code.length := Nat.sub_le _ _
      have hiDst : i + 1 ≤ target - pc := by omega
      omega
    · intro _
      rw [KostenRestZeile.wertZahle, KostenRestZeile.wertZahle]
      have hle : 1 ≤ code.length - i := Nat.succ_le_iff.mpr (Nat.sub_pos_of_lt iBelow)
      omega

theorem VorSupplyOrtBand.nil (pc : Nat) (tail : KostenRestZeile) (cost : Nat)
    (owner : Option Identifier) (counts : Nat → Option Nat) :
    VorSupplyOrtBand [] [] pc tail cost owner counts := by
  unfold VorSupplyOrtBand
  refine ⟨rfl, ?_, ?_⟩
  · intro i below
    simp only [List.length_nil] at below
    exact (Nat.not_lt_zero i below).elim
  · intro i b target row head
    simp only [List.getElem?_nil] at head
    cases head

theorem VorSupplyOrtBand.append {codeL codeR : List Befehl}
    {rowsL rowsR : List (Option KostenRestOrt)} {pcStart : Nat}
    {tailL tailR : KostenRestZeile} {costL costR : Nat} {owner : Option Identifier}
    {counts : Nat → Option Nat}
    (left : VorSupplyOrtBand codeL rowsL pcStart tailL costL owner counts)
    (right : VorSupplyOrtBand codeR rowsR (pcStart + rowsL.length) tailR costR owner counts)
    (tailMatch : tailL.wert counts = tailR.wert counts + costR) :
    VorSupplyOrtBand (codeL ++ codeR) (rowsL ++ rowsR) pcStart tailR (costL + costR) owner counts := by
  unfold VorSupplyOrtBand at left right ⊢
  rcases left with ⟨lenL, boundL, edgesL⟩
  rcases right with ⟨lenR, boundR, edgesR⟩
  refine ⟨by simp only [List.length_append, lenL, lenR], ?_, ?_⟩
  · intro i below
    rw [List.length_append] at below
    by_cases inLeft : i < rowsL.length
    · rw [List.getElem?_append_left inLeft]
      obtain ⟨row, found, bound⟩ := boundL i inLeft
      refine ⟨row, found, ?_⟩
      omega
    · rw [List.getElem?_append_right (Nat.le_of_not_gt inLeft)]
      obtain ⟨row, found, bound⟩ := boundR (i - rowsL.length) (by omega)
      refine ⟨row, found, ?_⟩
      omega
  · intro i b target row head art member advance slot
    by_cases inLeft : i < codeL.length
    · have headL : codeL[i]? = some b := by
        rw [← List.getElem?_append_left inLeft]
        exact head
      have slotL : rowsL[i]? = some (some ⟨owner, row⟩) := by
        rw [List.getElem?_append_left (by rw [lenL]; exact inLeft)] at slot
        exact slot
      obtain ⟨inside, outside⟩ := edgesL i b target row headL art member advance slotL
      constructor
      · intro targetInside
        rw [List.length_append] at targetInside
        by_cases insideL : target < pcStart + rowsL.length
        · obtain ⟨row', found, drop⟩ := inside insideL
          refine ⟨row', ?_, drop⟩
          rw [List.getElem?_append_left (by rw [lenL]; omega)]
          exact found
        · have tailBound := outside (by omega)
          have dstBelow : target - pcStart - rowsL.length < rowsR.length := by omega
          obtain ⟨dst, found, boundDst⟩ := boundR (target - pcStart - rowsL.length) dstBelow
          refine ⟨dst, ?_, ?_⟩
          · rw [List.getElem?_append_right (by omega : rowsL.length ≤ target - pcStart)]
            exact found
          · omega
      · intro targetOutside
        rw [List.length_append] at targetOutside
        have hb := outside (by omega)
        omega
    · have offsetGe : codeL.length ≤ i := Nat.le_of_not_gt inLeft
      have headR : codeR[i - codeL.length]? = some b := by
        rw [← List.getElem?_append_right offsetGe]
        exact head
      have iL : i - codeL.length = i - rowsL.length := by rw [lenL]
      rw [iL] at headR
      have pcEq : (pcStart + rowsL.length) + (i - rowsL.length) = pcStart + i := by omega
      have member' : target ∈ Vorziel.vorZiele ((pcStart + rowsL.length) + (i - rowsL.length)) b := by
        rw [pcEq]
        exact member
      have slotR : rowsR[i - rowsL.length]? = some (some ⟨owner, row⟩) := by
        rw [List.getElem?_append_right (by rw [lenL]; exact offsetGe)] at slot
        exact slot
      obtain ⟨inside, outside⟩ := edgesR (i - rowsL.length) b target row headR art member'
        (by omega) slotR
      constructor
      · intro targetInside
        rw [List.length_append] at targetInside
        obtain ⟨row', found, drop⟩ := inside (by omega)
        refine ⟨row', ?_, drop⟩
        rw [List.getElem?_append_right (by omega : rowsL.length ≤ target - pcStart)]
        have idx : target - pcStart - rowsL.length = target - (pcStart + rowsL.length) := by omega
        rw [idx]
        exact found
      · intro targetOutside
        rw [List.length_append] at targetOutside
        exact outside (by omega)


/-- The unnamed forward supply of one aligned band. -/
def VorSupplyBand (code : List Befehl) (rows : List KostenRestZeile) (pcStart : Nat)
    (tail : KostenRestZeile) (cost : Nat) (counts : Nat → Option Nat) : Prop :=
  rows.length = code.length ∧
  (∀ i, i < rows.length → ∃ row, rows[i]? = some row ∧
    row.wert counts ≤ tail.wert counts + cost) ∧
  ∀ i b target row,
    code[i]? = some b → kostenTaktart b = .vorwaertskante →
    target ∈ Vorziel.vorZiele (pcStart + i) b → pcStart + i < target →
    rows[i]? = some row →
    ((target < pcStart + rows.length →
      ∃ row', rows[target - pcStart]? = some row' ∧
        row'.wert counts + 1 ≤ row.wert counts) ∧
     (pcStart + rows.length ≤ target → tail.wert counts + 1 ≤ row.wert counts))

/-- Attaching one owner turns an unnamed band into a named one. -/
theorem VorSupplyBand.mapOrt (code : List Befehl) (rows : List KostenRestZeile)
    (pcStart : Nat) (tail : KostenRestZeile) (cost : Nat) (owner : Option Identifier)
    (counts : Nat → Option Nat)
    (supply : VorSupplyBand code rows pcStart tail cost counts) :
    VorSupplyOrtBand code (rows.map (fun row => some ⟨owner, row⟩))
      pcStart tail cost owner counts := by
  unfold VorSupplyBand at supply
  unfold VorSupplyOrtBand
  rcases supply with ⟨len, bound, edges⟩
  refine ⟨by simpa only [List.length_map] using len, ?_, ?_⟩
  · intro i below
    rw [List.length_map] at below
    obtain ⟨row, slot, value⟩ := bound i below
    refine ⟨row, ?_, value⟩
    rw [List.getElem?_map, slot]
    rfl
  · intro i b target row head art member advance slot
    rw [List.getElem?_map] at slot
    have hi : rows[i]? = some row := by
      cases h : rows[i]? with
      | none => rw [h] at slot; cases slot
      | some r =>
          rw [h] at slot
          have hEq : (some (some (KostenRestOrt.mk owner r)) : Option (Option KostenRestOrt)) =
              some (some ⟨owner, row⟩) := slot
          have hpair : True ∧ r = row := by
            simpa only [Option.some.injEq, KostenRestOrt.mk.injEq] using hEq
          have hrow : r = row := hpair.2
          subst row
          rfl
    obtain ⟨inside, outside⟩ := edges i b target row head art member advance hi
    constructor
    · intro targetInside
      rw [List.length_map] at targetInside
      obtain ⟨row', found, drop⟩ := inside targetInside
      refine ⟨row', ?_, drop⟩
      rw [List.getElem?_map, found]
      rfl
    · intro hout
      exact outside (by simpa only [List.length_map] using hout)

end Gabbro.Core.Beobachtung
