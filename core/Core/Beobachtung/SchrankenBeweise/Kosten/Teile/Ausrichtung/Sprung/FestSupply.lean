module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.ProfilQuellen
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.Restgrundlagen

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Every forward target of an instruction in this segment stays inside it. -/
def VorZielInnen (code : List Befehl) (pcStart : Nat) : Prop :=
  ∀ offset b target, offset < code.length → code[offset]? = some b →
    target ∈ vorwaertsZiele b (pcStart + offset) → target ≤ pcStart + code.length

theorem vorZielInnen_of_keinVor (code : List Befehl) (pc : Nat)
    (clean : ∀ offset b, offset < code.length → code[offset]? = some b →
      vorwaertsZiele b (pc + offset) = []) :
    VorZielInnen code pc := by
  intro offset b target below head member
  rw [clean offset b below head] at member
  cases member

/-- The fixed reservation of a straight-line row at an offset inside it. -/
theorem zahle_zahle (tail : KostenRestZeile) (a b : Nat) :
    (tail.zahle a).zahle b = tail.zahle (a + b) := by
  simp only [KostenRestZeile.zahle]
  congr 1
  omega

theorem vorFestAt (tail : KostenRestZeile) (extra len offset : Nat)
    (below : offset < len) :
    ((tail.zahle extra).vor len)[offset]? = some (tail.zahle (extra + (len - offset))) := by
  rw [KostenRestZeile.vor_get?]
  simp only [if_pos below]
  rw [zahle_zahle]

/-- The forward-edge row supply of one aligned segment, priced by fixed
    reservations. The first row charges at most the declared cost above the
    tail; a forward edge either spends inside the segment or pays the tail. -/
def FestSupply (code : List Befehl) (rows : KostenRestProfil) (pcStart : Nat)
    (tail : KostenRestZeile) (cost : Nat) : Prop :=
  rows.length = code.length ∧
  (∀ i, i < rows.length → ∃ row, rows[i]? = some row ∧ row.fest ≤ tail.fest + cost) ∧
  ∀ offset b target, offset < code.length → code[offset]? = some b →
    target ∈ vorwaertsZiele b (pcStart + offset) → pcStart + offset < target →
    ((target < pcStart + rows.length →
      ∃ src dst, rows[offset]? = some src ∧ rows[target - pcStart]? = some dst ∧
        dst.fest + 1 ≤ src.fest) ∧
     (pcStart + rows.length ≤ target →
      ∃ src, rows[offset]? = some src ∧ tail.fest + 1 ≤ src.fest))

theorem FestSupply.vor (code : List Befehl) (tail : KostenRestZeile)
    (extra : Nat) (pc : Nat) :
    FestSupply code ((tail.zahle extra).vor code.length) pc tail (extra + code.length) := by
  unfold FestSupply
  refine ⟨KostenRestZeile.laengeVor _ _, ?_, ?_⟩
  · intro i below
    have belowCode : i < code.length := by
      simpa only [KostenRestZeile.laengeVor] using below
    refine ⟨tail.zahle (extra + (code.length - i)), ?_, ?_⟩
    · exact vorFestAt tail extra code.length i belowCode
    · simp only [KostenRestZeile.zahle]
      omega
  · intro offset b target below head member advance
    constructor
    · intro inside
      have lenEq := KostenRestZeile.laengeVor tail code.length
      rw [← lenEq] at below
      simp only [KostenRestZeile.laengeVor] at inside
      have pcLe : pc ≤ target := by omega
      have dstBelow : target - pc < code.length :=
        (Nat.sub_lt_iff_lt_add pcLe).mpr (by omega)
      have belowCode : offset < code.length := by
        simpa only [KostenRestZeile.laengeVor] using below
      refine ⟨tail.zahle (extra + (code.length - offset)),
        tail.zahle (extra + (code.length - (target - pc))), ?_, ?_, ?_⟩
      · exact vorFestAt tail extra code.length offset belowCode
      · exact vorFestAt tail extra code.length (target - pc) dstBelow
      · simp only [KostenRestZeile.zahle]
        omega
    · intro _
      refine ⟨tail.zahle (extra + (code.length - offset)), ?_, ?_⟩
      · exact vorFestAt tail extra code.length offset (by
          simpa only [KostenRestZeile.laengeVor] using below)
      · simp only [KostenRestZeile.zahle]
        omega

/-- A single row reserved one tick above the tail supplies the exit
    reservation. -/
theorem FestSupply.einzel (pc : Nat) (b : Befehl) (tail : KostenRestZeile) :
    FestSupply [b] [tail.zahle 1] pc tail 1 := by
  unfold FestSupply
  refine ⟨rfl, ?_, ?_⟩
  · intro i below
    simp only [List.length_singleton] at below
    have eq : i = 0 := by omega
    subst i
    exact ⟨tail.zahle 1, rfl, by simp only [KostenRestZeile.zahle]; omega⟩
  · intro offset b' target below head member advance
    simp only [List.length_singleton] at below
    have eq : offset = 0 := by omega
    subst offset
    simp only [List.getElem?_cons_zero] at head
    cases head
    constructor
    · intro inside
      simp only [List.length_singleton] at inside
      omega
    · intro _
      exact ⟨tail.zahle 1, rfl, by simp only [KostenRestZeile.zahle]; omega⟩

/-- Two adjacent segments compose when the left one keeps its forward targets
    inside and its tail reserves the right segment's cost. -/
theorem FestSupply.append {codeL codeR : List Befehl} {rowsL rowsR : KostenRestProfil}
    {pcStart : Nat} {tailL tailR : KostenRestZeile} {costL costR : Nat}
    (left : FestSupply codeL rowsL pcStart tailL costL)
    (right : FestSupply codeR rowsR (pcStart + rowsL.length) tailR costR)
    (tailMatch : tailL.fest = tailR.fest + costR) :
    FestSupply (codeL ++ codeR) (rowsL ++ rowsR) pcStart tailR (costL + costR) := by
  unfold FestSupply at left right ⊢
  rcases left with ⟨lenL, boundL, edgesL⟩
  rcases right with ⟨lenR, boundR, edgesR⟩
  refine ⟨by simp only [List.length_append, lenL, lenR], ?_, ?_⟩
  · intro i below
    rw [List.length_append] at below
    by_cases inLeft : i < rowsL.length
    · obtain ⟨row, found, bound⟩ := boundL i inLeft
      exact ⟨row, by rw [List.getElem?_append_left inLeft]; exact found, by
        rw [tailMatch] at bound
        omega⟩
    · obtain ⟨row, found, bound⟩ := boundR (i - rowsL.length) (by omega)
      exact ⟨row, by rw [List.getElem?_append_right (Nat.le_of_not_gt inLeft)]; exact found,
        by omega⟩
  · intro offset b target below head member advance
    by_cases inLeft : offset < codeL.length
    · have headL : codeL[offset]? = some b := by
        rw [← List.getElem?_append_left inLeft]
        exact head
      have edge := edgesL offset b target inLeft headL member advance
      constructor
      · intro targetInside
        by_cases insideL : target < pcStart + rowsL.length
        · obtain ⟨src, dst, atSrc, atDst, drop⟩ := edge.1 insideL
          refine ⟨src, dst, ?_, ?_, drop⟩
          · rw [List.getElem?_append_left (by rw [lenL]; exact inLeft)]
            exact atSrc
          · rw [List.getElem?_append_left (by rw [lenL]; omega)]
            exact atDst
        · obtain ⟨src, atSrc, bound⟩ := edge.2 (by omega)
          have seamOrRight : rowsL.length ≤ target - pcStart := by omega
          have targetInConcat : target - pcStart < rowsL.length + rowsR.length := by
            simp only [List.length_append] at targetInside
            omega
          obtain ⟨dst, atDst, boundDst⟩ := boundR (target - pcStart - rowsL.length) (by omega)
          refine ⟨src, dst, ?_, ?_, ?_⟩
          · rw [List.getElem?_append_left (by rw [lenL]; exact inLeft)]
            exact atSrc
          · rw [List.getElem?_append_right seamOrRight]
            have idx : target - pcStart - rowsL.length = target - pcStart - rowsL.length := rfl
            exact atDst
          · rw [tailMatch] at bound
            omega
      · intro outside
        obtain ⟨src, atSrc, bound⟩ := edge.2 (by
          rw [List.length_append, lenL, lenR] at outside
          omega)
        rw [tailMatch] at bound
        refine ⟨src, ?_, ?_⟩
        · rw [List.getElem?_append_left (by rw [lenL]; exact inLeft)]
          exact atSrc
        · omega
    · have offsetGe : codeL.length ≤ offset := Nat.le_of_not_gt inLeft
      have headR : codeR[offset - codeL.length]? = some b := by
        rw [← List.getElem?_append_right offsetGe]
        exact head
      have offsetSub : offset - codeL.length = offset - rowsL.length := by rw [lenL]
      rw [offsetSub] at headR
      have pcEq : (pcStart + rowsL.length) + (offset - rowsL.length) = pcStart + offset := by omega
      have shiftedMember : target ∈ vorwaertsZiele b ((pcStart + rowsL.length) + (offset - rowsL.length)) := by
        rw [pcEq]
        exact member
      have hcancel : offset - codeL.length + codeL.length = offset :=
        Nat.sub_add_cancel offsetGe
      have belowSum : offset < codeL.length + codeR.length := by
        simpa only [List.length_append] using below
      have subBelow : offset - rowsL.length < codeR.length := by
        rw [lenL]
        omega
      have edge := edgesR (offset - rowsL.length) b target subBelow headR shiftedMember (by omega)
      have rightSource : rowsL.length ≤ offset := by rw [lenL]; exact offsetGe
      constructor
      · intro targetInside
        obtain ⟨src, dst, atSrc, atDst, drop⟩ := edge.1 (by
          rw [List.length_append, lenL, lenR] at targetInside
          omega)
        have idx : target - pcStart = rowsL.length + (target - (pcStart + rowsL.length)) := by omega
        refine ⟨src, dst, ?_, ?_, drop⟩
        · rw [List.getElem?_append_right rightSource]
          exact atSrc
        · rw [List.getElem?_append_right (by omega), idx]
          simpa only [Nat.add_sub_cancel_left] using atDst
      · intro outside
        obtain ⟨src, atSrc, bound⟩ := edge.2 (by
          rw [List.length_append] at outside
          omega)
        refine ⟨src, ?_, bound⟩
        rw [List.getElem?_append_right rightSource]
        exact atSrc

end Gabbro.Core.Beobachtung
