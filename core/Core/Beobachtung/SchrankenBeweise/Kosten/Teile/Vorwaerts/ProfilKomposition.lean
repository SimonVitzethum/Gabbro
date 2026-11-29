module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.ProfilBau

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem getRight {α : Type} (a b : List α) {i : Nat} (h : a.length ≤ i) :
    (a ++ b)[i]? = b[i - a.length]? := List.getElem?_append_right h

/-- Two consecutive segments compose: an edge leaving the first meets the
    second with exactly the tail the first had reserved for it. -/
theorem ProfilGueltig.append {codeL codeR : List Befehl} {rowsL rowsR : List KostenRestZeile}
    {pcStart : Nat} {tailL tailR : KostenRestZeile} {costL costR : Nat}
    (counts : Nat → Option Nat)
    (left : ProfilGueltig codeL rowsL pcStart tailL costL counts)
    (right : ProfilGueltig codeR rowsR (pcStart + rowsL.length) tailR costR counts)
    (tailMatch : tailL = tailR.zahle costR) :
    ProfilGueltig (codeL ++ codeR) (rowsL ++ rowsR) pcStart tailR (costL + costR) counts := by
  unfold ProfilGueltig at left right ⊢
  rcases left with ⟨lenL, upperL, edgesL⟩
  rcases right with ⟨lenR, upperR, edgesR⟩
  have lenEq : (rowsL ++ rowsR).length = rowsL.length + rowsR.length := by simp only [List.length_append]
  constructor
  · simpa only [List.length_append, lenL, lenR]
  constructor
  · intro i below
    rw [lenEq] at below
    by_cases inLeft : i < rowsL.length
    · rw [List.getElem?_append_left inLeft]
      have bound := upperL i inLeft
      rw [tailMatch, KostenRestZeile.wertZahle] at bound
      omega
    · rw [getRight rowsL rowsR (Nat.le_of_not_gt inLeft)]
      have bound := upperR (i - rowsL.length) (by omega)
      omega
  · intro offset b target below head targetMember advance
    rw [lenEq] at below
    by_cases inLeft : offset < rowsL.length
    · have inLeftCode : offset < codeL.length := by
        rw [← lenL]
        exact inLeft
      have headL : codeL[offset]? = some b := by
        rw [← List.getElem?_append_left inLeftCode]
        exact head
      have edges := edgesL offset b target inLeft headL targetMember advance
      rw [List.getElem?_append_left inLeft]
      constructor
      · intro inside
        rw [lenEq] at inside
        by_cases insideL : target < pcStart + rowsL.length
        · have targetInL : target - pcStart < rowsL.length := by omega
          rw [List.getElem?_append_left targetInL]
          exact edges.1 insideL
        · have tailBound := edges.2 (by omega)
          rw [tailMatch, KostenRestZeile.wertZahle] at tailBound
          have dstBelow : target - (pcStart + rowsL.length) < rowsR.length := by omega
          have upper := upperR (target - (pcStart + rowsL.length)) dstBelow
          have idxEq : target - pcStart - rowsL.length = target - (pcStart + rowsL.length) := by omega
          rw [getRight rowsL rowsR (by omega : rowsL.length ≤ target - pcStart), idxEq]
          omega
      · intro outside
        rw [lenEq] at outside
        have tailBound := edges.2 (by omega)
        rw [tailMatch, KostenRestZeile.wertZahle] at tailBound
        omega
    · have offsetGe : codeL.length ≤ offset := by
        rw [← lenL]
        exact Nat.le_of_not_gt inLeft
      have headR : codeR[offset - codeL.length]? = some b := by
        rw [← getRight codeL codeR offsetGe]
        exact head
      have offsetSub : offset - codeL.length = offset - rowsL.length := by rw [← lenL]
      rw [offsetSub] at headR
      have pcEq : (pcStart + rowsL.length) + (offset - rowsL.length) = pcStart + offset := by omega
      have shiftedMember : target ∈ vorwaertsZiele b ((pcStart + rowsL.length) + (offset - rowsL.length)) := by
        rw [pcEq]
        exact targetMember
      have edges := edgesR (offset - rowsL.length) b target (by omega) headR shiftedMember (by omega)
      rw [getRight rowsL rowsR (Nat.le_of_not_gt inLeft)]
      constructor
      · intro inside
        rw [lenEq] at inside
        have bound := edges.1 (by omega)
        have idxEq : target - pcStart - rowsL.length = target - (pcStart + rowsL.length) := by omega
        rw [getRight rowsL rowsR (by omega : rowsL.length ≤ target - pcStart), idxEq]
        exact bound
      · intro outside
        rw [lenEq] at outside
        exact edges.2 (by omega)

end Gabbro.Core.Beobachtung
