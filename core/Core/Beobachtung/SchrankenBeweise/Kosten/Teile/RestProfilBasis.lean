module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The two sequential assignment forms. -/
def istZuweisung : Befehl → Bool
  | .zuweisen .. | .setzeRecordFeld .. => true
  | _ => false

/-- The value of a profile row at an instruction position, defaulting to zero
    when the position carries no row. -/
def zeileWert (rows : List KostenRestZeile) (i : Nat) (counts : Nat → Option Nat) : Nat :=
  (rows[i]?.map (fun r => r.wert counts)).getD 0

theorem KostenRestZeile.zahle_wert (row : KostenRestZeile) (n : Nat)
    (counts : Nat → Option Nat) : (row.zahle n).wert counts = n + row.wert counts := by
  simp only [KostenRestZeile.zahle, KostenRestZeile.wert, Nat.add_assoc]

theorem KostenRestZeile.vor_laenge (tail : KostenRestZeile) (ticks : Nat) :
    (tail.vor ticks).length = ticks := by
  simp only [KostenRestZeile.vor, List.length_map, List.length_range]

theorem KostenRestZeile.vor_an (tail : KostenRestZeile) (ticks offset : Nat) (h : offset < ticks) :
    (tail.vor ticks)[offset]? = some (tail.zahle (ticks - offset)) := by
  simp only [KostenRestZeile.vor]
  rw [List.getElem?_map, List.getElem?_range h]
  rfl

/-- A call oracle charges the call site on top of the callee's own cost. -/
def oracleGut (oracle : Identifier → Nat → Option Nat) : Prop :=
  ∀ name site v, oracle name site = some v → site ≤ v

theorem vor_zeile (tail : KostenRestZeile) (ticks i : Nat) (counts : Nat → Option Nat)
    (h : i < ticks) : zeileWert (tail.vor ticks) i counts = tail.wert counts + (ticks - i) := by
  simp only [zeileWert, KostenRestZeile.vor_an tail ticks i h, Option.map_some,
    Option.getD_some, KostenRestZeile.zahle_wert, Nat.add_comm]

theorem vor_drop (tail : KostenRestZeile) (ticks i : Nat) (counts : Nat → Option Nat)
    (h : i + 1 < ticks) :
    zeileWert (tail.vor ticks) (i + 1) counts + 1 = zeileWert (tail.vor ticks) i counts := by
  rw [vor_zeile tail ticks (i + 1) counts h,
    vor_zeile tail ticks i counts (by omega)]
  omega

/-- A profile is aligned with its code, starts at one tick above its continuation
    tail, ends at least one tick above it, and spends one tick at every
    sequential assignment. -/
def RestProfilGut (code : List Befehl) (tail : KostenRestZeile) (kosten : Nat)
    (rows : List KostenRestZeile) : Prop :=
  rows.length = code.length ∧
  (code ≠ [] → ∀ counts, zeileWert rows 0 counts ≤ tail.wert counts + kosten) ∧
  (code ≠ [] → ∀ counts, tail.wert counts + 1 ≤ zeileWert rows (code.length - 1) counts) ∧
  ∀ counts i, i + 1 < code.length →
    (∃ b, code[i]? = some b ∧ istZuweisung b = true) →
      zeileWert rows (i + 1) counts + 1 ≤ zeileWert rows i counts

/-- Consecutive profile pieces compose: the left tail already carries the
    right piece's cost, so every leg transfers to the concatenated rows. -/
theorem gut_append {codeL codeR : List Befehl} {tailL tailR : KostenRestZeile}
    {kL kR : Nat} {rowsL rowsR : List KostenRestZeile}
    (hleft : codeL ≠ []) (htail : tailL = tailR.zahle kR)
    (gL : RestProfilGut codeL tailL kL rowsL)
    (gR : RestProfilGut codeR tailR kR rowsR) :
    RestProfilGut (codeL ++ codeR) tailR (kL + kR) (rowsL ++ rowsR) := by
  refine ⟨by simp only [List.length_append, gL.1, gR.1], ?_, ?_, ?_⟩
  · intro _ counts
    have h0code : 0 < codeL.length := List.length_pos_iff.mpr hleft
    have h0rows : 0 < rowsL.length := by simpa only [gL.1] using h0code
    have start := gL.2.1 hleft counts
    simp only [zeileWert] at start ⊢
    rw [List.getElem?_append_left h0rows]
    rw [htail, KostenRestZeile.zahle_wert] at start
    omega
  · intro hne counts
    have htot : (codeL ++ codeR).length = (rowsL ++ rowsR).length := by
      simp only [List.length_append, gL.1, gR.1]
    rw [htot]
    by_cases hright : codeR = []
    · have last := gL.2.2.1 hleft counts
      have h0code : 0 < codeL.length := List.length_pos_iff.mpr hleft
      have h0rows : 0 < rowsL.length := by rw [gL.1]; exact h0code
      have hrowidx : rowsL.length - 1 < rowsL.length := by omega
      have hlenidx : (rowsL ++ rowsR).length - 1 = rowsL.length - 1 := by
        have hrowsR0 : rowsR.length = 0 := by rw [gR.1, hright, List.length_nil]
        simp only [List.length_append, hrowsR0, Nat.add_zero]
      rw [hlenidx, zeileWert, List.getElem?_append_left hrowidx]
      simp only [zeileWert] at last
      omega
    · have last := gR.2.2.1 hright counts
      have hrowlt : rowsL.length < (rowsL ++ rowsR).length := by
        simp only [List.length_append]
        have : 0 < rowsR.length := by rw [gR.1]; exact List.length_pos_iff.mpr hright
        omega
      have hleIdx : rowsL.length ≤ (rowsL ++ rowsR).length - 1 := by omega
      rw [zeileWert, List.getElem?_append_right hleIdx]
      have hrowsub : (rowsL ++ rowsR).length - 1 - rowsL.length = rowsR.length - 1 := by
        simp only [List.length_append]
        omega
      rw [hrowsub]
      simp only [zeileWert] at last ⊢
      omega
  · intro counts i hi assign
    simp only [List.length_append] at hi
    by_cases hiInside : i + 1 < codeL.length
    · obtain ⟨b, head, isasg⟩ := assign
      have hli : i < codeL.length := by omega
      have headL : codeL[i]? = some b := by
        simpa only [List.getElem?_append_left hli] using head
      have drop := gL.2.2.2 counts i hiInside ⟨b, headL, isasg⟩
      have hliRows : i < rowsL.length := by rw [gL.1]; exact hli
      have hiLRows : i + 1 < rowsL.length := by rw [gL.1]; exact hiInside
      simp only [zeileWert] at drop ⊢
      rw [List.getElem?_append_left hiLRows, List.getElem?_append_left hliRows]
      exact drop
    · by_cases hboundary : i + 1 = codeL.length
      · have hli : i = codeL.length - 1 := by omega
        have hleftNonempty : codeL ≠ [] := hleft
        have lastRow := gL.2.2.1 hleft counts
        have startRow := gR.2.1 (by
          intro hempty
          have : i + 1 < codeL.length := by simp only [hempty, List.length_nil] at hboundary; omega
          exact hiInside this) counts
        have hliRows : i = rowsL.length - 1 := by rw [gL.1]; exact hli
        have hltRows : rowsL.length < (rowsL ++ rowsR).length := by
          simp only [List.length_append]
          have : 0 < rowsR.length := by
            have hneR : codeR ≠ [] := by intro h; simp only [h, hboundary] at hi
            rw [gR.1]
            exact List.length_pos_iff.mpr hneR
          omega
        simp only [zeileWert] at lastRow startRow ⊢
        rw [List.getElem?_append_right hltRows]
        rw [hliRows]
        rw [htail, KostenRestZeile.zahle_wert] at lastRow
        omega
      · have hge : codeL.length ≤ i + 1 := by omega
        have hgeCode : codeL.length ≤ i := by omega
        obtain ⟨b, head, isasg⟩ := assign
        have headR : codeR[i - codeL.length]? = some b := by
          simpa only [List.getElem?_append_right hgeCode] using head
        have hiR : i - codeL.length + 1 < codeR.length := by
          simp only [List.length_append] at hi
          omega
        have drop := gR.2.2.2 counts (i - codeL.length) hiR ⟨b, headR, isasg⟩
        have hgeRows : rowsL.length ≤ i := by rw [gL.1]; exact hgeCode
        have hgeNextRows : rowsL.length ≤ i + 1 := by rw [gL.1]; exact hge
        have hidx : i + 1 - rowsL.length = i - rowsL.length + 1 := by omega
        rw [← gL.1] at drop
        simp only [zeileWert] at drop ⊢
        rw [List.getElem?_append_right hgeNextRows, List.getElem?_append_right hgeRows]
        rw [hidx]
        exact drop
      obtain ⟨b, head, isasg⟩ := assign
      have headR : codeR[i - codeL.length]? = some b := by
        simpa only [List.getElem?_append_right hge] using head
      have hiR : i - codeL.length + 1 < codeR.length := by omega
      have drop := gR.2.2.2 counts (i - codeL.length) hiR ⟨b, headR, isasg⟩
      have hgeRows : rowsL.length ≤ i := by rw [gL.1]; exact hge
      have hgeNextRows : rowsL.length ≤ i + 1 := by omega
      have hidx : i + 1 - rowsL.length = i - rowsL.length + 1 := by omega
      rw [← gL.1] at drop
      simp only [zeileWert] at drop ⊢
      rw [List.getElem?_append_right hgeNextRows, List.getElem?_append_right hgeRows]
      rw [hidx]
      exact drop

end Gabbro.Core.Beobachtung
