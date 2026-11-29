module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Zeilen.ZeilenDaten

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The tail-free row supply of a segment together with its tail accounting.
    It is the part of `Zeilenversorgung` that the sequential tick obligations
    consume, with the seam kept as an explicit premise on composition. -/
def SeqSupply (code : List Befehl) (rows : KostenRestProfil)
    (tail : KostenRestZeile) (budget : Nat) : Prop :=
  rows.length = code.length ∧
  ZeilenPositiv rows ∧ ZeilenFolgeSeq code rows ∧
  ZeilenEndeSeq code rows tail ∧
  (code ≠ [] → ∃ first, rows[0]? = some first ∧
    first.fest ≤ tail.fest + budget ∧ first.paesse = tail.paesse)

theorem seqSupply_of_versorgung {code : List Befehl} {rows : KostenRestProfil}
    {tail : KostenRestZeile} {budget : Nat}
    (supply : Zeilenversorgung code rows tail budget) :
    SeqSupply code rows tail budget := by
  obtain ⟨band, positive, follow, ending⟩ := supply
  obtain ⟨_, _, start⟩ := band
  exact ⟨follow.1, positive, follow, ending, start⟩

theorem seqSupply_vor (tail : KostenRestZeile) (code : List Befehl) {n : Nat}
    (length : code.length = n) : SeqSupply code (tail.vor n) tail n :=
  seqSupply_of_versorgung (zeilenversorgung_vor tail code length)

theorem seqSupply_ein (tail row : KostenRestZeile) (b : Befehl)
    (fest : tail.fest + 1 ≤ row.fest) (paesse : row.paesse = tail.paesse) :
    SeqSupply [b] [row] tail (row.fest - tail.fest) :=
  seqSupply_of_versorgung (zeilenversorgung_ein tail row b fest paesse)

/-- A seam obtained from the end bound of the left segment and the start bound
    of the right one, provided their pass lists agree. -/
theorem seqSupply_seam {c1 c2 : List Befehl} {r1 r2 : KostenRestProfil}
    {tailL : KostenRestZeile}
    (ending : ZeilenEndeSeq c1 r1 tailL)
    (start : ∃ first, r2[0]? = some first ∧
      first.fest ≤ tailL.fest ∧ first.paesse = tailL.paesse) :
    ∀ b, c1[c1.length - 1]? = some b → sequentialArt b →
      ∃ row next, r1[r1.length - 1]? = some row ∧ r2[0]? = some next ∧
        next.fest + 1 ≤ row.fest ∧ row.paesse = next.paesse := by
  intro b last sequential
  obtain ⟨row, atRow, fest, paesse⟩ := ending b last sequential
  obtain ⟨first, atFirst, bound, paesseFirst⟩ := start
  exact ⟨row, first, atRow, atFirst, by omega, by rw [paesse, paesseFirst]⟩

/-- Compose two supplies with an explicit seam. The outer tail and budget are
    those of the right segment; the left budget is compensated by the drop from
    its tail to the right tail. -/
theorem seqSupply_append {c1 c2 : List Befehl} {r1 r2 : KostenRestProfil}
    {tailL tail : KostenRestZeile} {budget1 budget2 : Nat}
    (nonempty1 : c1 ≠ []) (nonempty2 : c2 ≠ [])
    (left : SeqSupply c1 r1 tailL budget1)
    (right : SeqSupply c2 r2 tail budget2)
    (seam : ∀ b, c1[c1.length - 1]? = some b → sequentialArt b →
      ∃ row next, r1[r1.length - 1]? = some row ∧ r2[0]? = some next ∧
        next.fest + 1 ≤ row.fest ∧ row.paesse = next.paesse)
    (link : tail.fest + budget2 ≤ tailL.fest ∧ tailL.paesse = tail.paesse) :
    SeqSupply (c1 ++ c2) (r1 ++ r2) tail
      (budget1 + tailL.fest + budget2) := by
  obtain ⟨len1, pos1, folge1, ende1, start1⟩ := left
  obtain ⟨len2, pos2, folge2, ende2, start2⟩ := right
  have d1 : ZeilenDaten c1 r1 := ⟨len1, pos1, folge1⟩
  have d2 : ZeilenDaten c2 r2 := ⟨len2, pos2, folge2⟩
  have combined := zeilenDaten_append d1 d2 seam
  refine ⟨combined.1, combined.2.1, combined.2.2, ?_, ?_⟩
  · intro b last sequential
    have c2pos : 0 < c2.length := List.length_pos_iff.mpr nonempty2
    have r2pos : 0 < r2.length := by omega
    have lastCode : c2[c2.length - 1]? = some b := by
      rw [List.getElem?_append_right (by simp only [List.length_append]; omega)] at last
      have idx : (c1 ++ c2).length - 1 - c1.length = c2.length - 1 := by
        simp only [List.length_append]
        omega
      rw [idx] at last
      exact last
    obtain ⟨row, atRow, fest, paesse⟩ := ende2 b lastCode sequential
    refine ⟨row, ?_, fest, paesse⟩
    rw [show (r1 ++ r2).length - 1 = r1.length + (r2.length - 1) by
      simp only [List.length_append]; omega,
      List.getElem?_append_right (by omega),
      show r1.length + (r2.length - 1) - r1.length = r2.length - 1 by omega]
    exact atRow
  · intro nonempty
    obtain ⟨first, atFirst, bound, paesseFirst⟩ := start1 nonempty1
    refine ⟨first, ?_, ?_, ?_⟩
    · have c1pos : 0 < c1.length := List.length_pos_iff.mpr nonempty1
      have r1pos : 0 < r1.length := by omega
      rw [List.getElem?_append_left r1pos]
      exact atFirst
    · omega
    · rw [paesseFirst, link.2]

end Gabbro.Core.Beobachtung
