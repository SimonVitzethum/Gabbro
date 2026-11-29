module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Zeilen.ZeilenDaten

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The row data of a code segment together with its bound at the tail. -/
def SeqDaten (code : List Befehl) (rows : KostenRestProfil) (tail : KostenRestZeile) : Prop :=
  ZeilenDaten code rows ∧ ZeilenEndeSeq code rows tail

/-- The first row of a segment stays below its tail plus a declared budget. -/
def SeqStart (rows : KostenRestProfil) (tail : KostenRestZeile) (budget : Nat) : Prop :=
  rows ≠ [] → ∃ first, rows[0]? = some first ∧
    first.fest ≤ tail.fest + budget ∧ first.paesse = tail.paesse

/-- The row supply consumed by a sequential tick: local row data, the tail
    bound and the first-row bound under an explicit budget. -/
def SeqSupply (code : List Befehl) (rows : KostenRestProfil)
    (tail : KostenRestZeile) (budget : Nat) : Prop :=
  SeqDaten code rows tail ∧ SeqStart rows tail budget

theorem seqSupply_of_versorgung {code : List Befehl} {rows : KostenRestProfil}
    {tail : KostenRestZeile} {budget : Nat}
    (supply : Zeilenversorgung code rows tail budget) :
    SeqSupply code rows tail budget := by
  obtain ⟨band, positive, follow, ending⟩ := supply
  obtain ⟨_, _, start⟩ := band
  refine ⟨⟨⟨follow.1, positive, follow⟩, ending⟩, ?_⟩
  intro rowsNonempty
  apply start
  intro codeEmpty
  have lenEq := follow.1
  rw [codeEmpty, List.length_nil] at lenEq
  have rowsNil : rows = [] := by
    cases rows with
    | nil => rfl
    | cons => simp only [List.length_cons] at lenEq; omega
  exact rowsNonempty rowsNil

theorem seqDaten_vor (tail : KostenRestZeile) (code : List Befehl) {n : Nat}
    (length : code.length = n) : SeqDaten code (tail.vor n) tail := by
  obtain ⟨band, positive, follow, ending⟩ := zeilenversorgung_vor tail code length
  exact ⟨⟨follow.1, positive, follow⟩, ending⟩

theorem seqStart_vor (base tail : KostenRestZeile) (code : List Befehl) {n : Nat}
    (length : code.length = n) (hbase : tail.fest ≤ base.fest)
    (hpaesse : base.paesse = tail.paesse) (budget : Nat)
    (hbudget : base.fest + n ≤ tail.fest + budget) :
    SeqStart (base.vor n) tail budget := by
  obtain ⟨band, _, _, _⟩ := zeilenversorgung_vor_bei base tail code length hbase hpaesse hbudget
  intro rowsNonempty
  apply band.2.2
  intro codeEmpty
  subst code
  simp only [List.length_nil] at length
  subst n
  simp only [KostenRestZeile.vor, List.range_zero, List.map_nil] at rowsNonempty
  exact rowsNonempty rfl

theorem seqDaten_ein (tail row : KostenRestZeile) (b : Befehl)
    (fest : tail.fest + 1 ≤ row.fest) (paesse : row.paesse = tail.paesse) :
    SeqDaten [b] [row] tail := by
  obtain ⟨band, positive, follow, ending⟩ := zeilenversorgung_ein tail row b fest paesse
  exact ⟨⟨follow.1, positive, follow⟩, ending⟩

theorem seqStart_ein (tail row : KostenRestZeile) (b : Befehl)
    (fest : tail.fest + 1 ≤ row.fest) (paesse : row.paesse = tail.paesse) :
    SeqStart [row] tail (row.fest - tail.fest) := by
  obtain ⟨band, _, _, _⟩ := zeilenversorgung_ein tail row b fest paesse
  intro _
  exact band.2.2 (by intro h; cases h)

/-- A seam obtained from the end bound of the left segment and the start bound
    of the right one, provided their pass lists agree. -/
theorem seqSupply_seam {c1 c2 : List Befehl} {r1 r2 : KostenRestProfil}
    {tailL : KostenRestZeile}
    (nonempty2 : r2 ≠ []) (ending : ZeilenEndeSeq c1 r1 tailL)
    (start : SeqStart r2 tailL 0) :
    ∀ b, c1[c1.length - 1]? = some b → sequentialArt b →
      ∃ row next, r1[r1.length - 1]? = some row ∧ r2[0]? = some next ∧
        next.fest + 1 ≤ row.fest ∧ row.paesse = next.paesse := by
  intro b last sequential
  obtain ⟨row, atRow, fest, paesse⟩ := ending b last sequential
  obtain ⟨first, atFirst, bound, paesseFirst⟩ := start nonempty2
  exact ⟨row, first, atRow, atFirst, by omega, by rw [paesse, paesseFirst]⟩

/-- Compose the row data of two nonempty segments. The seam is kept explicit,
    so no bound relation between their tails is required. -/
theorem seqDaten_append {c1 c2 : List Befehl} {r1 r2 : KostenRestProfil}
    {tailL tail : KostenRestZeile}
    (nonempty1 : c1 ≠ []) (nonempty2 : c2 ≠ [])
    (left : SeqDaten c1 r1 tailL) (right : SeqDaten c2 r2 tail)
    (seam : ∀ b, c1[c1.length - 1]? = some b → sequentialArt b →
      ∃ row next, r1[r1.length - 1]? = some row ∧ r2[0]? = some next ∧
        next.fest + 1 ≤ row.fest ∧ row.paesse = next.paesse) :
    SeqDaten (c1 ++ c2) (r1 ++ r2) tail := by
  obtain ⟨d1, ending1⟩ := left
  obtain ⟨d2, ending2⟩ := right
  have combined := zeilenDaten_append d1 d2 seam
  refine ⟨combined, ?_⟩
  intro b last sequential
  have c2pos : 0 < c2.length := List.length_pos_iff.mpr nonempty2
  have r2pos : 0 < r2.length := by obtain ⟨len, _⟩ := d2; omega
  have lastCode : c2[c2.length - 1]? = some b := by
    rw [List.getElem?_append_right (by simp only [List.length_append]; omega)] at last
    have idx : (c1 ++ c2).length - 1 - c1.length = c2.length - 1 := by
      simp only [List.length_append]
      omega
    rw [idx] at last
    exact last
  obtain ⟨row, atRow, fest, paesse⟩ := ending2 b lastCode sequential
  refine ⟨row, ?_, fest, paesse⟩
  rw [show (r1 ++ r2).length - 1 = r1.length + (r2.length - 1) by
    obtain ⟨len1, _⟩ := d1
    obtain ⟨len2, _⟩ := d2
    simp only [List.length_append]; omega,
    List.getElem?_append_right (by omega),
    show r1.length + (r2.length - 1) - r1.length = r2.length - 1 by omega]
  exact atRow

/-- The first-row bound of a concatenation comes from its left segment. -/
theorem seqStart_append {c1 c2 : List Befehl} {r1 r2 : KostenRestProfil}
    {tailL tail : KostenRestZeile} {budget1 budget2 : Nat}
    (nonempty1 : c1 ≠ []) (data1 : ZeilenDaten c1 r1) (start1 : SeqStart r1 tailL budget1)
    (link : tail.fest + budget2 ≤ tailL.fest ∧ tailL.paesse = tail.paesse) :
    SeqStart (r1 ++ r2) tail (budget1 + tailL.fest + budget2) := by
  obtain ⟨len1, _, _⟩ := data1
  intro nonempty
  have r1pos : 0 < r1.length := by
    have : 0 < c1.length := List.length_pos_iff.mpr nonempty1
    omega
  obtain ⟨first, atFirst, bound, paesseFirst⟩ := start1 (by
    intro h
    rw [h] at r1pos
    simp only [List.length_nil] at r1pos
    omega)
  refine ⟨first, ?_, ?_, ?_⟩
  · rw [List.getElem?_append_left r1pos]
    exact atFirst
  · omega
  · rw [paesseFirst, link.2]

end Gabbro.Core.Beobachtung
