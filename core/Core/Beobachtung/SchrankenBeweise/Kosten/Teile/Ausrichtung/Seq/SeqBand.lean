module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Zeilen.Zeilenversorgung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem seqWert_abfall {row next : KostenRestZeile}
    (fest : next.fest + 1 ≤ row.fest) (paesse : row.paesse = next.paesse)
    (counts : Nat → Option Nat) : next.wert counts + 1 ≤ row.wert counts := by
  simp only [KostenRestZeile.wert, paesse]
  omega

/-- Static one-tick release for a profile fragment whose rows all carry the
    same owner. Besides the release at consecutive positions the fragment
    records its top row, its continuation row and the same release against the
    continuation at its last sequential instruction. -/
def SeqBand (code : List Befehl) (places : List (Option KostenRestOrt))
    (top footer : KostenRestZeile) (owner : Option Identifier) : Prop :=
  places.length = code.length ∧
  (∀ i b counts, i + 1 < code.length → code[i]? = some b → sequentialArt b →
    ∃ row next, places[i]? = some (some ⟨owner, row⟩) ∧
      places[i + 1]? = some (some ⟨owner, next⟩) ∧
      next.wert counts + 1 ≤ row.wert counts) ∧
  (∀ b counts, code[code.length - 1]? = some b → sequentialArt b →
    ∃ row, places[places.length - 1]? = some (some ⟨owner, row⟩) ∧
      row.paesse = footer.paesse ∧ footer.wert counts + 1 ≤ row.wert counts) ∧
  (code ≠ [] → ∃ first, places[0]? = some (some ⟨owner, first⟩) ∧
    first.fest ≤ top.fest ∧ first.paesse = top.paesse)

/-- A row supply with a uniform owner is a sequential band. Its top row is the
    first reservation and its continuation is the supplied tail. -/
theorem seqBand_of_versorgung {code : List Befehl} {rows : KostenRestProfil}
    {tail : KostenRestZeile} {budget : Nat} {owner : Option Identifier}
    (v : Zeilenversorgung code rows tail budget) :
    SeqBand code (rows.map (fun r => some ⟨owner, r⟩)) (tail.zahle budget) tail owner := by
  obtain ⟨band, _, folge, ende⟩ := v
  obtain ⟨_, _, start⟩ := band
  refine ⟨by simp only [List.length_map]; exact folge.1, ?_, ?_, ?_⟩
  · intro i b counts hi head seq
    obtain ⟨row, next, hrow, hnext, fest, paesse⟩ := folge.2 i hi b head seq
    refine ⟨row, next, ?_, ?_, seqWert_abfall fest paesse counts⟩
    · rw [List.getElem?_map, hrow]
      rfl
    · rw [List.getElem?_map, hnext]
      rfl
  · intro b counts last seq
    obtain ⟨row, hrow, fest, paesse⟩ := ende b last seq
    refine ⟨row, ?_, paesse, seqWert_abfall fest paesse counts⟩
    rw [List.length_map, List.getElem?_map, hrow]
    rfl
  · intro nonempty
    obtain ⟨first, hfirst, bound, paesse⟩ := start nonempty
    refine ⟨first, ?_, ?_, ?_⟩
    · rw [List.getElem?_map, hfirst]
      rfl
    · simp only [KostenRestZeile.zahle]
      omega
    · simpa only [KostenRestZeile.zahle] using paesse

/-- A single instruction together with its continuation row forms a band. -/
theorem seqBand_ein (b : Befehl) (row footer : KostenRestZeile)
    (owner : Option Identifier)
    (drop : ∀ counts, sequentialArt b →
      row.paesse = footer.paesse ∧ footer.wert counts + 1 ≤ row.wert counts) :
    SeqBand [b] [some ⟨owner, row⟩] row footer owner := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i c counts hi
    simp only [List.length_singleton] at hi
    omega
  · intro c counts last seq
    simp only [List.length_singleton, Nat.sub_self, List.getElem?_cons_zero] at last
    cases last
    have d := drop counts seq
    exact ⟨row, rfl, d.1, d.2⟩
  · intro nonempty
    exact ⟨row, rfl, le_rfl, rfl⟩

/-- Compose two bands with an explicit seam at the boundary. -/
theorem seqBand_append_naht {c1 c2 : List Befehl} {p1 p2 : List (Option KostenRestOrt)}
    {top1 footer1 top2 footer2 : KostenRestZeile} {owner : Option Identifier}
    (nonempty1 : c1 ≠ []) (nonempty2 : c2 ≠ [])
    (v1 : SeqBand c1 p1 top1 footer1 owner)
    (v2 : SeqBand c2 p2 top2 footer2 owner)
    (naht : ∀ b counts, c1[c1.length - 1]? = some b → sequentialArt b →
      ∃ row next, p1[p1.length - 1]? = some (some ⟨owner, row⟩) ∧
        p2[0]? = some (some ⟨owner, next⟩) ∧ next.wert counts + 1 ≤ row.wert counts) :
    SeqBand (c1 ++ c2) (p1 ++ p2) top1 footer2 owner := by
  obtain ⟨len1, folge1, ende1, start1⟩ := v1
  obtain ⟨len2, folge2, ende2, start2⟩ := v2
  have c1pos : 0 < c1.length := List.length_pos_iff.mpr nonempty1
  have c2pos : 0 < c2.length := List.length_pos_iff.mpr nonempty2
  have p1pos : 0 < p1.length := by omega
  have p2pos : 0 < p2.length := by omega
  refine ⟨by simp only [List.length_append, len1, len2], ?_, ?_, ?_⟩
  · intro i b counts hi head seq
    rw [List.length_append] at hi
    by_cases left : i < c1.length
    · have head1 : c1[i]? = some b := by
        rwa [List.getElem?_append_left left] at head
      by_cases strict : i + 1 < c1.length
      · obtain ⟨row, next, hrow, hnext, drop⟩ := folge1 i b counts strict head1 seq
        refine ⟨row, next, ?_, ?_, drop⟩
        · rw [List.getElem?_append_left (by rw [len1]; exact left)]
          exact hrow
        · rw [List.getElem?_append_left (by rw [len1]; omega)]
          exact hnext
      · have isLast : i = c1.length - 1 := by omega
        obtain ⟨row, next, hrow, hnext, drop⟩ :=
          naht b counts (by simpa only [isLast] using head1) seq
        refine ⟨row, next, ?_, ?_, drop⟩
        · rw [List.getElem?_append_left (by rw [len1]; exact left)]
          have idx : i = p1.length - 1 := by omega
          rw [idx]
          exact hrow
        · rw [show i + 1 = p1.length by omega,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          exact hnext
    · have lower : c1.length ≤ i := Nat.le_of_not_gt left
      have lowerRows : p1.length ≤ i := by omega
      have head2 : c2[i - c1.length]? = some b := by
        rw [List.getElem?_append_right lower] at head
        simpa only [len1] using head
      obtain ⟨row, next, hrow, hnext, drop⟩ :=
        folge2 (i - c1.length) b counts (by omega) head2 seq
      refine ⟨row, next, ?_, ?_, drop⟩
      · rw [List.getElem?_append_right lowerRows]
        simpa only [len1] using hrow
      · rw [List.getElem?_append_right (by omega)]
        have idx : i + 1 - p1.length = (i - c1.length) + 1 := by omega
        rw [idx]
        exact hnext
  · intro b counts last seq
    have lastCode : c2[c2.length - 1]? = some b := by
      rw [List.getElem?_append_right (by simp only [List.length_append]; omega)] at last
      have idx : (c1 ++ c2).length - 1 - c1.length = c2.length - 1 := by
        simp only [List.length_append]
        omega
      rw [idx] at last
      exact last
    obtain ⟨row, hrow, paesse, drop⟩ := ende2 b counts lastCode seq
    refine ⟨row, ?_, paesse, drop⟩
    rw [show (p1 ++ p2).length - 1 = p1.length + (p2.length - 1) by
      simp only [List.length_append]; omega,
      List.getElem?_append_right (by omega),
      show p1.length + (p2.length - 1) - p1.length = p2.length - 1 by omega]
    exact hrow
  · intro nonempty
    obtain ⟨first, hfirst, bound, paesse⟩ := start1 nonempty1
    refine ⟨first, ?_, bound, paesse⟩
    rw [List.getElem?_append_left p1pos]
    exact hfirst

/-- Consecutive bands compose when the right top row fits the left
    continuation. -/
theorem seqBand_append {c1 c2 : List Befehl} {p1 p2 : List (Option KostenRestOrt)}
    {top1 footer1 top2 footer2 : KostenRestZeile} {owner : Option Identifier}
    (nonempty1 : c1 ≠ []) (nonempty2 : c2 ≠ [])
    (v1 : SeqBand c1 p1 top1 footer1 owner)
    (v2 : SeqBand c2 p2 top2 footer2 owner)
    (link : top2.fest ≤ footer1.fest ∧ footer1.paesse = top2.paesse) :
    SeqBand (c1 ++ c2) (p1 ++ p2) top1 footer2 owner := by
  apply seqBand_append_naht nonempty1 nonempty2 v1 v2
  intro b counts last seq
  obtain ⟨row, hrow, paesse, drop⟩ := v1.2.2.1 b counts last seq
  obtain ⟨first, hfirst, bound, paesseFirst⟩ := v2.2.2.2 nonempty2
  refine ⟨row, first, hrow, hfirst, ?_⟩
  have firstWert : first.wert counts ≤ footer1.wert counts := by
    simp only [KostenRestZeile.wert]
    have hsum : (first.paesse.map fun slot => (counts slot.1).getD 0 * slot.2).sum =
        (footer1.paesse.map fun slot => (counts slot.1).getD 0 * slot.2).sum := by
      rw [paesseFirst, link.2]
    rw [hsum]
    omega
  exact (Nat.add_le_add_right firstWert 1).trans drop

/-- A band whose continuation equals the next band's top row composes with a
    released tick at its last sequential instruction. -/
theorem seqBand_append_gleich {c1 c2 : List Befehl} {p1 p2 : List (Option KostenRestOrt)}
    {top1 middle footer2 : KostenRestZeile} {owner : Option Identifier}
    (nonempty1 : c1 ≠ []) (nonempty2 : c2 ≠ [])
    (v1 : SeqBand c1 p1 top1 middle owner)
    (v2 : SeqBand c2 p2 middle footer2 owner) :
    SeqBand (c1 ++ c2) (p1 ++ p2) top1 footer2 owner := by
  apply seqBand_append nonempty1 nonempty2 v1 v2
  exact ⟨le_rfl, rfl⟩

end Gabbro.Core.Beobachtung
