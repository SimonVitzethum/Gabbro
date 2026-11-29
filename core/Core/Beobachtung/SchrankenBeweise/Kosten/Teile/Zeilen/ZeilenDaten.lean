module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Zeilen.Zeilenversorgung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem folge_append {c1 c2 : List Befehl} {r1 r2 : KostenRestProfil}
    (f1 : RestZeilenFolge c1 r1) (f2 : RestZeilenFolge c2 r2)
    (boundary : ∀ form, c1[c1.length - 1]? = some (.zugriff form) →
      ∃ row next, r1[r1.length - 1]? = some row ∧ r2[0]? = some next ∧
        next.fest + 1 ≤ row.fest ∧ row.paesse = next.paesse) :
    RestZeilenFolge (c1 ++ c2) (r1 ++ r2) := by
  obtain ⟨len1, step1⟩ := f1
  obtain ⟨len2, step2⟩ := f2
  constructor
  · simp only [List.length_append, len1, len2]
  · intro i hi form access
    rw [List.length_append] at hi
    by_cases left : i < c1.length
    · have access1 : c1[i]? = some (.zugriff form) := by
        rwa [List.getElem?_append_left left] at access
      by_cases strict : i + 1 < c1.length
      · obtain ⟨row, next, hrow, hnext, fest, paesse⟩ := step1 i strict form access1
        refine ⟨row, next, ?_, ?_, fest, paesse⟩
        · rwa [List.getElem?_append_left (by omega : i < r1.length)]
        · rwa [List.getElem?_append_left (by omega : i + 1 < r1.length)]
      · have bnd := boundary form (by simpa only [show i = c1.length - 1 by omega] using access1)
        obtain ⟨row, next, hrow, hnext, fest, paesse⟩ := bnd
        refine ⟨row, next, ?_, ?_, fest, paesse⟩
        · rw [List.getElem?_append_left (by omega : i < r1.length)]
          simpa only [show i = r1.length - 1 by omega] using hrow
        · rw [show i + 1 = r1.length by omega, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self]
          exact hnext
    · have lower1 : c1.length ≤ i := by omega
      have lowerRows : r1.length ≤ i := by omega
      have access2 : c2[i - r1.length]? = some (.zugriff form) := by
        rw [List.getElem?_append_right lower1] at access
        simpa only [len1] using access
      obtain ⟨row, next, hrow, hnext, fest, paesse⟩ :=
        step2 (i - r1.length) (by omega) form access2
      refine ⟨row, next, ?_, ?_, fest, paesse⟩
      · rw [List.getElem?_append_right lowerRows]
        exact hrow
      · rw [List.getElem?_append_right (by omega : r1.length ≤ i + 1)]
        have idx : i + 1 - r1.length = (i - r1.length) + 1 := by omega
        rw [idx]
        exact hnext

def ZeilenNaht (c1 c2 : List Befehl) (r1 r2 : KostenRestProfil) : Prop :=
  (∀ form, c1[c1.length - 1]? = some (.zugriff form) →
    ∃ row next, r1[r1.length - 1]? = some row ∧ r2[0]? = some next ∧
      next.fest + 1 ≤ row.fest ∧ row.paesse = next.paesse) ∧
  (∀ b, c1[c1.length - 1]? = some b → sequentialArt b →
    ∃ row next, r1[r1.length - 1]? = some row ∧ r2[0]? = some next ∧
      next.fest + 1 ≤ row.fest ∧ row.paesse = next.paesse)

/-- Assemble two supplies with an explicit seam and explicit outer bounds. -/
theorem zeilenversorgung_kette {c1 c2 : List Befehl} {r1 r2 : KostenRestProfil}
    {tailZ1 tailZ2 tailErgebnis : KostenRestZeile} {budget1 budget2 budgetFinal : Nat}
    (nonempty1 : c1 ≠ []) (nonempty2 : c2 ≠ [])
    (v1 : Zeilenversorgung c1 r1 tailZ1 budget1)
    (v2 : Zeilenversorgung c2 r2 tailZ2 budget2)
    (naht : ZeilenNaht c1 c2 r1 r2)
    (firstFinal : ∃ first, r1[0]? = some first ∧
      first.fest ≤ tailErgebnis.fest + budgetFinal ∧ first.paesse = tailErgebnis.paesse)
    (lastZ : ∀ form, c2[c2.length - 1]? = some (.zugriff form) →
      ∃ row, r2[r2.length - 1]? = some row ∧
        tailErgebnis.fest + 1 ≤ row.fest ∧ row.paesse = tailErgebnis.paesse)
    (lastS : ∀ b, c2[c2.length - 1]? = some b → sequentialArt b →
      ∃ row, r2[r2.length - 1]? = some row ∧
        tailErgebnis.fest + 1 ≤ row.fest ∧ row.paesse = tailErgebnis.paesse) :
    Zeilenversorgung (c1 ++ c2) (r1 ++ r2) tailErgebnis budgetFinal := by
  obtain ⟨band1, pos1, folge1, ende1⟩ := v1
  obtain ⟨band2, pos2, folge2, ende2⟩ := v2
  obtain ⟨f1, e1, s1⟩ := band1
  obtain ⟨f2, e2, s2⟩ := band2
  have len1 := f1.1
  have len2 := f2.1
  have c1pos : 0 < c1.length := List.length_pos_iff.mpr nonempty1
  have c2pos : 0 < c2.length := List.length_pos_iff.mpr nonempty2
  have r1pos : 0 < r1.length := by omega
  have r2pos : 0 < r2.length := by omega
  refine ⟨⟨?_, ?_, ?_⟩, zeilenPositiv_append pos1 pos2, ?_, ?_⟩
  · apply folge_append f1 f2
    exact naht.1
  · intro form last
    have hcode : c2[c2.length - 1]? = some (.zugriff form) := by
      rw [List.getElem?_append_right (by simp only [List.length_append]; omega)] at last
      have idx : (c1 ++ c2).length - 1 - c1.length = c2.length - 1 := by
        simp only [List.length_append]
        omega
      rw [idx] at last
      exact last
    obtain ⟨row, hrow, fest, paesse⟩ := lastZ form hcode
    refine ⟨row, ?_, fest, paesse⟩
    rw [show (r1 ++ r2).length - 1 = r1.length + (r2.length - 1) by
      simp only [List.length_append]; omega,
      List.getElem?_append_right (by omega),
      show r1.length + (r2.length - 1) - r1.length = r2.length - 1 by omega]
    exact hrow
  · intro nonempty
    obtain ⟨first, hfirst, bound, paesseFirst⟩ := firstFinal
    refine ⟨first, ?_, bound, ?_⟩
    · rw [List.getElem?_append_left r1pos]
      exact hfirst
    · rw [paesseFirst]
  · constructor
    · simp only [List.length_append, len1, len2]
    · intro i hi b head seq
      rw [List.length_append] at hi
      by_cases left : i < c1.length
      · have head1 : c1[i]? = some b := by
          rwa [List.getElem?_append_left left] at head
        by_cases strict : i + 1 < c1.length
        · obtain ⟨row, next, hrow, hnext, fest, paesse⟩ := folge1.2 i strict b head1 seq
          refine ⟨row, next, ?_, ?_, fest, paesse⟩
          · rwa [List.getElem?_append_left (by omega)]
          · rwa [List.getElem?_append_left (by omega)]
        · have lastCode : c1[c1.length - 1]? = some b := by
            simpa only [show i = c1.length - 1 by omega] using head1
          obtain ⟨row, next, hrow, hnext, fest, paesse⟩ := naht.2 b lastCode seq
          refine ⟨row, next, ?_, ?_, fest, paesse⟩
          · rw [List.getElem?_append_left (by omega)]
            have idx : i = r1.length - 1 := by omega
            rw [idx]
            exact hrow
          · rw [show i + 1 = r1.length by omega,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
            exact hnext
      · have lower1 : c1.length ≤ i := by omega
        have lowerRows : r1.length ≤ i := by omega
        have head2 : c2[i - r1.length]? = some b := by
          rw [List.getElem?_append_right lower1] at head
          simpa only [len1] using head
        obtain ⟨row, next, hrow, hnext, fest, paesse⟩ :=
          folge2.2 (i - r1.length) (by omega) b head2 seq
        refine ⟨row, next, ?_, ?_, fest, paesse⟩
        · rw [List.getElem?_append_right lowerRows]
          exact hrow
        · rw [List.getElem?_append_right (by omega)]
          have idx : i + 1 - r1.length = (i - r1.length) + 1 := by omega
          rw [idx]
          exact hnext
  · intro b last seq
    have hcode : c2[c2.length - 1]? = some b := by
      rw [List.getElem?_append_right (by simp only [List.length_append]; omega)] at last
      have idx : (c1 ++ c2).length - 1 - c1.length = c2.length - 1 := by
        simp only [List.length_append]
        omega
      rw [idx] at last
      exact last
    obtain ⟨row, hrow, fest, paesse⟩ := lastS b hcode seq
    refine ⟨row, ?_, fest, paesse⟩
    rw [show (r1 ++ r2).length - 1 = r1.length + (r2.length - 1) by
      simp only [List.length_append]; omega,
      List.getElem?_append_right (by omega),
      show r1.length + (r2.length - 1) - r1.length = r2.length - 1 by omega]
    exact hrow

/-- The tail-free part of the row supply: length, positivity and the sequential
    successor law. This is what the sequential tick obligations consume. -/
def ZeilenDaten (code : List Befehl) (rows : KostenRestProfil) : Prop :=
  rows.length = code.length ∧ ZeilenPositiv rows ∧ ZeilenFolgeSeq code rows

theorem zeilenDaten_vor (base : KostenRestZeile) (code : List Befehl)
    (length : code.length = n) : ZeilenDaten code (base.vor n) := by
  have v := zeilenversorgung_vor base code length
  exact ⟨v.1.1.1, v.2.1, v.2.2.1⟩

theorem zeilenDaten_ein (row : KostenRestZeile) (b : Befehl)
    (one : 1 ≤ row.fest) : ZeilenDaten [b] [row] := by
  refine ⟨by simp only [List.length_singleton], zeilenPositiv_single one, ?_⟩
  constructor
  · simp only [List.length_singleton]
  · intro i hi
    simp only [List.length_singleton] at hi
    omega

theorem zeilenDaten_append {c1 c2 : List Befehl} {r1 r2 : KostenRestProfil}
    (d1 : ZeilenDaten c1 r1) (d2 : ZeilenDaten c2 r2)
    (naht : ∀ b, c1[c1.length - 1]? = some b → sequentialArt b →
      ∃ row next, r1[r1.length - 1]? = some row ∧ r2[0]? = some next ∧
        next.fest + 1 ≤ row.fest ∧ row.paesse = next.paesse) :
    ZeilenDaten (c1 ++ c2) (r1 ++ r2) := by
  obtain ⟨len1, pos1, folge1⟩ := d1
  obtain ⟨len2, pos2, folge2⟩ := d2
  refine ⟨by simp only [List.length_append, len1, len2],
    zeilenPositiv_append pos1 pos2, ?_⟩
  constructor
  · simp only [List.length_append, len1, len2]
  · intro i hi b head seq
    rw [List.length_append] at hi
    by_cases left : i < c1.length
    · have head1 : c1[i]? = some b := by
        rwa [List.getElem?_append_left left] at head
      by_cases strict : i + 1 < c1.length
      · obtain ⟨row, next, hrow, hnext, fest, paesse⟩ := folge1.2 i strict b head1 seq
        refine ⟨row, next, ?_, ?_, fest, paesse⟩
        · rwa [List.getElem?_append_left (by omega : i < r1.length)]
        · rwa [List.getElem?_append_left (by omega : i + 1 < r1.length)]
      · have lastCode : c1[c1.length - 1]? = some b := by
          simpa only [show i = c1.length - 1 by omega] using head1
        obtain ⟨row, next, hrow, hnext, fest, paesse⟩ := naht b lastCode seq
        refine ⟨row, next, ?_, ?_, fest, paesse⟩
        · rw [List.getElem?_append_left (by omega : i < r1.length)]
          have idx : i = r1.length - 1 := by omega
          rw [idx]
          exact hrow
        · rw [show i + 1 = r1.length by omega,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          exact hnext
    · have lower1 : c1.length ≤ i := by omega
      have lowerRows : r1.length ≤ i := by omega
      have head2 : c2[i - r1.length]? = some b := by
        rw [List.getElem?_append_right lower1] at head
        simpa only [len1] using head
      obtain ⟨row, next, hrow, hnext, fest, paesse⟩ :=
        folge2.2 (i - r1.length) (by omega) b head2 seq
      refine ⟨row, next, ?_, ?_, fest, paesse⟩
      · rw [List.getElem?_append_right lowerRows]
        exact hrow
      · rw [List.getElem?_append_right (by omega)]
        have idx : i + 1 - r1.length = (i - r1.length) + 1 := by omega
        rw [idx]
        exact hnext

end Gabbro.Core.Beobachtung
