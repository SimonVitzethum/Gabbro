module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestZeilenFolge
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestprofilePositiv

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- An instruction whose successor is the next instruction and whose reservation
    releases one tick with an unchanged pass list. -/
def sequentialArt (b : Befehl) : Prop :=
  kostenTaktart b = .zuweisung ∨ kostenTaktart b = .linear ∨ kostenTaktart b = .zugriff

theorem sequentialArt_zugriff (form : Zugriffsform) : sequentialArt (.zugriff form) := by
  simp only [sequentialArt, kostenTaktart]
  exact Or.inr (Or.inr rfl)

/-- Between two consecutive instructions of a sequential class the row releases
    one tick and keeps its pass list. -/
def ZeilenFolgeSeq (code : List Befehl) (rows : KostenRestProfil) : Prop :=
  rows.length = code.length ∧
  ∀ i, i + 1 < code.length → ∀ b, code[i]? = some b → sequentialArt b →
    ∃ row next, rows[i]? = some row ∧ rows[i + 1]? = some next ∧
      next.fest + 1 ≤ row.fest ∧ row.paesse = next.paesse

/-- A segment ends above its tail with the tail's pass list when its last
    instruction is sequential. -/
def ZeilenEndeSeq (code : List Befehl) (rows : KostenRestProfil)
    (tail : KostenRestZeile) : Prop :=
  ∀ b, code[code.length - 1]? = some b → sequentialArt b →
    ∃ row, rows[rows.length - 1]? = some row ∧
      tail.fest + 1 ≤ row.fest ∧ row.paesse = tail.paesse

/-- The complete row supply of a code segment: its rows follow the code, every
    row is positive, the first row stays below the tail plus the budget, each
    sequential successor releases one tick, and the segment ends above its tail. -/
def Zeilenversorgung (code : List Befehl) (rows : KostenRestProfil)
    (tail : KostenRestZeile) (budget : Nat) : Prop :=
  RestZeilenBandGut code rows tail budget ∧
  ZeilenPositiv rows ∧ ZeilenFolgeSeq code rows ∧ ZeilenEndeSeq code rows tail

theorem zeilenversorgung_vor (tail : KostenRestZeile) (code : List Befehl)
    (length : code.length = n) :
    Zeilenversorgung code (tail.vor n) tail n := by
  by_cases positive : 0 < n
  · obtain ⟨band, folge, ende⟩ := RestZeilenBandGut.vor tail code length positive
    refine ⟨⟨band, folge, ende⟩, vor_positiv tail n, ?_, ?_⟩
    · constructor
      · simp only [KostenRestZeile.vor, List.length_map, List.length_range, length]
      · intro i hi b head seq
        have hiN : i < n := by omega
        have hnext : i + 1 < n := by omega
        refine ⟨tail.zahle (n - i), tail.zahle (n - (i + 1)), ?_, ?_, ?_, rfl⟩
        · rw [vor_get tail n i hiN]
        · rw [vor_get tail n (i + 1) hnext]
        · simp only [KostenRestZeile.zahle]
          omega
    · intro b last seq
      refine ⟨tail.zahle 1, ?_, ?_, rfl⟩
      · rw [show (tail.vor n).length - 1 = n - 1 by
          simp only [KostenRestZeile.vor, List.length_map, List.length_range]]
        rw [vor_get tail n (n - 1) (Nat.sub_lt positive (by decide : 0 < 1))]
      · simp only [KostenRestZeile.zahle]
  · have zero : n = 0 := by omega
    subst n
    have codeEmpty : code = [] := List.length_eq_zero.mp length
    subst code
    simp only [KostenRestZeile.vor, List.range_zero, List.map_nil, List.length_nil,
      Nat.zero_sub, List.getElem?_nil]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · constructor
      · rfl
      · intro i hi
        omega
    · intro form last
      cases last
    · intro nonempty
      cases nonempty
    · intro row member
      cases member
    · constructor
      · rfl
      · intro i hi
        omega
    · intro b last
      cases last

theorem zeilenversorgung_ein (tail row : KostenRestZeile) (b : Befehl)
    (fest : tail.fest + 1 ≤ row.fest) (paesse : row.paesse = tail.paesse) :
    Zeilenversorgung [b] [row] tail (row.fest - tail.fest) := by
  have band := RestZeilenBandGut.ein tail row b fest paesse
  refine ⟨band, ?_, ?_, ?_⟩
  · exact zeilenPositiv_single (by omega)
  · constructor
    · simp only [List.length_singleton]
    · intro i hi
      simp only [List.length_singleton] at hi
      omega
  · intro c last seq
    refine ⟨row, ?_, fest, paesse⟩
    simp only [List.length_singleton, Nat.sub_self, List.getElem?_cons_zero]

theorem zeilenversorgung_append {c1 c2 : List Befehl} {r1 r2 : KostenRestProfil}
    {tailL tail : KostenRestZeile} {budget1 budget2 : Nat}
    (nonempty1 : c1 ≠ []) (nonempty2 : c2 ≠ [])
    (v1 : Zeilenversorgung c1 r1 tailL budget1)
    (v2 : Zeilenversorgung c2 r2 tail budget2)
    (link : tail.fest + budget2 ≤ tailL.fest ∧ tailL.paesse = tail.paesse) :
    Zeilenversorgung (c1 ++ c2) (r1 ++ r2) tail
      (budget1 + (tailL.fest - (tail.fest + budget2)) + budget2) := by
  obtain ⟨band1, pos1, folge1, ende1⟩ := v1
  obtain ⟨band2, pos2, folge2, ende2⟩ := v2
  obtain ⟨f1, e1, s1⟩ := band1
  obtain ⟨f2, e2, s2⟩ := band2
  refine ⟨RestZeilenBandGut.append nonempty1 nonempty2 band1 band2 link,
    zeilenPositiv_append pos1 pos2, ?_, ?_⟩
  · constructor
    · simp only [List.length_append, f1.1, f2.1]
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
        · have isLast : i = c1.length - 1 := by omega
          have lastCode : c1[c1.length - 1]? = some b := by simpa only [isLast] using head1
          obtain ⟨row, hrow, festRow, paesseRow⟩ := ende1 b lastCode seq
          obtain ⟨first, hfirst, boundFirst, paesseFirst⟩ := s2 nonempty2
          refine ⟨row, first, ?_, ?_, ?_, ?_⟩
          · rw [List.getElem?_append_left (by omega : i < r1.length)]
            simpa only [isLast, show i = r1.length - 1 by omega] using hrow
          · rw [show i + 1 = r1.length by omega, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self]
            exact hfirst
          · omega
          · rw [paesseRow, link.2, paesseFirst]
      · have lower1 : c1.length ≤ i := by omega
        have lowerRows : r1.length ≤ i := by omega
        have head2 : c2[i - r1.length]? = some b := by
          rw [List.getElem?_append_right lower1] at head
          simpa only [f1.1] using head
        obtain ⟨row, next, hrow, hnext, fest, paesse⟩ :=
          folge2.2 (i - r1.length) (by omega) b head2 seq
        refine ⟨row, next, ?_, ?_, fest, paesse⟩
        · rw [List.getElem?_append_right lowerRows]
          exact hrow
        · rw [List.getElem?_append_right (by omega : r1.length ≤ i + 1)]
          have idx : i + 1 - r1.length = (i - r1.length) + 1 := by omega
          rw [idx]
          exact hnext
  · intro b last seq
    obtain ⟨len2, _⟩ := f2
    have hcode : c2[c2.length - 1]? = some b := by
      rw [List.getElem?_append_right (by simp only [List.length_append]; omega)] at last
      have idx : (c1 ++ c2).length - 1 - c1.length = c2.length - 1 := by
        simp only [List.length_append]
        omega
      rw [idx] at last
      exact last
    obtain ⟨row, hrow, fest, paesse⟩ := ende2 b hcode seq
    refine ⟨row, ?_, fest, paesse⟩
    rw [show (r1 ++ r2).length - 1 = r1.length + (r2.length - 1) by
      simp only [List.length_append]; omega,
      List.getElem?_append_right (by omega),
      show r1.length + (r2.length - 1) - r1.length = r2.length - 1 by omega]
    exact hrow

end Gabbro.Core.Beobachtung
