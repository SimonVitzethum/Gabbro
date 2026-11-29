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
  simp [sequentialArt, kostenTaktart]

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

private theorem vor_row (tail : KostenRestZeile) (n i : Nat) (hi : i < n) :
    (tail.vor n)[i]? = some (tail.zahle (n - i)) := by
  simp only [KostenRestZeile.vor, List.getElem?_map, List.getElem?_range hi, Option.map_some]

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

theorem zeilenversorgung_vor (tail : KostenRestZeile) (code : List Befehl)
    (length : code.length = n) :
    Zeilenversorgung code (tail.vor n) tail n := by
  by_cases positive : 0 < n
  · obtain ⟨f, e, s⟩ := RestZeilenBandGut.vor tail code length positive
    refine ⟨⟨f, e, s⟩, vor_positiv tail n, ?_, ?_⟩
    · constructor
      · simp only [KostenRestZeile.vor, List.length_map, List.length_range]
        exact length.symm
      · intro i hi b head seq
        have hiN : i < n := by omega
        have hnext : i + 1 < n := by omega
        refine ⟨tail.zahle (n - i), tail.zahle (n - (i + 1)), ?_, ?_, ?_, rfl⟩
        · rw [vor_row tail n i hiN]
        · rw [vor_row tail n (i + 1) hnext]
        · simp only [KostenRestZeile.zahle]
          omega
    · intro b last seq
      refine ⟨tail.zahle 1, ?_, ?_, rfl⟩
      · rw [show (tail.vor n).length - 1 = n - 1 by
          simp only [KostenRestZeile.vor, List.length_map, List.length_range]]
        rw [vor_row tail n (n - 1) (Nat.sub_lt positive (by decide : 0 < 1))]
        rw [show n - (n - 1) = 1 by omega]
      · simp only [KostenRestZeile.zahle]
        omega
  · have zero : n = 0 := by omega
    subst n
    have codeEmpty : code = [] := by
      cases code with
      | nil => rfl
      | cons c rest =>
          simp only [List.length_cons] at zero
          omega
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
      exact (nonempty rfl).elim
    · intro row member
      cases member
    · constructor
      · rfl
      · intro i hi
        omega
    · intro b last
      cases last

theorem zeilenversorgung_vor_bei (base tail : KostenRestZeile) (code : List Befehl)
    (length : code.length = n) (hbase : tail.fest ≤ base.fest)
    (hpaesse : base.paesse = tail.paesse)
    (hbudget : base.fest + n ≤ tail.fest + budget) :
    Zeilenversorgung code (base.vor n) tail budget := by
  by_cases positive : 0 < n
  · obtain ⟨f, e, s⟩ := RestZeilenBandGut.vor base code length positive
    refine ⟨⟨f, ?_, ?_⟩, vor_positiv base n, ?_, ?_⟩
    · intro form last
      obtain ⟨row, hr, fest, paesse⟩ := e form last
      have idx : n - (n - 1) = 1 := by omega
      have hr' : (base.vor n)[n - 1]? = some row := by
        simpa only [KostenRestZeile.vor, List.length_map, List.length_range] using hr
      rw [vor_row base n (n - 1) (Nat.sub_lt positive (by decide : 0 < 1))] at hr'
      have rowEq : base.zahle (n - (n - 1)) = row := Option.some.inj hr'
      rw [idx] at rowEq
      subst row
      refine ⟨base.zahle 1, ?_, ?_, ?_⟩
      · rw [show (base.vor n).length - 1 = n - 1 by
          simp only [KostenRestZeile.vor, List.length_map, List.length_range]]
        rw [vor_row base n (n - 1) (Nat.sub_lt positive (by decide : 0 < 1))]
        rw [idx]
      · simp only [KostenRestZeile.zahle]
        omega
      · simpa only [KostenRestZeile.zahle] using hpaesse
    · have nonempty : code ≠ [] := by
        intro empty
        subst empty
        simp only [List.length_nil] at length
        omega
      obtain ⟨first, hfirst, firstBound, firstPaesse⟩ := s nonempty
      intro ignored
      refine ⟨first, hfirst, ?_, ?_⟩
      · exact firstBound.trans hbudget
      · rw [firstPaesse, hpaesse]
    · constructor
      · simpa only [KostenRestZeile.vor, List.length_map, List.length_range] using length.symm
      · intro i hi b head seq
        have hiN : i < n := by omega
        have hnext : i + 1 < n := by omega
        refine ⟨base.zahle (n - i), base.zahle (n - (i + 1)), ?_, ?_, ?_, rfl⟩
        · rw [vor_row base n i hiN]
        · rw [vor_row base n (i + 1) hnext]
        · simp only [KostenRestZeile.zahle]
          omega
    · intro b last seq
      refine ⟨base.zahle 1, ?_, ?_, ?_⟩
      · rw [show (base.vor n).length - 1 = n - 1 by
          simp only [KostenRestZeile.vor, List.length_map, List.length_range]]
        rw [vor_row base n (n - 1) (Nat.sub_lt positive (by decide : 0 < 1))]
        rw [show n - (n - 1) = 1 by omega]
      · simp only [KostenRestZeile.zahle]
        omega
      · simpa only [KostenRestZeile.zahle] using hpaesse
  · have zero : n = 0 := by omega
    subst n
    have codeEmpty : code = [] := by
      cases code with
      | nil => rfl
      | cons c rest =>
          simp only [List.length_cons] at zero
          omega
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
      exact (nonempty rfl).elim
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
  have len1 := f1.1
  have len2 := f2.1
  refine ⟨⟨?_, ?_, ?_⟩, zeilenPositiv_append pos1 pos2, ?_, ?_⟩
  · apply folge_append f1 f2
    intro form last
    obtain ⟨r, hr, fest, paesse⟩ := e1 form last
    obtain ⟨first, hfirst, topBound, paesseFirst⟩ := s2 nonempty2
    refine ⟨r, first, hr, hfirst, ?_, ?_⟩
    · exact (Nat.add_le_add_right (topBound.trans link.1) 1).trans fest
    · rw [paesse, link.2, paesseFirst]
  · exact RestZeilenEnde.append f1 f2 e2 nonempty2
  · intro nonempty
    have c1pos : 0 < c1.length := List.length_pos_iff.mpr nonempty1
    have r1pos : 0 < r1.length := by omega
    obtain ⟨first, hfirst, bound, paesseFirst⟩ := s1 nonempty1
    refine ⟨first, ?_, ?_, ?_⟩
    · rw [List.getElem?_append_left (by omega)]
      exact hfirst
    · have hcancel : (tailL.fest - (tail.fest + budget2)) + (tail.fest + budget2) =
          tailL.fest := Nat.sub_add_cancel link.1
      have hnew : tail.fest +
          (budget1 + (tailL.fest - (tail.fest + budget2)) + budget2) =
          tailL.fest + budget1 := by omega
      rw [hnew]
      exact bound
    · rw [paesseFirst, link.2]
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
        · have isLast : i = c1.length - 1 := by omega
          have lastCode : c1[c1.length - 1]? = some b := by simpa only [isLast] using head1
          obtain ⟨row, hrow, festRow, paesseRow⟩ := ende1 b lastCode seq
          obtain ⟨first, hfirst, boundFirst, paesseFirst⟩ := s2 nonempty2
          refine ⟨row, first, ?_, ?_, ?_, ?_⟩
          · rw [List.getElem?_append_left (by omega)]
            have idx : i = r1.length - 1 := by omega
            rw [idx]
            exact hrow
          · rw [show i + 1 = r1.length by omega, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self]
            exact hfirst
          · omega
          · rw [paesseRow, link.2, paesseFirst]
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
    obtain ⟨len2, _⟩ := folge2
    have c2pos : 0 < c2.length := List.length_pos_iff.mpr nonempty2
    have r2pos : 0 < r2.length := by omega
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

/-- The boundary between two segments: the last row of the first segment
    releases a tick to the first row of the second at every sequential or
    access instruction. -/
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
