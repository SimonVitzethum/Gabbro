module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A residual profile follows its code, and an access instruction spends at
    least one tick of its row before the successor row. -/
def RestZeilenFolge (code : List Befehl) (rows : KostenRestProfil) : Prop :=
  rows.length = code.length ∧
  ∀ i, i + 1 < code.length → ∀ form, code[i]? = some (.zugriff form) →
    ∃ row next, rows[i]? = some row ∧ rows[i+1]? = some next ∧
      next.fest + 1 ≤ row.fest ∧ row.paesse = next.paesse

/-- The row after the segment charges at least one tick less than its last row. -/
def RestZeilenEnde (code : List Befehl) (rows : KostenRestProfil)
    (footer : KostenRestZeile) : Prop :=
  ∀ form, code[code.length - 1]? = some (.zugriff form) →
    ∃ row, rows[rows.length - 1]? = some row ∧
      footer.fest + 1 ≤ row.fest ∧ row.paesse = footer.paesse

/-- A segment starts below `top`, ends above `bottom`, and debits each access. -/
def RestZeilenBand (code : List Befehl) (rows : KostenRestProfil)
    (top bottom : KostenRestZeile) : Prop :=
  RestZeilenFolge code rows ∧ RestZeilenEnde code rows bottom ∧
    (code ≠ [] → ∃ first, rows[0]? = some first ∧
      first.fest ≤ top.fest ∧ first.paesse = top.paesse)

private theorem vor_get (tail : KostenRestZeile) (n i : Nat) (hi : i < n) :
    (tail.vor n)[i]? = some (tail.zahle (n - i)) := by
  simp only [KostenRestZeile.vor, List.getElem?_map, List.getElem?_range hi, Option.map_some]

theorem RestZeilenFolge.vor (tail : KostenRestZeile) (code : List Befehl)
    (length : code.length = n) : RestZeilenFolge code (tail.vor n) := by
  constructor
  · simp only [KostenRestZeile.vor, List.length_map, List.length_range, length]
  · intro i hi form access
    have hiN : i < n := by omega
    have hnext : i + 1 < n := by omega
    refine ⟨tail.zahle (n - i), tail.zahle (n - (i + 1)), vor_get tail n i hiN,
      vor_get tail n (i + 1) hnext, ?_, rfl⟩
    simp only [KostenRestZeile.zahle]
    omega

theorem RestZeilenEnde.vor (tail : KostenRestZeile) (code : List Befehl)
    (length : code.length = n) (positive : 0 < n) : RestZeilenEnde code (tail.vor n) tail := by
  intro form last
  refine ⟨tail.zahle 1, ?_, ?_, rfl⟩
  · rw [show List.length (tail.vor n) = n by simp only [KostenRestZeile.vor, List.length_map, List.length_range]]
    rw [vor_get tail n (n - 1) (Nat.sub_lt (by omega) (by decide : 0 < 1))]
    simp only [KostenRestZeile.zahle]
    have pred : n - (n - 1) = 1 := by omega
    rw [pred]
  · simp only [KostenRestZeile.zahle]
    omega

theorem RestZeilenBand.vor (tail : KostenRestZeile) (code : List Befehl)
    (length : code.length = n) (positive : 0 < n) :
    RestZeilenBand code (tail.vor n) (tail.zahle n) tail := by
  refine ⟨RestZeilenFolge.vor tail code length, RestZeilenEnde.vor tail code length positive, ?_⟩
  intro nonempty
  refine ⟨tail.zahle n, vor_get tail n 0 (by omega), ?_, rfl⟩
  simp only [KostenRestZeile.zahle]
  omega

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

theorem RestZeilenEnde.append {c1 c2 : List Befehl} {r1 r2 : KostenRestProfil}
    {footer : KostenRestZeile} (f1 : RestZeilenFolge c1 r1)
    (f2 : RestZeilenFolge c2 r2) (e2 : RestZeilenEnde c2 r2 footer)
    (nonempty : c2 ≠ []) :
    RestZeilenEnde (c1 ++ c2) (r1 ++ r2) footer := by
  obtain ⟨len2, _⟩ := f2
  have c2pos : 0 < c2.length := List.length_pos_iff.mpr nonempty
  have r2pos : 0 < r2.length := by omega
  intro form last
  have last2 : c2[c2.length - 1]? = some (.zugriff form) := by
    rw [List.getElem?_append_right (by simp only [List.length_append]; omega)] at last
    have idx : (c1 ++ c2).length - 1 - c1.length = c2.length - 1 := by
      simp only [List.length_append]
      omega
    rw [idx] at last
    exact last
  obtain ⟨row, hr, fest, paesse⟩ := e2 form last2
  refine ⟨row, ?_, fest, paesse⟩
  rw [show (r1 ++ r2).length - 1 = r1.length + (r2.length - 1) by
    simp only [List.length_append]; omega,
    List.getElem?_append_right (by omega),
    show r1.length + (r2.length - 1) - r1.length = r2.length - 1 by omega]
  exact hr

theorem RestZeilenBand.append {c1 c2 : List Befehl} {r1 r2 : KostenRestProfil}
    {top1 bot1 top2 bot2 : KostenRestZeile}
    (b1 : RestZeilenBand c1 r1 top1 bot1) (b2 : RestZeilenBand c2 r2 top2 bot2)
    (nonempty1 : c1 ≠ []) (nonempty2 : c2 ≠ [])
    (link : bot1.fest ≥ top2.fest ∧ bot1.paesse = top2.paesse) :
    RestZeilenBand (c1 ++ c2) (r1 ++ r2) top1 bot2 := by
  obtain ⟨f1, e1, s1⟩ := b1
  obtain ⟨f2, e2, s2⟩ := b2
  refine ⟨?_, RestZeilenEnde.append f1 f2 e2 nonempty2, ?_⟩
  · apply folge_append f1 f2
    intro form last
    obtain ⟨r, hr, fest, paesse⟩ := e1 form last
    obtain ⟨first, hfirst, topBound, paesseFirst⟩ := s2 nonempty2
    refine ⟨r, first, hr, hfirst, ?_, ?_⟩
    · exact (Nat.add_le_add_right (topBound.trans link.1) 1).trans fest
    · rw [paesse, link.2, paesseFirst]
  · intro nonempty
    obtain ⟨first, hfirst, bound, paesseFirst⟩ := s1 nonempty1
    obtain ⟨len1, _⟩ := f1
    have r1pos : 0 < r1.length := by rw [len1]; exact List.length_pos_iff.mpr nonempty1
    refine ⟨first, ?_, bound, paesseFirst⟩
    rw [List.getElem?_append_left r1pos]
    exact hfirst

/-- A segment built with tail `tail` and budget `budget`: each access debits a
    tick, the last row stays above the tail, and the first row stays below the
    tail plus the budget. -/
def RestZeilenBandGut (code : List Befehl) (rows : KostenRestProfil)
    (tail : KostenRestZeile) (budget : Nat) : Prop :=
  RestZeilenFolge code rows ∧ RestZeilenEnde code rows tail ∧
    (code ≠ [] → ∃ first, rows[0]? = some first ∧
      first.fest ≤ tail.fest + budget ∧ first.paesse = tail.paesse)

theorem RestZeilenBandGut.vor (tail : KostenRestZeile) (code : List Befehl)
    (length : code.length = n) (positive : 0 < n) :
    RestZeilenBandGut code (tail.vor n) tail n := by
  refine ⟨RestZeilenFolge.vor tail code length, RestZeilenEnde.vor tail code length positive, ?_⟩
  intro nonempty
  refine ⟨tail.zahle n, vor_get tail n 0 (by omega), ?_, rfl⟩
  simp only [KostenRestZeile.zahle]
  omega

theorem RestZeilenBandGut.append {c1 c2 : List Befehl} {r1 r2 : KostenRestProfil}
    {tailL tail : KostenRestZeile} {budget1 budget2 : Nat}
    (nonempty1 : c1 ≠ []) (nonempty2 : c2 ≠ [])
    (b1 : RestZeilenBandGut c1 r1 tailL budget1)
    (b2 : RestZeilenBandGut c2 r2 tail budget2)
    (link : tail.fest + budget2 ≤ tailL.fest ∧ tailL.paesse = tail.paesse) :
    RestZeilenBandGut (c1 ++ c2) (r1 ++ r2) tail
      (budget1 + (tailL.fest - (tail.fest + budget2)) + budget2) := by
  obtain ⟨f1, e1, s1⟩ := b1
  obtain ⟨f2, e2, s2⟩ := b2
  refine ⟨?_, RestZeilenEnde.append f1 f2 e2 nonempty2, ?_⟩
  · apply folge_append f1 f2
    intro form last
    obtain ⟨r, hr, fest, paesse⟩ := e1 form last
    obtain ⟨first, hfirst, topBound, paesseFirst⟩ := s2 nonempty2
    refine ⟨r, first, hr, hfirst, ?_, ?_⟩
    · omega
    · rw [paesse, link.2, paesseFirst]
  · intro nonempty
    obtain ⟨first, hfirst, bound, paesseFirst⟩ := s1 nonempty1
    obtain ⟨len1, _⟩ := f1
    have r1pos : 0 < r1.length := by rw [len1]; exact List.length_pos_iff.mpr nonempty1
    refine ⟨first, ?_, ?_, ?_⟩
    · rw [List.getElem?_append_left r1pos]
      exact hfirst
    · omega
    · rw [paesseFirst, link.2]

theorem RestZeilenBandGut.ein (tail row : KostenRestZeile) (b : Befehl)
    (fest : tail.fest + 1 ≤ row.fest) (paesse : row.paesse = tail.paesse) :
    RestZeilenBandGut [b] [row] tail (row.fest - tail.fest) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · simp only [List.length_singleton]
    · intro i hi; simp only [List.length_singleton] at hi; omega
  · intro form last
    refine ⟨row, by simp only [List.length_singleton, Nat.sub_self, List.getElem?_cons_zero], ?_, paesse⟩
    exact fest
  · intro nonempty
    refine ⟨row, by simp only [List.length_singleton, Nat.sub_self, List.getElem?_cons_zero], ?_, paesse⟩
    omega

end Gabbro.Core.Beobachtung
