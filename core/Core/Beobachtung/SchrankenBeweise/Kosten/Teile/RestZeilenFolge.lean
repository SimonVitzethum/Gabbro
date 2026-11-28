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
      row.fest = next.fest + 1 ∧ row.paesse = next.paesse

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

private theorem folge_append {c1 c2 : List Befehl} {r1 r2 : KostenRestProfil}
    (f1 : RestZeilenFolge c1 r1) (f2 : RestZeilenFolge c2 r2)
    (boundary : ∀ form, c1[c1.length - 1]? = some (.zugriff form) →
      ∃ row next, r1[r1.length - 1]? = some row ∧ r2[0]? = some next ∧
        row.fest = next.fest + 1 ∧ row.paesse = next.paesse) :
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
      · have bnd := boundary form (by simpa [show i = c1.length - 1 by omega] using access1)
        obtain ⟨row, next, hrow, hnext, fest, paesse⟩ := bnd
        refine ⟨row, next, ?_, ?_, fest, paesse⟩
        · rw [List.getElem?_append_left (by omega : i < r1.length)]
          simpa [show i = r1.length - 1 by omega] using hrow
        · rw [show i + 1 = r1.length by omega, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self]
          exact hnext
    · have lower1 : c1.length ≤ i := by omega
      have lowerRows : r1.length ≤ i := by omega
      have access2 : c2[i - r1.length]? = some (.zugriff form) := by
        rw [List.getElem?_append_right lower1] at access
        simpa [len1] using access
      obtain ⟨row, next, hrow, hnext, fest, paesse⟩ :=
        step2 (i - r1.length) (by omega) form access2
      refine ⟨row, next, ?_, ?_, fest, paesse⟩
      · rw [List.getElem?_append_right lowerRows]
        exact hrow
      · rw [List.getElem?_append_right (by omega : r1.length ≤ i + 1)]
        have idx : i + 1 - r1.length = (i - r1.length) + 1 := by omega
        rw [idx]
        exact hnext

end Gabbro.Core.Beobachtung
