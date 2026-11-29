module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestProfilBasis

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast.Semantik

/-- A code interval paired with the rows generated for it. Composition takes
    its offset from emitted code. A loop's test address is derived from the
    lengths of its setup and condition, in the same address space. -/
inductive RestProfilBand : Nat → List Befehl → KostenRestProfil → Prop where
  | leer (pc : Nat) : RestProfilBand pc [] []
  | vor (pc : Nat) (code : List Befehl) (tail : KostenRestZeile) :
      RestProfilBand pc code (tail.vor code.length)
  | einzel (pc : Nat) (b : Befehl) (row : KostenRestZeile) :
      RestProfilBand pc [b] [row]
  | folge {pc : Nat} {left right : List Befehl} {lrows rrows : KostenRestProfil} :
      RestProfilBand pc left lrows → RestProfilBand (pc + left.length) right rrows →
      RestProfilBand pc (left ++ right) (lrows ++ rrows)
  | test (pc : Nat) (b : Befehl) (art : kostenTaktart b = .schleifenTest)
      (tail : KostenRestZeile) (cleanup body condition : Nat) :
      RestProfilBand pc [b]
        [⟨1 + cleanup + tail.fest, (pc, body + 1 + condition + 1) :: tail.paesse⟩]

theorem schleifenRestZeilen_laenge (tail : KostenRestZeile) (test init cond body exit passes : Nat) :
    (schleifenRestZeilen tail test init cond body exit passes).1.length = init + cond + 1 := by
  simp only [schleifenRestZeilen, List.length_append, KostenRestZeile.vor_laenge,
    List.length_singleton]

theorem RestProfilBand.laenge {pc : Nat} {code : List Befehl} {rows : KostenRestProfil}
    (band : RestProfilBand pc code rows) : rows.length = code.length := by
  induction band with
  | leer => rfl
  | vor => exact KostenRestZeile.vor_laenge _ _
  | einzel => rfl
  | folge _ _ left right => simp only [List.length_append, left, right]
  | test => rfl

/-- A pointwise view of a leaf of the alignment. For a reservation the result
    contains the tail and the remaining instruction count at the selected PC. -/
inductive RestProfilZeilenform (pc : Nat) (b : Befehl) : KostenRestZeile → Prop where
  | vor (start : Nat) (code : List Befehl) (tail : KostenRestZeile)
      (inside : pc - start < code.length) (lower : start ≤ pc)
      (present : code[pc - start]? = some b) :
      RestProfilZeilenform pc b (tail.zahle (code.length - (pc - start)))
  | einzel (row : KostenRestZeile) : RestProfilZeilenform pc b row
  | test (art : kostenTaktart b = .schleifenTest)
      (tail : KostenRestZeile) (cleanup body condition : Nat) :
      RestProfilZeilenform pc b
        ⟨1 + cleanup + tail.fest, (pc, body + 1 + condition + 1) :: tail.paesse⟩

theorem RestProfilBand.amOrt {start : Nat} {code : List Befehl} {rows : KostenRestProfil}
    (band : RestProfilBand start code rows) {i : Nat} {b : Befehl}
    (codeAt : code[i]? = some b) :
    ∃ row, rows[i]? = some row ∧ RestProfilZeilenform (start + i) b row := by
  induction band generalizing i with
  | leer => cases codeAt
  | vor pc code tail =>
    have inside : i < code.length := by
      by_cases h : i < code.length
      · exact h
      · rw [List.getElem?_eq_none (Nat.le_of_not_gt h)] at codeAt
        cases codeAt
    refine ⟨_, KostenRestZeile.vor_an tail code.length i inside, ?_⟩
    have idx : pc + i - pc = i := by omega
    have form := RestProfilZeilenform.vor pc code tail (b := b)
      (pc := pc + i) (by rwa [idx]) (by omega) (by rwa [idx])
    simpa only [idx] using form
  | einzel pc inst row =>
    cases i with
    | zero =>
      cases codeAt
      exact ⟨row, rfl, .einzel row⟩
    | succ i => cases codeAt
  | @folge pc left right lrows rrows lband rband leftIH rightIH =>
    by_cases isLeft : i < left.length
    · rw [List.getElem?_append_left isLeft] at codeAt
      obtain ⟨row, atRow, form⟩ := leftIH codeAt
      rw [List.getElem?_append_left (by rwa [lband.laenge])]
      exact ⟨row, atRow, form⟩
    · have isRight := Nat.le_of_not_gt isLeft
      rw [List.getElem?_append_right isRight] at codeAt
      obtain ⟨row, atRow, form⟩ := rightIH codeAt
      rw [List.getElem?_append_right (by rwa [lband.laenge]), lband.laenge]
      have pcEq : pc + left.length + (i - left.length) = pc + i := by omega
      exact ⟨row, atRow, pcEq ▸ form⟩
  | test pc inst art tail cleanup body condition =>
    cases i with
    | zero =>
      cases codeAt
      exact ⟨_, rfl, .test art tail cleanup body condition⟩
    | succ i => cases codeAt

/-- The last position of a straight-line reservation charges its continuation,
    the additional reservation (for example a callee) and one own tick. -/
theorem restProfilBand_vor_letzte (tail : KostenRestZeile) (extra : Nat) {ticks : Nat}
    (nonempty : 0 < ticks) :
    ((tail.zahle extra).vor ticks)[ticks - 1]? = some ((tail.zahle extra).zahle 1) := by
  rw [KostenRestZeile.vor_an _ ticks (ticks - 1) (by omega)]
  rw [show ticks - (ticks - 1) = 1 by omega]

/-- Successive positions in a single reservation keep their pass terms and
    spend exactly one fixed tick. The proof uses only instruction offsets. -/
theorem restProfilBand_vor_nachfolger (tail : KostenRestZeile) {ticks i : Nat}
    (inside : i + 1 < ticks) :
    ∃ row next,
      (tail.vor ticks)[i]? = some row ∧ (tail.vor ticks)[i + 1]? = some next ∧
      next.fest + 1 = row.fest ∧ next.paesse = row.paesse := by
  refine ⟨_, _, KostenRestZeile.vor_an tail ticks i (by omega),
    KostenRestZeile.vor_an tail ticks (i + 1) inside, ?_, rfl⟩
  simp only [KostenRestZeile.zahle]
  omega

end Gabbro.Core.Beobachtung
