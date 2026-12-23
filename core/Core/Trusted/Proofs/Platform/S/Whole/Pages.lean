module

public import Core.Trusted.Goal.LegsS

/-
  The pages of the host contracts: every contract a program can name maps pages of a positive number of bytes, whole
  words of eight, and every range it maps begins at one. So the words `SysIO.mappedWords` counts for a mapping are those
  of all pages the range touches, and the count is never empty.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- What the count of a mapping needs of a contract. -/
structure OsContract.Paged (c : OsContract) : Prop where
  pos : 0 < c.io.pageBytes
  words : 8 ∣ c.io.pageBytes
  starts : ∀ n args r a len, c.io.maps n args r = some (a, len) → a % c.io.pageBytes = 0

theorem genericContract_paged : genericContract.Paged where
  pos := Nat.succ_pos 4095
  words := ⟨512, rfl⟩
  starts n args r a len h := by
    have h : (if (n = 2 ∨ n = 5 ∧ r = args.getD 0 0) ∧ 2 ^ 32 ≤ r ∧ r % 4096 = 0 ∧
        r + args.getD (if n = 2 then 0 else 1) 0 ≤ 2 ^ 47 then some (r, args.getD (if n = 2 then 0 else 1) 0)
      else none) = some (a, len) := h
    rw [Option.ite_none_right_eq_some] at h
    obtain ⟨h1, h2⟩ := h
    cases h2
    exact h1.2.2.1

theorem blindContract_paged : blindContract.Paged :=
  ⟨genericContract_paged.pos, genericContract_paged.words, genericContract_paged.starts⟩

/-- Every contract of the catalogue is paged: one that is not does not come into it. -/
theorem osCatalogue_paged {i : Nat} {c : OsContract} (h : osCatalogue i = some c) : c.Paged := by
  unfold osCatalogue at h
  split at h
  · cases h
    exact genericContract_paged
  · cases h
    exact blindContract_paged
  · cases h

theorem osCatalogue_page {i : Nat} {c : OsContract} (h : osCatalogue i = some c) : c.io.pageBytes = 4096 := by
  unfold osCatalogue at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h

/-- The words counted for a mapping are those of whole pages, from the start of the range to its end. -/
theorem mappedWords_pages {c : OsContract} (h : c.Paged) (len : Nat) : 8 * c.io.mappedWords len =
    (len + c.io.pageBytes - 1) / c.io.pageBytes * c.io.pageBytes ∧ len ≤ 8 * c.io.mappedWords len := by
  obtain ⟨h1, ⟨k, h2⟩, _⟩ := h
  rw [SysIO.mappedWords]
  generalize c.io.pageBytes = B at *
  subst h2
  have h3 : ∀ q, 8 * ((q * (8 * k) + 7) / 8) = q * (8 * k) := fun q => by
    rw [Nat.mul_left_comm q 8 k, Nat.mul_add_div (Nat.succ_pos 7)]
    rfl
  rw [h3]
  refine ⟨rfl, ?_⟩
  have h4 := Nat.lt_div_mul_add (a := len + 8 * k - 1) h1
  generalize (len + 8 * k - 1) / (8 * k) * (8 * k) = q at *
  generalize 8 * k = b at *
  clear h3
  omega

end Gabbro.Core.S

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- The contract of every text is paged. -/
theorem contractOf_paged (p : String) : (contractOf p).Paged := by
  unfold contractOf
  cases h : S.osCatalogue (osOfText p) with
  | none => exact S.genericContract_paged
  | some c => exact S.osCatalogue_paged h

theorem contractOf_page (p : String) : (contractOf p).io.pageBytes = 4096 := by
  unfold contractOf
  cases h : S.osCatalogue (osOfText p) with
  | none => rfl
  | some c => exact S.osCatalogue_page h

theorem CodeModel.loaded_page (M : CodeModel) (p : String) : M.loaded p =
    ((M.ownMemory p).filter fun r => 2 ^ 32 ≤ r.1 ∧ r.1 % 4096 = 0 ∧ r.2 % 4096 = 0 ∧ r.1 + r.2 ≤ 2 ^ 47).toList := by
  unfold CodeModel.loaded
  rw [contractOf_page]

end Gabbro.Core.Goal
