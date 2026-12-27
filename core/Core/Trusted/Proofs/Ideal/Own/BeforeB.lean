module

public import Core.Trusted.Proofs.Ideal.Own.RefinesB

/-
  What an execution of B may leave out of its definitions: an erasure or a write-back covers a word only through a cell
  that was created before it (`Execution.Covers.before`), and a read never names an undeclared write (`no_undWrite`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution}

/-- `Execution.Covers` names no event, so in an execution where a context erases or writes back through a handle it
    never got (the loader leaves any handle in a register), a cell created later under the name of that handle would
    make the event cover its words afterwards. `Temporal` refuses such an execution: the cell was created before the
    event, in happens-before, and no other creation bears its name. -/
theorem Execution.Covers.before (ht : Temporal x) {u l : Nat} {c : Ctx} {h : Handle}
    (he : x.event u = some (.erase c h) ∨ x.event u = some (.persist c h)) (hc : x.Covers h l) :
    ∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧ Hb x n u ∧
      h.base ≤ l ∧ l < h.base + size ∧
      ∀ m s o lb k p, x.Created m h.base s h.gen o lb k p → m = n := by
  obtain ⟨n, s, o, lb, k, p, h1, h2, h3⟩ := hc
  have one := ht.2.2.2.2.1
  have live : x.Holds c h u ∧ x.LiveAt u h.base h.gen ∨ x.Reclaims u h ∨ x.Revoked u h := by
    rcases he with he | he
    · exact (ht.1 u _ c h he ⟨rfl, rfl⟩).imp_right (Or.imp_right And.right)
    · exact (ht.1 u _ c h he ⟨rfl, rfl⟩).imp_right (Or.imp_right And.right)
  rcases live with ⟨-, a, s', o', lb', k', p', h4, h5, -⟩ | ⟨-, h4, -⟩ | ⟨-, -, r, d, h', shp, h4, h5, h6, h7, -⟩
  · cases one _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h4
    exact ⟨n, s, o, lb, k, p, h1, h5, h2, h3, fun m _ _ _ _ _ h6 => one _ _ _ _ _ _ _ _ _ _ _ _ _ _ h6 h1⟩
  · obtain ⟨_, _, _, _, h5, -, -⟩ := h4
    rcases he with he | he <;> cases he.symm.trans h5
  · -- the revocation itself used the cell alive
    rcases ht.1 r _ d h' h4 ⟨rfl, rfl⟩ with ⟨-, a, s', o', lb', k', p', h8, h9, -⟩ | ⟨-, ⟨_, _, _, _, h8, -, -⟩, -⟩ |
      ⟨h8, -⟩
    · rw [h5, h6] at h8
      cases one _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h8
      exact ⟨n, s, o, lb, k, p, h1, .trans h9 h7, h2, h3,
        fun m _ _ _ _ _ h6 => one _ _ _ _ _ _ _ _ _ _ _ _ _ _ h6 h1⟩
    · cases h4.symm.trans h8
    · cases h8

/-- On hardware without undeclared accesses (row 24, which every accepted text selects) and with device memory that
    stray accesses leave alone (row 56) no event is an undeclared write, so
    `ReadsFromReal` needs no case for a read that names one. -/
theorem no_undWrite {code : Code} {hw : Hw} {out device : Ctx → Bool} {clearance : Ctx → Nat} {dom0 : Ctx → Nat}
    {t0 : Ctx → TCtl} {img ua0 : Nat → Nat} (h : ExecutionOfFrom code hw out device clearance dom0 t0 img ua0 x)
    (h24 : hw.noUndeclaredAccess = true) (h56 : hw.deviceReadsQuiet = true) (i l v : Nat) :
    x.event i ≠ some (.undWrite l v) := fun h1 => by
  obtain ⟨-, -, -, -, -, -, -, h2, -⟩ := h
  rcases (h2 i l v h1).1 with h3 | ⟨h3, -⟩
  · exact absurd (h24.symm.trans h3) Bool.noConfusion
  · exact absurd (h56.symm.trans h3) Bool.noConfusion

end Gabbro.Core.Axiomatic
