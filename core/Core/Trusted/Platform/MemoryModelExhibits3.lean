module

public import Core.Trusted.Platform.MemoryModelExhibits
public import Core.Trusted.Platform.MemoryModelArch

/-
  TSO against the exhibits (PERFECT-MODEL §8 step M3): the store-buffering execution satisfies
  TSO consistency (its only TSO steps are the two initial reads-before edges, which do not
  cycle), while the WRC execution in `MemoryModelExhibits4` — thread 0 writes `x`, thread 1 reads `x` then writes
  `y`, thread 2 reads `y` then reads `x` initially, all relaxed — satisfies RC11-shaped
  consistency but not TSO: the write-read-from chain and the initial reads-before edge close a
  cycle in the TSO order through program-order edges that are not write-to-read. That cycle is
  the multi-copy-atomicity gap between RC11 and TSO, exhibited concretely.
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Axiomatic

theorem sbEx_tsoStep_cases {a b : Nat} (h : TsoStep sbEx (fun _ _ => False) a b) :
    (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 0) := by
  cases h with
  | inl h =>
      obtain ⟨hpo, hnot⟩ := h
      cases sbEx_po_cases hpo with
      | inl hp =>
          obtain ⟨rfl, rfl⟩ := hp
          exact absurd ⟨⟨_, _, _, _, rfl, Or.inl rfl⟩, ⟨_, _, _, _, rfl, Or.inl rfl⟩⟩ hnot
      | inr hp =>
          obtain ⟨rfl, rfl⟩ := hp
          exact absurd ⟨⟨_, _, _, _, rfl, Or.inl rfl⟩, ⟨_, _, _, _, rfl, Or.inl rfl⟩⟩ hnot
  | inr h =>
      cases h with
      | inl hrf => exact (sbEx_rf_false hrf).elim
      | inr h =>
          cases h with
          | inl hco => exact hco.elim
          | inr hrb => exact sbEx_rb_cases hrb

theorem sbEx_tso : TsoConsistentB sbEx (fun _ _ => False) := by
  refine ⟨sbEx_consistent, ?_⟩
  have key : ∀ {u v : Nat}, Reach (TsoStep sbEx (fun _ _ => False)) u v →
      (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 0) := by
    intro u v huv
    induction huv with
    | step hstep => exact sbEx_tsoStep_cases hstep
    | trans _ _ ih1 ih2 =>
        cases ih1 with
        | inl h1 =>
            cases ih2 with
            | inl h2 =>
                rw [h1.2] at h2
                cases h2.1
            | inr h2 =>
                rw [h1.2] at h2
                cases h2.1
        | inr h1 =>
            cases ih2 with
            | inl h2 =>
                rw [h1.2] at h2
                cases h2.1
            | inr h2 => exact Or.inr ⟨h1.1, h2.2⟩
  intro a ha
  cases key ha with
  | inl h => cases h.1.symm.trans h.2
  | inr h => cases h.1.symm.trans h.2

end Gabbro.Core.Ref
