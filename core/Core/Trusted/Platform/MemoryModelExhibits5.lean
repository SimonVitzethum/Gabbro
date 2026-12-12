module

public import Core.Trusted.Platform.MemoryModelExhibits4

/-
  The WRC execution, concluded (PERFECT-MODEL §8 step M3): coherence against the eco
  classification, the remaining consistency fields, and the TSO cycle — reads-from
  (0→1, 2→3), program order (1→2, 3→4, neither write-to-read) and the initial
  reads-before edge (4→0) — separating RC11-shaped consistency from TSO consistency.
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Axiomatic

theorem wrcEx_kohaerent : ∀ a b, Hb wrcEx a b → ¬ Eco wrcEx (fun _ _ => False) b a := by
  intro a b hhb heco
  cases wrcEx_hb_cases hhb with
  | inl hh =>
      obtain ⟨rfl, rfl⟩ := hh
      cases wrcEx_eco_cases heco with
      | inl he => cases he.1
      | inr he =>
          cases he with
          | inl he => cases he.2
          | inr he =>
              cases he with
              | inl he => cases he.1
              | inr he => cases he.1
  | inr hh =>
      obtain ⟨rfl, rfl⟩ := hh
      cases wrcEx_eco_cases heco with
      | inl he => cases he.1
      | inr he =>
          cases he with
          | inl he => cases he.1
          | inr he =>
              cases he with
              | inl he => cases he.2
              | inr he => cases he.2

theorem wrcEx_not_isSc {i : Nat} (h : IsSc wrcEx i) : False := by
  obtain ⟨h1, e1, a1, d1, hev, hsc⟩ := h
  rcases wrcEx_event_cases hev with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ |
    ⟨rfl, h2⟩ <;>
    cases h2 <;>
    cases hsc

theorem wrcEx_psc_acyclic : Acyclic (Psc wrcEx (fun _ _ => False)) := by
  have key : ∀ {u v : Nat}, Reach (Psc wrcEx (fun _ _ => False)) u v → IsSc wrcEx u := by
    intro u v huv
    induction huv with
    | step hstep => exact hstep.1
    | trans _ _ ih1 _ih2 => exact ih1
  intro a ha
  exact wrcEx_not_isSc (key ha)

theorem wrcEx_porf_lt {i j : Nat} (h : Reach (PoRf wrcEx) i j) : i < j := by
  induction h with
  | step hstep =>
      cases hstep with
      | inl hpo =>
          cases wrcEx_po_cases hpo with
          | inl hp => obtain ⟨rfl, rfl⟩ := hp; decide
          | inr hp => obtain ⟨rfl, rfl⟩ := hp; decide
      | inr hrf =>
          cases wrcEx_rf_cases hrf with
          | inl hc => rw [hc.1, hc.2]; decide
          | inr hc => rw [hc.1, hc.2]; decide
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

theorem wrcEx_ohneLB : Acyclic (PoRf wrcEx) := by
  intro a ha
  exact absurd (wrcEx_porf_lt ha) (Nat.lt_irrefl a)

theorem wrcEx_atom : ∀ (w u w' : Nat), Rf wrcEx w u → IsRmw wrcEx u →
    (fun _ _ => False) w w' → ¬ (fun _ _ => False) w' u := by
  intro w u w' hrf hrmw _hco
  obtain ⟨h1, e1, a1, d1, hev, hkind⟩ := hrmw
  cases wrcEx_rf_cases hrf with
  | inl hc =>
      obtain ⟨-, rfl⟩ := hc
      rcases wrcEx_event_cases hev with ⟨h1c, h2⟩ | ⟨h1c, h2⟩ | ⟨h1c, h2⟩ | ⟨h1c, h2⟩ |
        ⟨h1c, h2⟩ <;>
        cases h1c <;> cases h2 <;> cases hkind
  | inr hc =>
      obtain ⟨-, rfl⟩ := hc
      rcases wrcEx_event_cases hev with ⟨h1c, h2⟩ | ⟨h1c, h2⟩ | ⟨h1c, h2⟩ | ⟨h1c, h2⟩ |
        ⟨h1c, h2⟩ <;>
        cases h1c <;> cases h2 <;> cases hkind

/-- The WRC execution at relaxed orders satisfies the RC11-shaped consistency of machine B at
    the empty write order. -/
theorem wrcEx_consistent : Rc11ConsistentB wrcEx (fun _ _ => False) :=
  ⟨wrcEx_wellFormed, wrcEx_readsFromReal, wrcEx_sourcesWrite, wrcEx_coWellFormed,
    wrcEx_kohaerent, wrcEx_atom, wrcEx_psc_acyclic, wrcEx_ohneLB⟩

/-- But the WRC execution is not TSO-consistent: reads-from (0→1, 2→3), program order (1→2,
    3→4, neither write-to-read) and the initial reads-before edge (4→0) close a TSO cycle. -/
theorem wrcEx_not_tso : ¬ TsoConsistentB wrcEx (fun _ _ => False) := by
  rintro ⟨_, hacyc⟩
  apply hacyc 0
  apply Reach.trans (b := 1)
  · exact Reach.step (Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl⟩))
  · apply Reach.trans (b := 2)
    · exact Reach.step (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by
        rintro ⟨⟨h1, e1, a1, d1, hev, hkind⟩, -⟩
        rcases wrcEx_event_cases hev with ⟨h1c, h2⟩ | ⟨h1c, h2⟩ | ⟨h1c, h2⟩ | ⟨h1c, h2⟩ |
          ⟨h1c, h2⟩ <;>
          cases h1c <;> cases h2 <;> cases hkind with
        | inl h => cases h
        | inr h => cases h⟩)
    · apply Reach.trans (b := 3)
      · exact Reach.step (Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl⟩))
      · apply Reach.trans (b := 4)
        · exact Reach.step (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by
            rintro ⟨⟨h1, e1, a1, d1, hev, hkind⟩, -⟩
            rcases wrcEx_event_cases hev with ⟨h1c, h2⟩ | ⟨h1c, h2⟩ | ⟨h1c, h2⟩ | ⟨h1c, h2⟩ |
              ⟨h1c, h2⟩ <;>
              cases h1c <;> cases h2 <;> cases hkind with
            | inl h => cases h
            | inr h => cases h⟩)
        · refine Reach.step (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩))))
          · exact ⟨_, _, _, _, rfl, Or.inl rfl, rfl⟩
          · exact ⟨_, _, _, _, rfl, Or.inl rfl⟩
          · exact ⟨0, ⟨_, _, _, _, rfl, rfl⟩, ⟨_, _, _, _, rfl, rfl⟩⟩
          · decide

/-- The relaxed store-buffering execution is AArch64-consistent in this fragment. -/
theorem sbEx_arm : ArmConsistentB sbEx (fun _ _ => False) :=
  sbEx_consistent

/-- The relaxed store-buffering execution is RISC-V-consistent in this fragment. -/
theorem sbEx_riscv : RiscVConsistentB sbEx (fun _ _ => False) :=
  sbEx_consistent

/-- The relaxed message-passing execution is AArch64-consistent in this fragment. -/
theorem mpEx_arm : ArmConsistentB mpEx (fun _ _ => False) :=
  mpEx_consistent

/-- The relaxed message-passing execution is RISC-V-consistent in this fragment. -/
theorem mpEx_riscv : RiscVConsistentB mpEx (fun _ _ => False) :=
  mpEx_consistent

/-- The WRC execution is AArch64-consistent in this fragment (non-multi-copy-atomic, as
    Armv8 allows) — and, not TSO-consistent (`wrcEx_not_tso`). -/
theorem wrcEx_arm : ArmConsistentB wrcEx (fun _ _ => False) :=
  wrcEx_consistent

/-- The WRC execution is RISC-V-consistent in this fragment. -/
theorem wrcEx_riscv : RiscVConsistentB wrcEx (fun _ _ => False) :=
  wrcEx_consistent

end Gabbro.Core.Ref
