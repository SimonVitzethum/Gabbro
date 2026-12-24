module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepARaceFree
public import Core.Trusted.Proofs.Axiomatic.Extra.Defs

/-
  Race freedom, continued: the remaining single-run guarantees of the shared-cell run and
  the independence statement. Imports the run and its happens-before infrastructure.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref
theorem runRaceFree_not_racefree : ¬ RaceFree runRaceFree := by
  intro h
  have hne : (1 : Nat) ≠ 0 := by omega
  have hrace := h.1 3 4 ⟨0, 0, true⟩ ⟨1, .write, 5, .na, 0, none, 1, 0, 0, {}, none, none⟩ none 0
    ⟨0, 0, true⟩ ⟨0, .write, 5, .na, 0, none, 1, 0, 0, {}, none, none⟩ none 0 rfl rfl hne rfl
    (Or.inr rfl) rfl (Or.inl rfl)
  rcases hrace with hb | hb
  · exact runRaceFree_noHb34 hb
  · exact runRaceFree_noHb43 hb

theorem runRaceFree_current : Current runRaceFree := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc
    rcases runRaceFree_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
  · intro i c m ch r a hs
    rcases runRaceFree_event i _ hs with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c d h a shp hg
    rcases runRaceFree_event i _ hg with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq

theorem runRaceFree_noleak : NoLeak runRaceFree := by
  refine noLeak_of_held ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c h shp hev hholds
    rcases runRaceFree_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c l r shp hev
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · rcases runRaceFree_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runRaceFree_event a _ ha with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2
    · rcases runRaceFree_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runRaceFree_event w _ hw with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2
  · intro i c d h shp hev hholds
    rcases runRaceFree_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c d l r shp hev
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · rcases runRaceFree_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runRaceFree_event a _ ha with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2
    · rcases runRaceFree_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runRaceFree_event w _ hw with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2
  · intro i c₀ c hsx l r shp hev
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · rcases runRaceFree_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runRaceFree_event a _ ha with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2
    · rcases runRaceFree_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runRaceFree_event w _ hw with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2

theorem runRaceFree_confined : Confined runRaceFree := by
  intro i c d h a shp hgr
  rcases runRaceFree_event i _ hgr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_lockdiscipline : LockDiscipline runRaceFree := by
  refine ⟨?_, ?_⟩
  · intro i c l rank hacq
    rcases runRaceFree_event i _ hacq with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c l hrel
    rcases runRaceFree_event i _ hrel with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_askprovenance : AskProvenance runRaceFree := by
  intro _ _ i c m _ _ hrecv
  rcases runRaceFree_event i _ hrecv with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_consttime : ConstTime runRaceFree (some 0) := by
  intro i c a b dur fa fb told n hct hn
  cases hn
  rcases runRaceFree_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_nodownflow : NoDownFlow runRaceFree (fun ch => ch) := by
  intro i c m ch r a hs
  rcases runRaceFree_event i _ hs with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_cryptohygiene : CryptoHygiene runRaceFree := by
  refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
  · intro i h e a d hacc n size owner label purpose hcr
    rcases runRaceFree_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
      have ha0 := runRaceFree_allocAt n 0 size 0 owner label CellKind.key purpose hcr
      obtain ⟨rfl, hb0, hg0⟩ := ha0
      have eA0 : runRaceFree.event 0 =
          some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => some (0, 1)) 0) := rfl
      rcases hcr with ⟨c, dur, _, _, hev⟩ | ⟨c, dur, _, _, _, hev⟩ <;> rw [eA0] at hev <;>
        cases hev
    · cases heq
      have ha0 := runRaceFree_allocAt n 0 size 0 owner label CellKind.key purpose hcr
      obtain ⟨rfl, hb0, hg0⟩ := ha0
      have eA0 : runRaceFree.event 0 =
          some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => some (0, 1)) 0) := rfl
      rcases hcr with ⟨c, dur, _, _, hev⟩ | ⟨c, dur, _, _, _, hev⟩ <;> rw [eA0] at hev <;>
        cases hev
  · intro i c key nonce purpose algo d nf hcr
    rcases runRaceFree_event i _ hcr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key dest hwr
    rcases runRaceFree_event i _ hwr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c a b dur fa fb told hct
    constructor <;> intro n size owner label purpose hc
    · rcases runRaceFree_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
        ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
    · rcases runRaceFree_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
        ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key dest hi
    rcases runRaceFree_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

  · intro i hi
    rcases runRaceFree_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

  · intro i hi
    rcases runRaceFree_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_erasure : Erasure runRaceFree (fun _ => false) := by
  refine ⟨fun i c d' shp hsw => ?_, fun i c d' shp hsw => ?_, fun i h hend => ?_, fun i h hend => ?_⟩
  · rcases runRaceFree_event i _ hsw with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases runRaceFree_event i _ hsw with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩
    all_goals
      rcases runRaceFree_event i _ he with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
        ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩
    all_goals
      rcases runRaceFree_event i _ he with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
        ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_budgetsmet : BudgetsMet runRaceFree (fun _ => none) := by
  intro d b hb
  change (none : Option Nat) = some b at hb
  cases hb

/-- Race freedom is independent: some run breaks it and satisfies all other guarantees. -/
theorem racefree_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 4 → (GuaranteeList runRaceFree (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) (fun _ => false) true)[j]!) ∧
    ¬ (GuaranteeList runRaceFree (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) (fun _ => false) true)[4]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj22 : j < 19 := hj
    have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show runRaceFree.WellFormed
      exact runRaceFree_wf
    · show Spatial runRaceFree
      exact runRaceFree_spatial
    · show Temporal runRaceFree
      exact runRaceFree_temporal
    · show Disjoint runRaceFree
      exact runRaceFree_disjoint
    · show Current runRaceFree
      exact runRaceFree_current
    · show NoLeak runRaceFree
      exact runRaceFree_noleak
    · show Confined runRaceFree
      exact runRaceFree_confined
    · show LockDiscipline runRaceFree
      exact runRaceFree_lockdiscipline
    · show AskProvenance runRaceFree
      exact runRaceFree_askprovenance
    · show ConstTime runRaceFree (some 0)
      exact runRaceFree_consttime
    · show NoDownFlow runRaceFree (fun ch => ch)
      exact runRaceFree_nodownflow
    · show CryptoHygiene runRaceFree
      exact runRaceFree_cryptohygiene
    · show Erasure runRaceFree (fun _ => false)
      exact runRaceFree_erasure
    · show BudgetsMet runRaceFree (fun _ => none)
      exact runRaceFree_budgetsmet
    · show Required runRaceFree
      exact required_ofList _ _ rfl
    · show CrashConsistent runRaceFree (fun _ => true) true
      exact crash_ofList _ _ rfl
    · show LockExclusive runRaceFree
      exact exclusive_ofList _ _ rfl
    · show ReadsFromReal runRaceFree; exact readsFromReal_ofList _ _ rfl
  · show ¬ RaceFree runRaceFree
    exact runRaceFree_not_racefree

theorem racefree_independent :
    ∃ (x : Execution) (d : Option Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) → Bool)
      (outside : Gabbro.Core.Ref.Ctx → Bool),
      (∀ j, j < guaranteeCount → j ≠ 4 → (GuaranteeList x (fun ch => ch) d budget recover outside true)[j]!) ∧
      ¬ (GuaranteeList x (fun ch => ch) d budget recover outside true)[4]! :=
  ⟨runRaceFree, some 0, fun _ => none, fun _ => true, fun _ => false, racefree_independent_core⟩

end Gabbro.Core.Axiomatic
