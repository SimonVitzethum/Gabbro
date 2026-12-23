module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACurrent
public import Core.Trusted.Proofs.Axiomatic.Extra.Defs

/-
  Currency, continued: the remaining single-run guarantees of the stale-answer run and
  the independence statement. Imports the run and its happens-before infrastructure.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

theorem runCurrent_racefree : RaceFree runCurrent := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hne _ _ _
  rcases runCurrent_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · cases heq
    rcases runCurrent_event j _ hj with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ |
      ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩
    · cases heq2
    · cases heq2
    · cases heq2
    · cases heq2
    · cases heq2
      exact False.elim (hne rfl)
  · intro i j h e a d l w hh ee _ hdrain _ _ _
    rcases runCurrent_event j _ hdrain with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i j l w hh ee h e a d hdrain _ _ _
    rcases runCurrent_event i _ hdrain with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i j h e a d h' e' v w hi hj _ _ _
    rcases runCurrent_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    all_goals cases heq
    rcases runCurrent_event j _ hj with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i j h' e' v w h e a d hi _ _ _ _
    rcases runCurrent_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_noleak : NoLeak runCurrent := by
  refine noLeak_of_held ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c h shp hev hholds
    rcases runCurrent_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c l r shp hev
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · rcases runCurrent_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runCurrent_event a _ ha with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2
    · rcases runCurrent_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runCurrent_event w _ hw with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2
  · intro i c d h shp hev hholds
    rcases runCurrent_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c d l r shp hev
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · rcases runCurrent_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runCurrent_event a _ ha with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2
    · rcases runCurrent_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runCurrent_event w _ hw with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2
  · intro i c₀ c hsx l r shp hev
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · rcases runCurrent_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runCurrent_event a _ ha with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2
    · rcases runCurrent_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runCurrent_event w _ hw with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2

theorem runCurrent_confined : Confined runCurrent := by
  intro i c d h a shp hgr
  rcases runCurrent_event i _ hgr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_lockdiscipline : LockDiscipline runCurrent := by
  refine ⟨?_, ?_⟩
  · intro i c l rank hacq
    rcases runCurrent_event i _ hacq with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c l hrel
    rcases runCurrent_event i _ hrel with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_askprovenance : AskProvenance runCurrent := by
  intro i e a c m hev hcite hrecv
  have hai : Hb runCurrent a i := by
    rcases runCurrent_event i _ hev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hcite
    exact Hb.trans runCurrent_hb23 runCurrent_hb34
  have hnc : ∀ a b, ¬ runCurrent.CrashBetween a b := by
    rintro a b ⟨k, hk, _⟩
    rcases hk with hk | hk <;>
      rcases runCurrent_event k _ hk with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
        ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  have hctx : e.ctx = 0 := by
    rcases runCurrent_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rfl
  rcases runCurrent_event a _ hrecv with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · cases heq
  · cases heq
  · cases heq
    exact ⟨hctx, hai, 1, rfl, runCurrent_hb12, hnc _ _, hnc _ _⟩
  · cases heq
    exact ⟨hctx, hai, 1, rfl, runCurrent_hb13, hnc _ _, hnc _ _⟩
  · cases heq

theorem runCurrent_consttime : ConstTime runCurrent (some 0) := by
  intro i c a b dur fa fb told n hct hn
  cases hn
  rcases runCurrent_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_nodownflow : NoDownFlow runCurrent (fun ch => ch) := by
  intro i c m ch r a hs
  rcases runCurrent_event i _ hs with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_cryptohygiene : CryptoHygiene runCurrent := by
  refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
  · intro i h e a d hacc n size owner label purpose hcr
    rcases runCurrent_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
      have ha0 := runCurrent_allocAt n 0 size 0 owner label CellKind.key purpose hcr
      obtain ⟨rfl, hb0, hg0⟩ := ha0
      have eA0 : runCurrent.event 0 =
          some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => some (0, 1)) 0) := rfl
      rcases hcr with ⟨c, dur, _, _, hev⟩ | ⟨c, dur, _, _, _, hev⟩ <;> rw [eA0] at hev <;>
        cases hev
  · intro i c key nonce purpose algo d nf hcr
    rcases runCurrent_event i _ hcr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key dest hwr
    rcases runCurrent_event i _ hwr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c a b dur fa fb told hct
    constructor <;> intro n size owner label purpose hc
    · rcases runCurrent_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
        ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
    · rcases runCurrent_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
        ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key dest hi
    rcases runCurrent_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

  · intro i hi
    rcases runCurrent_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

  · intro i hi
    rcases runCurrent_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_erasure : Erasure runCurrent (fun _ => false) := by
  refine ⟨fun i c d' shp hsw => ?_, fun i c d' shp hsw => ?_, fun i h hend => ?_, fun i h hend => ?_⟩
  · rcases runCurrent_event i _ hsw with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases runCurrent_event i _ hsw with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩
    all_goals
      rcases runCurrent_event i _ he with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
        ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩
    all_goals
      rcases runCurrent_event i _ he with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
        ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_budgetsmet : BudgetsMet runCurrent (fun _ => none) := by
  intro d b hb
  change (none : Option Nat) = some b at hb
  cases hb

/-- Currency is independent: some run breaks it and satisfies all other guarantees. -/
theorem current_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 5 → (GuaranteeList runCurrent (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) (fun _ => false) true)[j]!) ∧
    ¬ (GuaranteeList runCurrent (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) (fun _ => false) true)[5]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj22 : j < 19 := hj
    have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show runCurrent.WellFormed
      exact runCurrent_wf
    · show Spatial runCurrent
      exact runCurrent_spatial
    · show Temporal runCurrent
      exact runCurrent_temporal
    · show Disjoint runCurrent
      exact runCurrent_disjoint
    · show RaceFree runCurrent
      exact runCurrent_racefree
    · show NoLeak runCurrent
      exact runCurrent_noleak
    · show Confined runCurrent
      exact runCurrent_confined
    · show LockDiscipline runCurrent
      exact runCurrent_lockdiscipline
    · show AskProvenance runCurrent
      exact runCurrent_askprovenance
    · show ConstTime runCurrent (some 0)
      exact runCurrent_consttime
    · show NoDownFlow runCurrent (fun ch => ch)
      exact runCurrent_nodownflow
    · show CryptoHygiene runCurrent
      exact runCurrent_cryptohygiene
    · show Erasure runCurrent (fun _ => false)
      exact runCurrent_erasure
    · show BudgetsMet runCurrent (fun _ => none)
      exact runCurrent_budgetsmet
    · show Required runCurrent
      exact required_ofList _ _ rfl
    · show CrashConsistent runCurrent (fun _ => true) true
      exact crash_ofList _ _ rfl
    · show LockExclusive runCurrent
      exact exclusive_ofList _ _ rfl
    · show ReadsFromReal runCurrent; exact readsFromReal_ofList _ _ rfl
  · show ¬ Current runCurrent
    exact runCurrent_not_current

theorem current_independent :
    ∃ (x : Execution) (d : Option Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) → Bool)
      (outside : Gabbro.Core.Ref.Ctx → Bool),
      (∀ j, j < guaranteeCount → j ≠ 5 → (GuaranteeList x (fun ch => ch) d budget recover outside true)[j]!) ∧
      ¬ (GuaranteeList x (fun ch => ch) d budget recover outside true)[5]! :=
  ⟨runCurrent, some 0, fun _ => none, fun _ => true, fun _ => false, current_independent_core⟩

end Gabbro.Core.Axiomatic
