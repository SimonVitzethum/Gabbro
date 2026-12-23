module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBEraseBase
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon
import Init.Omega
import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.Axiomatic.Extra.Defs
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBEraseA

/-
  Independence of guarantee 14 of machine B (`NonVacuous.GuaranteeList`): erasure. The witness
  allocates a secret cell, writes it and switches domain without erasing it; the write is spatially and
  temporally safe.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The erasure run has no pending effects, leaks or grants. -/
theorem xErase_noEffectLeak : Current xErase ∧ NoLeak xErase ∧ Confined xErase := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
      · cases heq
      · rw [Ev.access.injEq] at heq
        cases heq.2.2.1
      · cases heq
      · cases heq
    · intro i c m ch r a hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h a shp hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine noLeak_of_held ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h shp hi hh
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xErase_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        have hc := xErase_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h shp hi hh
      have hc := xErase_cases i _ hi
      rcases hc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
        have hord : ∀ f, xErase.Ends f h.base h.gen → f < 3 → Hb xErase f 3 := by
          intro f hf _
          rcases hf with ⟨c', h', d, shp', hev, -, -⟩ | ⟨c', h', shp', hev, -, -⟩ |
            ⟨c', h', shp', hev, -, -⟩
          · rcases xErase_cases f _ hev with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩
            · cases he2
            · cases he2
            · exact Hb.po xErase_po23
            · cases he2
          · rcases xErase_cases f _ hev with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
              cases he2
          · rcases xErase_cases f _ hev with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
              cases he2
        refine ⟨hord, fun _ => ?_⟩
        obtain ⟨s, -, hg, -⟩ := hh
        rcases hg with ⟨size, owner, label, kind, purpose, dur, ly, shp, hev, -⟩ |
          ⟨size, owner, label, kind, purpose, dur, ly, shp, _, hev, -⟩ |
          ⟨d', a', _, hev⟩ | ⟨d', _, hev⟩ | ⟨h0, _, hev, -, -⟩ | ⟨c', hs, _shp, hev, -, -⟩
        · rcases xErase_cases s _ hev with ⟨rfl, he2⟩ | ⟨-, he2⟩ | ⟨-, he2⟩ | ⟨-, he2⟩
          · have hb0 : h.base = 0 ∧ h.gen = 0 := by
              simp only [Ev.alloc.injEq] at he2
              exact ⟨he2.2.1, he2.2.2.2.1⟩
            refine ⟨2, Or.inl ⟨0, hE, 0, 0, rfl, hb0.1.symm, hb0.2.symm, ?_⟩, Hb.po xErase_po23⟩
            rintro ⟨r, _, _, _, _, hr, _⟩
            rcases xErase_cases r _ hr with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
          · cases he2
          · cases he2
          · cases he2
        · rcases xErase_cases s _ hev with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
        · rcases xErase_cases s _ hev with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
        · rcases xErase_cases s _ hev with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
        · rcases xErase_cases s _ hev with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
        · rcases xErase_cases s _ hev with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xErase_cases a _ ha with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        rcases xErase_cases w _ hw with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c₀ c hsx l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xErase_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        have hc := xErase_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a shp hi
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
/-- The erasure run keeps locks, provenance, time and flows. -/
theorem xErase_controlFlow : LockDiscipline xErase ∧ AskProvenance xErase ∧ ConstTime xErase (some 0) ∧
    NoDownFlow xErase (fun ch => ch) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro i c l rank hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro _ _ i c m _ _ hi
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur _ _ _ _ hi
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The erasure run keeps hygiene and budgets. -/
theorem xErase_rest : CryptoHygiene xErase ∧ BudgetsMet xErase (fun _ => some 8) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
    · intro i h e a d hi n size owner label purpose hc
      rcases hc with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
        have hcases := xErase_cases n _ heq <;> rcases hcases with ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
      · simp only [Ev.alloc.injEq, reduceCtorEq, false_and, and_false] at heq2
      · cases heq2
      · cases heq2
      · cases heq2
      · simp only [Ev.alloc.injEq, reduceCtorEq, false_and, and_false] at heq2
      · cases heq2
      · cases heq2
      · cases heq2
    · intro i c key nonce purpose algo d nf hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c a b dur fa fb told hct
      constructor <;> intro n size owner label purpose hc
      · have hc := xErase_cases i _ hct
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · have hc := xErase_cases i _ hct
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact ofList_budgetsMet _ 0 8
      (by intro e he
          rcases xErase_mem_cases he with rfl | rfl | rfl | rfl <;> exact le_rfl)
      (by show (0:ℕ) ≤ 8; omega)


/-- The erasure run violates erasure: the secret cell was written after its creation and never erased. -/
theorem xErase_viol : ¬ Erasure xErase (fun _ => false) := by
  intro h
  have hno : ∀ s d' shp, xErase.po s 3 → xErase.event s ≠ some (.switchDomain 0 d' shp) := by
    intro s d' shp hs heq
    have hlt := xErase_hb _ _ (Hb.po hs)
    rcases xErase_cases s _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨hs2, _⟩
    · cases heq2
    · cases heq2
    · cases heq2
    · exact absurd hs2 (Nat.ne_of_lt hlt)
  have hnosp : ∀ s c0 d', xErase.event s = some (.spawn c0 0 d') → ¬ Hb xErase s 3 := by
    intro s c0 d' hs _
    rcases xErase_cases s _ hs with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  have hdom : xErase.DomainAt 0 3 0 :=
    Or.inr ⟨fun s d' shp hpo hev => absurd hev (hno s d' shp hpo), Or.inr ⟨hnosp, rfl⟩⟩
  have hdom1 : xErase.DomainAt 0 1 0 :=
    Or.inr ⟨fun s d' shp hpo hev => (by
      have hlt := xErase_hb _ _ (Hb.po hpo)
      rcases xErase_cases s _ hev with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨hs2, _⟩
      · cases heq
      · cases heq
      · cases heq
      · omega), Or.inr ⟨fun s c0 d' hs _ => (by
      rcases xErase_cases s _ hs with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq), rfl⟩⟩
  have hnocr : ∀ k, 1 < k → k < 3 → xErase.event k ≠ some .crash ∧ xErase.event k ≠ some .crashWarm := by
    refine fun k _ _ => ⟨fun hk => ?_, fun hk => ?_⟩ <;>
      rcases xErase_cases k _ hk with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  rcases h.1 3 0 5 0 rfl 0 hdom 1 hE eWrE none 0 rfl rfl (by show (0 : Nat) < 1; omega) (Or.inl ⟨hdom1, hnocr⟩)
    (by omega) (not_stays_of_no_spawn (fun s c₀ c d hs => by
      rcases xErase_cases s _ hs with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq) _ _ _)
    (fun ⟨_, _, _, _, _, _, _, _, _, _, hd, _⟩ => by cases hd)
    with ⟨z, hzdisj⟩ | ⟨hcr, _⟩
  · rcases hzdisj with ⟨⟨c, h, hev, -, -⟩, -⟩ | ⟨hz1, h1z, hz2⟩
    · rcases xErase_cases z _ hev with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · have hz2' : z = 2 := by omega
      subst hz2'
      rcases hz1 with ⟨_, _, _, _, _, _, _, _, _, _, _, hev, -, -, -⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, hev, -, -, -⟩ | ⟨_, hev, -⟩
      · rcases xErase_cases 2 _ hev with ⟨hidx, -⟩ | ⟨hidx, -⟩ | ⟨-, heq⟩ | ⟨hidx, -⟩
        · exact absurd hidx (by decide)
        · exact absurd hidx (by decide)
        · cases heq
        · exact absurd hidx (by decide)
      · rcases xErase_cases 2 _ hev with ⟨hidx, -⟩ | ⟨hidx, -⟩ | ⟨-, heq⟩ | ⟨hidx, -⟩
        · exact absurd hidx (by decide)
        · exact absurd hidx (by decide)
        · cases heq
        · exact absurd hidx (by decide)
      · rcases xErase_cases 2 _ hev with ⟨hidx, -⟩ | ⟨hidx, -⟩ | ⟨-, heq⟩ | ⟨hidx, -⟩
        · exact absurd hidx (by decide)
        · exact absurd hidx (by decide)
        · cases heq
        · exact absurd hidx (by decide)
  · exact noCrashBetween_ofList rfl hcr

/-- The erasure run also violates erasure at the free: the secret cell is written at index `1` and
    freed at index `2` with no erasing step between. -/
theorem xErase_free_viol : ¬ Erasure xErase (fun _ => false) := by
  intro h
  rcases h.2.2.1 2 hE (Or.inl ⟨0, 0, 0, rfl⟩) 1 hE eWrE none 0 rfl rfl
    (by show (0 : Nat) < 1; omega) rfl rfl (by omega) with ⟨z, hzdisj⟩ | ⟨hcr, _⟩
  · rcases hzdisj with ⟨⟨c, hh, hev, -⟩, -, -⟩ | ⟨-, hwz, hzi⟩
    · rcases xErase_cases z _ hev with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · omega
  · exact noCrashBetween_ofList rfl hcr

/-- Machine B erasure at a free is refutable with the writing access and the free named: no
    erasing step lies between them. -/
theorem ErasureB_free_refutable :
    ∃ x : Execution, ¬ Erasure x (fun _ => false) ∧
      ∃ w i h e a dur c d shp, x.event w = some (.access h e a dur) ∧ e.kind.writes = true ∧
        0 < e.label ∧ x.event i = some (.free c h d shp) ∧ w < i ∧
        ∀ z, w < z → z < i → ∀ c' hh, x.event z ≠ some (.erase c' hh) := by
  refine ⟨xErase, xErase_free_viol, 1, 2, hE, eWrE, none, 0, 0, 0, 0, rfl, rfl,
    (by show (0 : Nat) < 1; omega), rfl, by omega, ?_⟩
  intro z hz1 hz2
  exact (by omega : False).elim

/-- Erasure is independent: the erasure run satisfies every other guarantee. -/
theorem erasure_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 13 →
      (GuaranteeList xErase (fun ch => ch) (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false) true)[j]!) ∧
    ¬ (GuaranteeList xErase (fun ch => ch) (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false) true)[13]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj' : j < 19 := hj
    interval_cases j
    · show xErase.WellFormed; exact xErase_wf
    · show Spatial xErase; exact xErase_spatial
    · show Temporal xErase; exact xErase_temporal
    · show Disjoint xErase; exact xErase_disjointRace.1
    · show RaceFree xErase; exact xErase_disjointRace.2
    · show Current xErase; exact xErase_noEffectLeak.1
    · show NoLeak xErase; exact xErase_noEffectLeak.2.1
    · show Confined xErase; exact xErase_noEffectLeak.2.2
    · show LockDiscipline xErase; exact xErase_controlFlow.1
    · show AskProvenance xErase; exact xErase_controlFlow.2.1
    · show ConstTime xErase (some 0); exact xErase_controlFlow.2.2.1
    · show NoDownFlow xErase (fun ch => ch); exact xErase_controlFlow.2.2.2
    · show CryptoHygiene xErase; exact xErase_rest.1
    · exact (hne rfl).elim
    · show BudgetsMet xErase (fun _ => some 8); exact xErase_rest.2
    · show Required xErase; exact required_ofList _ _ rfl
    · show CrashConsistent xErase (fun _ => true) true; exact crash_ofList _ _ rfl
    · show LockExclusive xErase; exact exclusive_ofList _ _ rfl
    · show ReadsFromReal xErase; exact readsFromReal_ofList _ _ rfl
  · show ¬ Erasure xErase (fun _ => false); exact xErase_viol

theorem erasure_independent : ∃ x d budget recover outside,
    (∀ j, j < guaranteeCount → j ≠ 13 → (GuaranteeList x (fun ch => ch) d budget recover outside true)[j]!) ∧
    ¬ (GuaranteeList x (fun ch => ch) d budget recover outside true)[13]! :=
  ⟨xErase, some 0, fun _ => some 8, fun _ => true, fun _ => false, erasure_independent_core⟩

end Gabbro.Core.Axiomatic
