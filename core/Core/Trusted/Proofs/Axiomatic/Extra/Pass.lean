module

public import Core.Trusted.Proofs.Axiomatic.Extra.Assemble
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursShare
public import Core.Trusted.Proofs.Axiomatic.Extra.CrashChecks
import Init.Omega
import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.Axiomatic.Extra.New.PreemptSilent
public import Core.Trusted.Proofs.Axiomatic.Extra.PassCore
public import Core.Trusted.Proofs.Memory.Order.Forward

/- Two legs of B beyond the nineteen guarantees, each broken by a run that creates one cell and passes it on, keeping every other leg: a share by a context that does
   not hold the handle, and a grant of a cell of label one to an outside party of clearance zero. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The run for hygiene independence. -/
def xGr : Execution := Execution.ofList evsGr (fun _ => 0)

/-- Every event of the grant run is one of its two list entries. -/
theorem xGr_cases : ∀ i (e : Ev), xGr.event i = some e →
    (i = 0 ∧ e = .alloc 0 0 1 0 0 1 .data 0 0 (fun _ => some (0, 1)) 0) ∨ (i = 1 ∧ e = .grant 0 3 hGr none 0) := by
  intro i e h
  have h' : ([.alloc 0 0 1 0 0 1 .data 0 0 (fun _ => some (0, 1)) 0, .grant 0 3 hGr none 0] : List Ev)[i]? = some e := h
  have hlt : i < 2 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inl ⟨rfl, h'.symm⟩
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h'
    exact Or.inr ⟨rfl, h'.symm⟩

/-- Membership in the share list is one of the two entries. -/
theorem xGr_mem_cases : ∀ {e : Ev}, e ∈ evsGr →
    e = .alloc 0 0 1 0 0 1 .data 0 0 (fun _ => some (0, 1)) 0 ∨ e = .grant 0 3 hGr none 0 := by
  intro e he
  simp only [evsGr, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the grant run lies in its list. -/
theorem xGr_mem_of {l : Nat} {e : Ev} (h : xGr.event l = some e) : e ∈ evsGr :=
  List.mem_of_getElem? h

/-- The grant run has no synchronisation. -/
theorem xGr_noSw : ∀ i j, ¬ Sw xGr i j := by
  intro i j h
  have hb : ∀ k e, xGr.event k = some e → k < 2 := fun k e hk => by
    rcases xGr_cases k e hk with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  rcases h with ⟨_, _, _, _, _, _, _, _, hi, _⟩ | ⟨hlt, hh⟩ | ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, hi, _⟩ |
    ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, hj, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hp, -⟩ | ⟨_, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, hi, _, _, _⟩
        | hth
  · rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases hh with ⟨_, _, _, _, hi, hj, _⟩ | ⟨_, _, _, _, _, _, hi, hj, _⟩ | ⟨⟨_, hi⟩, hj⟩ |
      ⟨_, _, _, _, _, hi, hj, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, hi, hj, _⟩ |
      ⟨hi, _, hj⟩ | ⟨_, _, _, hi, hj⟩
    all_goals first
      | (rcases xGr_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq; done)
      | (rcases xGr_cases _ _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq; done)
      | (have hle := hb _ _ hj
         rcases xGr_cases _ _ hi with ⟨_, heq⟩ | ⟨h1, _⟩
         · cases heq
         · omega)
      | (rcases hi with hi | hi <;> rcases xGr_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> simp only [reduceCtorEq] at heq)
      | (rcases hj with hj | hj <;> rcases xGr_cases _ _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ <;> simp only [reduceCtorEq] at heq)
  · rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xGr_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xGr_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xGr_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xGr_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xGr_cases j _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xGr_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xGr_cases i _ hp.1 with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine noThrough (fun k e hk => ?_) _ _ hth
    rcases xGr_cases k e hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- Happens-before of the grant run goes forward. -/
theorem xGr_hb : ∀ a b, Hb xGr a b → a < b := ofList_hb_lt xGr_noSw

/-- The grant run is well formed. -/
theorem xGr_wf : xGr.WellFormed := ofList_wellFormed _ _ xGr_noSw

/-- Program order of the grant run links allocation to the read. -/
theorem xGr_po01 : xGr.po 0 1 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- The grant run ends no cell and loses no handle. -/
theorem xGr_noEnds : ∀ f base gen, ¬ xGr.Ends f base gen := by
  intro f base gen hE
  simp only [Execution.Ends] at hE
  rcases hE with ⟨c, h, d, _, heq, _, _⟩ | ⟨c, h, _shp, heq, _, _⟩ | ⟨c, h, _shp, heq, _, _⟩ <;>
    rcases xGr_mem_cases (xGr_mem_of heq) with h | h <;> cases h

/-- The grant run is spatially safe: it has no access. -/
theorem xGr_spatial : Spatial xGr := by
  refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
  intro i h e a d hi
  rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i h e hi
    rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The grant run is temporally safe: it uses no handle, ends no cell and creates one. -/
theorem xGr_temporal : Temporal xGr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i ev c h hi hu
    rcases xGr_cases i _ hi with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (hu : False).elim
    · exact (hu : False).elim
  · intro i c key dest hev
    rcases xGr_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases xGr_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf _
    exact (xGr_noEnds f base gen hf).elim
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    rcases hca with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases hcb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩
    all_goals
      have ha0 : a = 0 := by
        rcases xGr_cases a _ heq with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
      have hb0 : b = 0 := by
        rcases xGr_cases b _ heq' with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
      exact ha0.trans hb0.symm

  · intro i l w h e hi _
    rcases xGr_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i l hi
    rcases xGr_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v hi
    rcases xGr_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v w hi _
    rcases xGr_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

/-- The grant run is disjoint and race free. -/

theorem xGr_disjointRace : Disjoint xGr ∧ RaceFree xGr := by
  have hsize : ∀ a b s g o l k p, xGr.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases xGr_cases a _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩
    · cases heq2
      exact ⟨by omega, by omega⟩
    · cases heq2
    · cases heq2
    · cases heq2
  refine ⟨?_, ?_⟩
  · refine ⟨hsize, ?_⟩
    intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases hb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩
    all_goals
      have ha0 : a = 0 := by
        rcases xGr_cases a _ heq with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
      have hb0 : b = 0 := by
        rcases xGr_cases b _ heq' with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
      exact absurd (ha0.trans hb0.symm) hne
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi
    rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d l w hh ee _ hdrain _ _ _
      rcases xGr_cases j _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j l w hh ee h e a d hdrain _ _ _
      rcases xGr_cases i _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d h' e' v w hi _ _ _ _
      rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h' e' v w h e a d hi _ _ _ _
      rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The grant run has no pending effects, leaks or grants. -/
theorem xGr_noEffectLeak : Current xGr ∧ NoLeak xGr ∧ Confined xGr := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c m ch r a hi
      rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h a shp hi
      rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h shp hi hh
      rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h shp hi hh
      rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c₀ c hsx l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a shp hi
    rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
      refine ⟨⟨0, Hb.po xGr_po01, Or.inl ⟨1, 0, 1, .data, 0, 0, _, _, rfl, rfl⟩, fun l h1 h2 _ => ?_⟩,
        ⟨0, 1, 0, 1, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, Hb.po xGr_po01, noCrashBetween_ofList rfl, fun f hf => (xGr_noEnds f 0 0 hf).elim⟩⟩
      have := xGr_hb _ _ h1
      have := xGr_hb _ _ h2
      omega
/-- The grant run keeps locks, provenance, time and flows. -/
theorem xGr_controlFlow :
    LockDiscipline xGr ∧ AskProvenance xGr ∧ ConstTime xGr (some 0) ∧ NoDownFlow xGr (fun ch => ch) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro i c l rank hi
      rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l hi
      rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro _ _ i c m _ _ hi
    rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur _ _ _ _ hi
    rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The grant run keeps cryptographic hygiene, secrets and budgets. -/
theorem xGr_rest : CryptoHygiene xGr ∧ (∀ o : Gabbro.Core.Ref.Ctx → Bool, Erasure xGr o) ∧ BudgetsMet xGr (fun _ => some 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩, ?_, ?_⟩
  · intro i h e a d hi
    rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c key nonce purpose algo d nf hi
    rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c key dest hi
    rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur fa fb told hct
    constructor <;> intro n size owner label purpose hc
    · rcases xGr_cases i _ hct with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xGr_cases i _ hct with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c key dest hi
    rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i hi
    rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i hi
    rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro o
    refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_, fun i h hend => ?_, fun i h hend => ?_⟩
    · rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xGr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        rcases xGr_cases i _ he with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        rcases xGr_cases i _ he with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact ofList_budgetsMet _ 0 0
      (by intro e he
          rcases xGr_mem_cases he with rfl | rfl <;> exact le_rfl)
      (by show (0:ℕ) ≤ 0; omega)

theorem xGr_guarantees {o : Gabbro.Core.Ref.Ctx → Bool} : ∀ j, j < guaranteeCount →
    (GuaranteeList xGr (fun ch => ch) (some 0) (fun _ => some 0) (fun _ => true) o true)[j]! := by
  intro j hj
  have hj' : j < 19 := hj
  interval_cases j
  · exact xGr_wf
  · exact xGr_spatial
  · exact xGr_temporal
  · exact xGr_disjointRace.1
  · exact xGr_disjointRace.2
  · exact xGr_noEffectLeak.1
  · exact xGr_noEffectLeak.2.1
  · exact xGr_noEffectLeak.2.2
  · exact xGr_controlFlow.1
  · exact xGr_controlFlow.2.1
  · exact xGr_controlFlow.2.2.1
  · exact xGr_controlFlow.2.2.2
  · exact xGr_rest.1
  · exact xGr_rest.2.1 o
  · exact xGr_rest.2.2
  · exact required_ofList _ _ rfl
  · exact crash_ofList _ _ rfl
  · exact exclusive_ofList _ _ rfl
  · exact readsFromReal_ofList _ _ rfl

/-- A share by a context that does not hold the handle. -/
def PShareBad : BParams := BParams.neutral (some 0) (fun _ => some 0) (fun _ => true)

theorem extraShareBad : ∀ j, j < 20 → j + 19 ≠ 23 → (bExtraList xShB PShareBad).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_of rfl rfl _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ (Nat.le_of_ble_eq_true rfl) | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl rfl rfl rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact faithfulB_of rfl | exact joinEnded_of rfl
    | exact lockFifo_of rfl | exact preemptSilent_of_noPreempt xShB_wf rfl | exact (hne rfl).elim

theorem indepShareBad : (∀ j, j < bLegCount → j ≠ 23 → (bFullList xShB PShareBad).getD j True) ∧
    ¬ (bFullList xShB PShareBad).getD 23 True := by
  refine ⟨bFull_of (fun j hj _ => xShB_guarantees j hj) extraShareBad, fun h => ?_⟩
  have h' : SharesConfined xShB := h
  obtain ⟨⟨s, _, hg, _⟩, _⟩ := h' 1 1 0 hShB 0 rfl
  rcases hg with ⟨_, _, _, _, _, _, _, _, hes, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hes, _⟩ | ⟨_, _, _, hes⟩ | ⟨_, _, hes⟩ | ⟨_, _shp, hes, _⟩ | ⟨_, _, _shp, hes, _⟩ <;>
    rcases xShB_cases s _ hes with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- A grant of a cell of label one to an outside party of clearance zero. -/
def PGrant : BParams := { BParams.neutral (some 0) (fun _ => some 0) (fun _ => true) with outside := fun c => decide (c = 3), clearance := fun _ => 0 }

theorem extraGrant : ∀ j, j < 20 → j + 19 ≠ 22 → (bExtraList xGr PGrant).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_of rfl rfl _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ (Nat.le_of_ble_eq_true rfl) | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl rfl rfl rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact faithfulB_of rfl | exact joinEnded_of rfl
    | exact lockFifo_of rfl | exact preemptSilent_of_noPreempt xGr_wf rfl | exact (hne rfl).elim

theorem indepGrant : (∀ j, j < bLegCount → j ≠ 22 → (bFullList xGr PGrant).getD j True) ∧
    ¬ (bFullList xGr PGrant).getD 22 True := by
  refine ⟨bFull_of (fun j hj _ => xGr_guarantees j hj) extraGrant, fun h => ?_⟩
  have h' : OutsideCleared xGr PGrant.hw (fun c => decide (c = 3)) (fun _ => 0) := h
  have hl := ((h'.1 1 0 3 hGr (Or.inl ⟨none, 0, rfl⟩) rfl (Or.inl rfl)).2.1 1
    (Or.inl ⟨0, 1, 0, .data, 0, CellState.live, Nat.succ_pos 0, Or.inl ⟨0, 0, _, _, rfl⟩, rfl, (by decide)⟩)).1 rfl
  unfold Flows at hl
  change (1 : Nat) &&& 0 = 1 at hl
  simp only [Nat.and_zero] at hl
  exact absurd hl (by omega)

end Gabbro.Core.Axiomatic
