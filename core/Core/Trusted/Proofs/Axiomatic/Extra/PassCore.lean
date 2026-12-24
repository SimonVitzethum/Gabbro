module

public import Core.Trusted.Proofs.Axiomatic.Extra.Assemble
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursShare
public import Core.Trusted.Proofs.Axiomatic.Extra.CrashChecks
public import Core.Trusted.Proofs.Memory.Order.Forward
import Init.Omega
import Mathlib.Tactic.IntervalCases

/- Two legs of B beyond the nineteen guarantees, each broken by a run that creates one cell and passes it on, keeping every other leg: a share by a context that does
   not hold the handle, and a grant of a cell of label one to an outside party of clearance zero. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The handle used by the unheld share run. -/
def hShB : Handle := ⟨0, 0, true⟩


/-- The event list for hygiene independence: a key allocation, then a read of it. -/
def evsShB : List Ev := [.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0, .share 1 0 hShB 0]

/-- The run for hygiene independence. -/
def xShB : Execution := Execution.ofList evsShB (fun _ => 0)

/-- Every event of the unheld share run is one of its two list entries. -/
theorem xShB_cases : ∀ i (e : Ev), xShB.event i = some e →
    (i = 0 ∧ e = .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) ∨ (i = 1 ∧ e = .share 1 0 hShB 0) := by
  intro i e h
  have h' : ([.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0, .share 1 0 hShB 0] : List Ev)[i]? = some e := h
  have hlt : i < 2 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inl ⟨rfl, h'.symm⟩
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h'
    exact Or.inr ⟨rfl, h'.symm⟩

/-- Membership in the share list is one of the two entries. -/
theorem xShB_mem_cases : ∀ {e : Ev}, e ∈ evsShB →
    e = .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0 ∨ e = .share 1 0 hShB 0 := by
  intro e he
  simp only [evsShB, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the unheld share run lies in its list. -/
theorem xShB_mem_of {l : Nat} {e : Ev} (h : xShB.event l = some e) : e ∈ evsShB :=
  List.mem_of_getElem? h

/-- The unheld share run has no synchronisation. -/
theorem xShB_noSw : ∀ i j, ¬ Sw xShB i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', _shp, hi, hj⟩ |
    ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, c, _, _, _, _, _, hi, hj, _, _, _, _, _⟩ | ⟨_, _, _, hp, -⟩ | ⟨_, _, _, hi, _, _⟩ |
    ⟨_, _, _, _, _, _, hi, _, _, _⟩ | hth
  · have hc := xShB_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases h with ⟨hlt, ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, hi, _, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hs, hj2, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ | ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩⟩
    rotate_left 3
    · have hi1 := (xShB_cases i _ hs)
      have hj := xShB_cases j _ hj2
      rcases hi1 with ⟨hi0, he⟩ | ⟨hi1, he⟩ <;> rcases hj with ⟨hj0, _⟩ | ⟨hj1, _⟩ <;>
        first | omega | cases he
    all_goals
      first
        | (have hc := xShB_cases _ _ hi; rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
        | (rcases hi with hi | hi <;> (have hc := xShB_cases _ _ hi; rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq))
  · have hc := xShB_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xShB_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xShB_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xShB_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xShB_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xShB_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xShB_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xShB_cases j _ hj
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xShB_cases i _ hp.1
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xShB_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xShB_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine noThrough (fun k e hk => ?_) _ _ hth
    rcases xShB_cases k e hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- Happens-before of the unheld share run goes forward. -/
theorem xShB_hb : ∀ a b, Hb xShB a b → a < b := ofList_hb_lt xShB_noSw

/-- The unheld share run is well formed. -/
theorem xShB_wf : xShB.WellFormed := ofList_wellFormed _ _ xShB_noSw

/-- The unheld share run ends no cell and loses no handle. -/
theorem xShB_noEndsLoses : (∀ f base gen, ¬ xShB.Ends f base gen) ∧
    (∀ c h l, ¬ xShB.Loses c h l) := by
  constructor
  · intro f base gen hE
    simp only [Execution.Ends] at hE
    rcases hE with ⟨c, h, d, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
      rcases xShB_mem_cases (xShB_mem_of heq) with h | h <;> cases h
  · intro c h l hL
    simp only [Execution.Loses] at hL
    rcases hL with ⟨d, a, _, heq⟩ | ⟨d, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, heq, -, -⟩ | ⟨_, heq⟩ | heq | heq | heq | ⟨_, _, _, heq⟩ | ⟨d, _, heq⟩ <;>
      rcases xShB_mem_cases (xShB_mem_of heq) with h | h <;> cases h

/-- The unheld share run is spatially safe: it has no access. -/
theorem xShB_spatial : Spatial xShB := by
  refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
  intro i h e a d hi
  rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i h e hi
    rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The unheld share run is temporally safe: it uses no handle, ends no cell and creates one. -/
theorem xShB_temporal : Temporal xShB := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i ev c h hi hu
    rcases xShB_cases i _ hi with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (hu : False).elim
    · exact (hu : False).elim
  · intro i c key dest hev
    rcases xShB_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases xShB_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf _
    exact (xShB_noEndsLoses.1 f base gen hf).elim
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    rcases hca with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases hcb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩
    all_goals
      have ha0 : a = 0 := by
        rcases xShB_cases a _ heq with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
      have hb0 : b = 0 := by
        rcases xShB_cases b _ heq' with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
      exact ha0.trans hb0.symm

  · intro i l w h e hi _
    rcases xShB_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i l hi
    rcases xShB_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v hi
    rcases xShB_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v w hi _
    rcases xShB_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

/-- The unheld share run is disjoint and race free. -/

theorem xShB_disjointRace : Disjoint xShB ∧ RaceFree xShB := by
  have hsize : ∀ a b s g o l k p, xShB.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases xShB_cases a _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩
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
        rcases xShB_cases a _ heq with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
      have hb0 : b = 0 := by
        rcases xShB_cases b _ heq' with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
      exact absurd (ha0.trans hb0.symm) hne
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi
    rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d l w hh ee _ hdrain _ _ _
      rcases xShB_cases j _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j l w hh ee h e a d hdrain _ _ _
      rcases xShB_cases i _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d h' e' v w hi _ _ _ _
      rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h' e' v w h e a d hi _ _ _ _
      rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The unheld share run has no pending effects, leaks or grants. -/
theorem xShB_noEffectLeak : Current xShB ∧ NoLeak xShB ∧ Confined xShB := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c m ch r a hi
      rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h a shp hi
      rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h shp hi hh
      rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h shp hi hh
      rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c₀ c hsx l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a shp hi
    rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
/-- The unheld share run keeps locks, provenance, time and flows. -/
theorem xShB_controlFlow :
    LockDiscipline xShB ∧ AskProvenance xShB ∧ ConstTime xShB (some 0) ∧ NoDownFlow xShB (fun ch => ch) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro i c l rank hi
      rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l hi
      rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro _ _ i c m _ _ hi
    rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur _ _ _ _ hi
    rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The unheld share run keeps cryptographic hygiene, secrets and budgets. -/
theorem xShB_rest : CryptoHygiene xShB ∧ (∀ o : Gabbro.Core.Ref.Ctx → Bool, Erasure xShB o) ∧ BudgetsMet xShB (fun _ => some 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩, ?_, ?_⟩
  · intro i h e a d hi
    rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c key nonce purpose algo d nf hi
    rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c key dest hi
    rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur fa fb told hct
    constructor <;> intro n size owner label purpose hc
    · rcases xShB_cases i _ hct with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xShB_cases i _ hct with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c key dest hi
    rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i hi
    rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i hi
    rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro o
    refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_, fun i h hend => ?_, fun i h hend => ?_⟩
    · rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xShB_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        rcases xShB_cases i _ he with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        rcases xShB_cases i _ he with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact ofList_budgetsMet _ 0 0
      (by intro e he
          rcases xShB_mem_cases he with rfl | rfl <;> exact le_rfl)
      (by show (0:ℕ) ≤ 0; omega)

theorem xShB_guarantees {o : Gabbro.Core.Ref.Ctx → Bool} : ∀ j, j < guaranteeCount →
    (GuaranteeList xShB (fun ch => ch) (some 0) (fun _ => some 0) (fun _ => true) o true)[j]! := by
  intro j hj
  have hj' : j < 19 := hj
  interval_cases j
  · exact xShB_wf
  · exact xShB_spatial
  · exact xShB_temporal
  · exact xShB_disjointRace.1
  · exact xShB_disjointRace.2
  · exact xShB_noEffectLeak.1
  · exact xShB_noEffectLeak.2.1
  · exact xShB_noEffectLeak.2.2
  · exact xShB_controlFlow.1
  · exact xShB_controlFlow.2.1
  · exact xShB_controlFlow.2.2.1
  · exact xShB_controlFlow.2.2.2
  · exact xShB_rest.1
  · exact xShB_rest.2.1 o
  · exact xShB_rest.2.2
  · exact required_ofList _ _ rfl
  · exact crash_ofList _ _ rfl
  · exact exclusive_ofList _ _ rfl
  · exact readsFromReal_ofList _ _ rfl

/-- The handle used by the grant run. -/
def hGr : Handle := ⟨0, 0, true⟩


/-- The event list for hygiene independence: a key allocation, then a read of it. -/
def evsGr : List Ev := [.alloc 0 0 1 0 0 1 .data 0 0 (fun _ => some (0, 1)) 0, .grant 0 3 hGr none 0]

end Gabbro.Core.Axiomatic
