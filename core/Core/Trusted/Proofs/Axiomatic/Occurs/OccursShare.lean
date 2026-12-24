module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
public import Core.Trusted.Proofs.Memory.Order.Forward
import Init.Omega
import Mathlib.Tactic.IntervalCases

/-
  A consistent run of machine B in which a handle is shared: context 0 creates a cell and shares its
  handle with context 1. It shows that the share event occurs in a run that satisfies every guarantee.
-/


@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The handle used by the share run. -/
def hSh : Handle := ⟨0, 0, true⟩


/-- The event list for hygiene independence: a key allocation, then a read of it. -/
def evsSh : List Ev := [.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0, .share 0 1 hSh 0]

/-- The run for hygiene independence. -/
def xShare : Execution := Execution.ofList evsSh (fun _ => 0)

/-- Every event of the share run is one of its two list entries. -/
theorem xShare_cases : ∀ i (e : Ev), xShare.event i = some e →
    (i = 0 ∧ e = .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) ∨ (i = 1 ∧ e = .share 0 1 hSh 0) := by
  intro i e h
  have h' : ([.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0, .share 0 1 hSh 0] : List Ev)[i]? = some e := h
  have hlt : i < 2 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inl ⟨rfl, h'.symm⟩
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h'
    exact Or.inr ⟨rfl, h'.symm⟩

/-- Membership in the share list is one of the two entries. -/
theorem xShare_mem_cases : ∀ {e : Ev}, e ∈ evsSh →
    e = .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0 ∨ e = .share 0 1 hSh 0 := by
  intro e he
  simp only [evsSh, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the share run lies in its list. -/
theorem xShare_mem_of {l : Nat} {e : Ev} (h : xShare.event l = some e) : e ∈ evsSh :=
  List.mem_of_getElem? h

/-- The share run has no synchronisation. -/
theorem xShare_noSw : ∀ i j, ¬ Sw xShare i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', _shp, hi, hj⟩ |
    ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, c, _, _, _, _, _, hi, _, _, _, _, _, hcne, -⟩ | ⟨_, _, _, hp, -⟩ | ⟨_, _, _, _, hj, _⟩ |
    ⟨_, _, _, _, _, _, hi, _, _, _⟩ | hth
  · have hc := xShare_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases h with ⟨hlt, ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, hi, _, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hs, hj2, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ | ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩⟩
    rotate_left 3
    · have hi1 := (xShare_cases i _ hs)
      have hj := xShare_cases j _ hj2
      rcases hi1 with ⟨hi0, he⟩ | ⟨hi1, he⟩ <;> rcases hj with ⟨hj0, _⟩ | ⟨hj1, _⟩ <;>
        first | omega | cases he
    all_goals
      first
        | (have hc := xShare_cases _ _ hi; rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
        | (rcases hi with hi | hi <;> (have hc := xShare_cases _ _ hi; rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq))
  · have hc := xShare_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xShare_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xShare_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xShare_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xShare_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xShare_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xShare_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xShare_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩
    · cases heq
    · simp only [Ev.share.injEq] at heq
      obtain ⟨rfl, -, -, -⟩ := heq
      exact hcne rfl
  · have hc := xShare_cases i _ hp.1
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xShare_cases j _ hj
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xShare_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine noThrough (fun k e hk => ?_) _ _ hth
    rcases xShare_cases k e hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- Happens-before of the share run goes forward. -/
theorem xShare_hb : ∀ a b, Hb xShare a b → a < b := ofList_hb_lt xShare_noSw

/-- The share run is well formed. -/
theorem xShare_wf : xShare.WellFormed := ofList_wellFormed _ _ xShare_noSw

/-- Program order of the share run links allocation to the read. -/
theorem xShare_po01 : xShare.po 0 1 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- The share run ends no cell and loses no handle. -/
theorem xShare_noEndsLoses : (∀ f base gen, ¬ xShare.Ends f base gen) ∧
    (∀ c h l, ¬ xShare.Loses c h l) := by
  constructor
  · intro f base gen hE
    simp only [Execution.Ends] at hE
    rcases hE with ⟨c, h, d, shp, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
      rcases xShare_mem_cases (xShare_mem_of heq) with h | h <;> cases h
  · intro c h l hL
    simp only [Execution.Loses] at hL
    rcases hL with ⟨d, a, _, heq⟩ | ⟨d, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, heq, -, -⟩ | ⟨_, heq⟩ | heq | heq | heq | ⟨_, _, _, heq⟩ | ⟨d, _, heq⟩ <;>
      rcases xShare_mem_cases (xShare_mem_of heq) with h | h <;> cases h

/-- The share run is spatially safe: it has no access. -/
theorem xShare_spatial : Spatial xShare := by
  refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
  intro i h e a d hi
  rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i h e hi
    rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The share run is temporally safe: it uses no handle, ends no cell and creates one. -/
theorem xShare_temporal : Temporal xShare := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i ev c h hi hu
    rcases xShare_cases i _ hi with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (hu : False).elim
    · exact (hu : False).elim
  · intro i c key dest hev
    rcases xShare_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases xShare_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf _
    exact (xShare_noEndsLoses.1 f base gen hf).elim
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    rcases hca with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases hcb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩
    all_goals
      have ha0 : a = 0 := by
        rcases xShare_cases a _ heq with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
      have hb0 : b = 0 := by
        rcases xShare_cases b _ heq' with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
      exact ha0.trans hb0.symm
  · intro i l w h e hi _
    rcases xShare_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i l hi
    rcases xShare_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v hi
    rcases xShare_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v w hi _
    rcases xShare_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

/-- The share run is disjoint and race free. -/
theorem xShare_disjointRace : Disjoint xShare ∧ RaceFree xShare := by
  have hsize : ∀ a b s g o l k p, xShare.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases xShare_cases a _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩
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
        rcases xShare_cases a _ heq with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
      have hb0 : b = 0 := by
        rcases xShare_cases b _ heq' with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
      exact absurd (ha0.trans hb0.symm) hne
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi
    rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d l w hh ee _ hdrain _ _ _
      rcases xShare_cases j _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j l w hh ee h e a d hdrain _ _ _
      rcases xShare_cases i _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d h' e' v w hi hdrain _ _ _
      rcases xShare_cases j _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h' e' v w h e a d hdrain _ _ _
      rcases xShare_cases i _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The share run has no pending effects, leaks or grants. -/
theorem xShare_noEffectLeak : Current xShare ∧ NoLeak xShare ∧ Confined xShare := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c m ch r a hi
      rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h a shp hi
      rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h shp hi hh
      rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h shp hi hh
      rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c₀ c hsx l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a shp hi
    rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
/-- The share run keeps locks, provenance, time and flows. -/
theorem xShare_controlFlow :
    LockDiscipline xShare ∧ AskProvenance xShare ∧ ConstTime xShare (some 0) ∧ NoDownFlow xShare (fun ch => ch) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro i c l rank hi
      rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l hi
      rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro _ _ i c m _ _ hi
    rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur _ _ _ _ hi
    rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The share run keeps cryptographic hygiene, secrets and budgets. -/
theorem xShare_rest : CryptoHygiene xShare ∧ Erasure xShare (fun _ => false) ∧ BudgetsMet xShare (fun _ => some 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩, ?_, ?_⟩
  · intro i h e a d hi
    rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c key nonce purpose algo d nf hi
    rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c key dest hi
    rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur fa fb told hct
    constructor <;> intro n size owner label purpose hc
    · rcases xShare_cases i _ hct with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xShare_cases i _ hct with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c key dest hi
    rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i hi
    rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i hi
    rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_, fun i h hend => ?_, fun i h hend => ?_⟩
    · rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xShare_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        rcases xShare_cases i _ he with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        rcases xShare_cases i _ he with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact ofList_budgetsMet _ 0 0
      (by intro e he
          rcases xShare_mem_cases he with rfl | rfl <;> exact le_rfl)
      (by show (0:ℕ) ≤ 0; omega)

/-- The share run is consistent. -/
theorem xShare_consistent : Consistent xShare (fun ch => ch) (some 0) (fun _ => some 0) (fun _ => true) (fun _ => false) true :=
  ⟨xShare_wf, xShare_spatial, xShare_temporal, xShare_disjointRace.1, xShare_disjointRace.2,
    xShare_noEffectLeak.1, xShare_noEffectLeak.2.1, xShare_noEffectLeak.2.2,
    xShare_controlFlow.1, xShare_controlFlow.2.1, xShare_controlFlow.2.2.1, xShare_controlFlow.2.2.2,
    xShare_rest.1, xShare_rest.2.1, xShare_rest.2.2, required_ofList _ _ rfl, crash_ofList _ _ rfl,
    exclusive_ofList _ _ rfl, readsFromReal_ofList _ _ rfl⟩

end Gabbro.Core.Axiomatic
