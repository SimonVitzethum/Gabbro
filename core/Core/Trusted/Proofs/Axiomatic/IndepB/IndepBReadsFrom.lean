module

public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
public import Core.Trusted.Proofs.Axiomatic.NoRf
import Init.Omega
import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.Axiomatic.Extra.Defs

/-
  Independence of guarantee 20 of machine B (`NonVacuous.GuaranteeList`): reads-from is real. The
  witness allocates a data cell and reads one from it, naming the allocation, which left zero, as the update it
  reads from. The read is spatially and temporally safe and breaks nothing else.
-/


@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The handle used by the reads-from run. -/
def hRf : Handle := ⟨0, 0, true⟩

/-- The read event used by the reads-from run. -/
def eRf : Event := ⟨0, .read, 0, .na, 1, some 0, 1, 0, 0⟩

/-- The event list for hygiene independence: a data allocation, then a read naming it as its write. -/
def evsRf : List Ev := [.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0, .access hRf eRf none 0]

/-- The run for hygiene independence. -/
def xRf : Execution := Execution.ofList evsRf (fun _ => 0)

/-- Every event of the reads-from run is one of its two list entries. -/
theorem xRf_cases : ∀ i (e : Ev), xRf.event i = some e →
    (i = 0 ∧ e = .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) ∨ (i = 1 ∧ e = .access hRf eRf none 0) := by
  intro i e h
  have h' : ([.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
      .access hRf eRf none 0] : List Ev)[i]? = some e := h
  have hlt : i < 2 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inl ⟨rfl, h'.symm⟩
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h'
    exact Or.inr ⟨rfl, h'.symm⟩

/-- Membership in the reads-from list is one of the two entries. -/
theorem xRf_mem_cases : ∀ {e : Ev}, e ∈ evsRf →
    e = .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0 ∨ e = .access hRf eRf none 0 := by
  intro e he
  simp only [evsRf, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the reads-from run lies in its list. -/
theorem xRf_mem_of {l : Nat} {e : Ev} (h : xRf.event l = some e) : e ∈ evsRf :=
  List.mem_of_getElem? h

/-- The reads-from run has no synchronisation. -/
theorem xRf_noSw : ∀ i j, ¬ Sw xRf i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', _shp, hi, hj⟩ |
    ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _⟩ |
    ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hp, -⟩ | ⟨_, _, _, hi, _, _⟩ |
    ⟨_, _, _, _, _, _, hi, _, _, _⟩
  · obtain ⟨hr1, _, _⟩ := hw2
    have hc := xRf_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
      cases hr1
  · rcases h with ⟨_, ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, hi, _, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ | ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩⟩
    all_goals (try rcases hi with hi | hi) <;> have hc := xRf_cases _ _ hi <;> rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi <;> rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi <;> rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · (try rcases hi with hi | hi) <;> have hc := xRf_cases _ _ hi <;> rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · (try rcases hi with hi | hi) <;> have hc := xRf_cases _ _ hi <;> rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRf_cases j _ hj
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · (try rcases hi with hi | hi) <;> have hc := xRf_cases _ _ hi <;> rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · (try rcases hi with hi | hi) <;> have hc := xRf_cases _ _ hi <;> rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · (try rcases hi with hi | hi) <;> have hc := xRf_cases _ _ hi <;> rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRf_cases i _ hp.1
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRf_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRf_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- Happens-before of the reads-from run goes forward. -/
theorem xRf_hb : ∀ a b, Hb xRf a b → a < b := ofList_hb_lt xRf_noSw

/-- The reads-from run is well formed. -/
theorem xRf_wf : xRf.WellFormed := ofList_wellFormed _ _ xRf_noSw

/-- Program order of the reads-from run links allocation to the read. -/
theorem xRf_po01 : xRf.po 0 1 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- The reads-from run ends no cell and loses no handle. -/
theorem xRf_noEndsLoses : (∀ f base gen, ¬ xRf.Ends f base gen) ∧
    (∀ c h l, ¬ xRf.Loses c h l) := by
  constructor
  · intro f base gen hE
    simp only [Execution.Ends] at hE
    rcases hE with ⟨c, h, d, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
      rcases xRf_mem_cases (xRf_mem_of heq) with h | h <;> cases h
  · intro c h l hL
    simp only [Execution.Loses] at hL
    rcases hL with ⟨d, a, _, heq⟩ | ⟨d, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, heq, -, -⟩ | ⟨_, heq⟩ | heq | heq | heq | ⟨_, _, _, heq⟩ | ⟨d, _, heq⟩ <;>
      rcases xRf_mem_cases (xRf_mem_of heq) with h | h <;> cases h
/-- The reads-from run is spatially safe. -/
theorem xRf_spatial : Spatial xRf := by
  refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
  intro i h e a d hi
  (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi
  rcases hc with ⟨_, heq⟩ | ⟨rfl, he⟩
  · cases heq
  · cases he
    refine ⟨?_, ?_, ?_⟩
    · intro hw
      cases hw
    · show (0 : Nat) < 2 ^ 64
      omega
    · exact ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, le_rfl, (by show (0:ℕ) < 1; omega), (by omega), (by show (0 : Nat) + 1 ≤ 2 ^ 64; omega), fun _ h => by cases h⟩

  · intro i h e hi
    (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨rfl, he⟩ <;> first | cases heq | cases he

/-- Spatial safety of accesses with the creation bound is satisfiable. -/
theorem spatialAccess_erfuellbar : ∃ x : Execution, SpatialAccess x :=
  ⟨xRf, xRf_spatial.1⟩

/-- Spatial safety of comparisons with the creation bound is satisfiable. -/
theorem spatialCompare_erfuellbar : ∃ x : Execution, SpatialCompare x :=
  ⟨xRf, xRf_spatial.2⟩

/-- The reads-from run is temporally safe. -/
theorem xRf_temporal : Temporal xRf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i ev c h hi hu
    (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, he⟩
    · exact (hu : False).elim
    · cases he
      have hu' : h = hRf ∧ (eRf).ctx = c := hu
      obtain ⟨hHh, hctx⟩ := hu'
      subst hHh
      subst hctx
      refine Or.inl ⟨?_, ?_⟩
      · exact ⟨0, Hb.po xRf_po01, Or.inl ⟨1, 0, 0, .data, 0, 0, _, _, rfl, rfl⟩,
          fun l _ _ => xRf_noEndsLoses.2 _ _ _⟩
      · exact ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, Hb.po xRf_po01, noCrashBetween_ofList rfl,
          fun f hf => (xRf_noEndsLoses.1 f 0 0 hf).elim⟩
  · intro i c key dest hev
    rcases xRf_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases xRf_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    exact (xRf_noEndsLoses.1 f base gen hf).elim
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    rcases hca with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases hcb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩
    all_goals
      have ha0 : a = 0 := by
        have hc := xRf_cases a _ heq
        rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
      have hb0 : b = 0 := by
        have hc := xRf_cases b _ heq'
        rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
      exact ha0.trans hb0.symm

  · intro i l w h e hi _
    rcases xRf_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i l hi
    rcases xRf_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v hi
    rcases xRf_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v w hi _
    rcases xRf_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

/-- The reads-from run is disjoint and race free. -/

theorem xRf_disjointRace : Disjoint xRf ∧ RaceFree xRf := by
  have hsize : ∀ a b s g o l k p, xRf.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      have hc := xRf_cases a _ heq <;> rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩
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
        have hc := xRf_cases a _ heq
        rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
      have hb0 : b = 0 := by
        have hc := xRf_cases b _ heq'
        rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
      exact absurd (ha0.trans hb0.symm) hne
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    have hi1 : i = 1 := by
      (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨h, _⟩
      · cases heq
      · exact h
    have hj1 : j = 1 := by
      have hc := xRf_cases j _ hj
      rcases hc with ⟨_, heq⟩ | ⟨h, _⟩
      · cases heq
      · exact h
    subst hi1
    subst hj1
    rw [hj] at hi
    simp only [Option.some.injEq, Ev.access.injEq] at hi
    have he12 : e2 = e1 := hi.2.1
    rw [he12] at hctx
    exact (hctx rfl).elim

    · intro i j h e a d l w hh ee _ hdrain _ _ _
      have hc := xRf_cases j _ hdrain
      rcases hc with ⟨_, heq⟩ | ⟨rfl, he⟩ <;> first | cases heq | cases he
    · intro i j l w hh ee h e a d hdrain _ _ _
      have hc := xRf_cases i _ hdrain
      rcases hc with ⟨_, heq⟩ | ⟨rfl, he⟩ <;> first | cases heq | cases he
    · intro i j h e a d h' e' v w _ hj _ _ _
      have hc := xRf_cases j _ hj
      rcases hc with ⟨_, heq⟩ | ⟨rfl, he⟩ <;> first | cases heq | cases he
    · intro i j h' e' v w h e a d hi _ _ _ _
      have hc := xRf_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨rfl, he⟩ <;> first | cases heq | cases he

/-- The reads-from run has no pending effects, leaks or grants. -/
theorem xRf_noEffectLeak : Current xRf ∧ NoLeak xRf ∧ Confined xRf := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi
      rcases hc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
      · cases heq
      · rw [Ev.access.injEq] at heq
        cases heq.2.2.1
    · intro i c m ch r a hi
      (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h a shp hi
      (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h shp hi hh
      (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h shp hi hh
      (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c₀ c hsx l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a shp hi
    (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi <;> rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
/-- The reads-from run keeps locks, provenance, phases, time, barriers, jumps and flows. -/
theorem xRf_controlFlow :
    LockDiscipline xRf ∧ AskProvenance xRf ∧ ConstTime xRf (some 0) ∧ NoDownFlow xRf (fun ch => ch) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro i c l rank hi
      (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l hi
      (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro _ _ i c m _ _ hi
    (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi <;> rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur _ _ _ _ hi
    (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi <;> rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi <;> rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The reads-from run keeps secrets, take-back order and budgets. -/
theorem xRf_rest :
    Erasure xRf (fun _ => false) ∧ BudgetsMet xRf (fun _ => some 0) := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_, fun i h hend => ?_, fun i h hend => ?_⟩
    · (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · (try rcases hi with hi | hi) <;> have hc := xRf_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩
      all_goals
        (try rcases he with he | he) <;> have hc := xRf_cases i _ he
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩
      all_goals
        (try rcases he with he | he) <;> have hc := xRf_cases i _ he
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact ofList_budgetsMet _ 0 0
      (by intro e he
          rcases xRf_mem_cases he with rfl | rfl <;> exact le_rfl)
      (by show (0:ℕ) ≤ 0; omega)

/-- The reads-from run keeps cryptographic hygiene: it touches no key cell. -/
theorem xRf_crypto : CryptoHygiene xRf := by
  refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
  · intro i h e a d hi n size owner label purpose hc
    rcases hc with ⟨c, dur, _, _, hn⟩ | ⟨c, dur, _, _, _, hn⟩ <;>
      rcases xRf_cases n _ hn with ⟨_, heq⟩ | ⟨_, heq⟩ <;>
      first | (simp only [Ev.alloc.injEq, reduceCtorEq, and_false, false_and] at heq) | cases heq
  · intro i c key nonce purpose algo d nf hi
    rcases xRf_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c key dest hi
    rcases xRf_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur fa fb told hct
    constructor <;> intro n size owner label purpose hc
    · rcases xRf_cases i _ hct with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xRf_cases i _ hct with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c key dest hi
    rcases xRf_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

  · intro i hi
    rcases xRf_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

  · intro i hi
    rcases xRf_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The reads-from run violates real reads-from: its read names the allocation, not a write, and returns one, not
    the zero the allocation left. -/
theorem xRf_viol : ¬ ReadsFromReal xRf := by
  intro h
  rcases h 1 hRf eRf none 0 0 rfl rfl with ⟨_, _, _, _, h0, _⟩ | ⟨_, _, _, hv⟩ | ⟨_, hf, _⟩ |
    ⟨_l', _w, _hh, _ee, he1, -, -, -, -, -, -, -, -⟩ |
    ⟨_, _, _, _, hev2, -, -, -, -, -, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hev, -, -, -, -, -⟩ |
    ⟨hres, -, -, -⟩
  rotate_right
  · have h0' : xRf.event 0 = some (.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) := rfl
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hevU, -⟩ := hres
    rw [h0'] at hevU
    cases hevU
  · have h0' : xRf.event 0 = some (.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) := rfl
    rw [h0'] at h0
    cases h0
  · exact absurd (hv rfl) (by decide)
  · have h0' : xRf.event 0 = some (.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) := rfl
    have hf' : xRf.event 0 = _ := hf
    rw [h0'] at hf'
    cases hf'
  · have h0' : xRf.event 0 = some (.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) := rfl
    rw [h0'] at he1
    cases he1
  · have h0' : xRf.event 0 = some (.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) := rfl
    rw [h0'] at hev2
    cases hev2
  · have h0' : xRf.event 0 = some (.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) := rfl
    rw [h0'] at hev
    cases hev


/-- Real reads-from is independent: the reads-from run satisfies every other guarantee. -/
theorem readsFrom_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 18 → (GuaranteeList xRf (fun ch => ch) (some 0) (fun _ => some 0) (fun _ => true) (fun _ => false) true)[j]!) ∧
    ¬ (GuaranteeList xRf (fun ch => ch) (some 0) (fun _ => some 0) (fun _ => true) (fun _ => false) true)[18]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj' : j < 19 := hj
    interval_cases j
    · show xRf.WellFormed; exact xRf_wf
    · show Spatial xRf; exact xRf_spatial
    · show Temporal xRf; exact xRf_temporal
    · show Disjoint xRf; exact xRf_disjointRace.1
    · show RaceFree xRf; exact xRf_disjointRace.2
    · show Current xRf; exact xRf_noEffectLeak.1
    · show NoLeak xRf; exact xRf_noEffectLeak.2.1
    · show Confined xRf; exact xRf_noEffectLeak.2.2
    · show LockDiscipline xRf; exact xRf_controlFlow.1
    · show AskProvenance xRf; exact xRf_controlFlow.2.1
    · show ConstTime xRf (some 0); exact xRf_controlFlow.2.2.1
    · show NoDownFlow xRf (fun ch => ch); exact xRf_controlFlow.2.2.2
    · show CryptoHygiene xRf; exact xRf_crypto
    · show Erasure xRf (fun _ => false); exact xRf_rest.1
    · show BudgetsMet xRf (fun _ => some 0); exact xRf_rest.2
    · show Required xRf; exact required_ofList _ _ rfl
    · show CrashConsistent xRf (fun _ => true) true; exact crash_ofList _ _ rfl
    · show LockExclusive xRf; exact exclusive_ofList _ _ rfl
    · exact (hne rfl).elim
  · show ¬ ReadsFromReal xRf; exact xRf_viol

theorem readsFrom_independent : ∃ x d budget recover outside,
    (∀ j, j < guaranteeCount → j ≠ 18 → (GuaranteeList x (fun ch => ch) d budget recover outside true)[j]!) ∧
    ¬ (GuaranteeList x (fun ch => ch) d budget recover outside true)[18]! :=
  ⟨xRf, some 0, fun _ => some 0, fun _ => true, fun _ => false, readsFrom_independent_core⟩

end Gabbro.Core.Axiomatic
