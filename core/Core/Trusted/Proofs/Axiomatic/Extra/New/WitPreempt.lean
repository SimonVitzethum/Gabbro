module

public import Core.Trusted.Proofs.Axiomatic.Extra.Lock
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon
import Mathlib.Tactic.IntervalCases

/-
  A further leg of B broken by an execution that keeps every other leg of the goal: a context that
  acts after its forced exit breaks `PreemptSilent`.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Context `0` spawns context `1`, forces it out, and context `1` sends anyway. -/
def evsPre : List Ev := [.spawn 0 1 0, .preempt 0 1 [] 0, .send 1 ⟨0, 0, 0⟩ 0 false none]

def xPre : Execution := Execution.ofList evsPre (fun _ => 0)

def PPre : BParams := BParams.neutral (some 0) (fun _ => none) (fun _ => true)

/-- Every event of the preempt run is one of its three entries. -/
theorem xPre_cases : ∀ i (e : Ev), xPre.event i = some e →
    (i = 0 ∧ e = .spawn 0 1 0) ∨ (i = 1 ∧ e = .preempt 0 1 [] 0) ∨
      (i = 2 ∧ e = .send 1 ⟨0, 0, 0⟩ 0 false none) := by
  intro i e h
  have h' : ([.spawn 0 1 0, .preempt 0 1 [] 0, .send 1 ⟨0, 0, 0⟩ 0 false none] : List Ev)[i]? =
      some e := h
  have hlt : i < 3 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inl ⟨rfl, h'.symm⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inr (Or.inl ⟨rfl, h'.symm⟩)
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inr (Or.inr ⟨rfl, h'.symm⟩)

/-- Every event of the preempt run is one of its three entries, read off the list. -/
theorem xPre_cases' {i : Nat} {e : Ev} (h : (fun k => evsPre[k]?) i = some e) :
    (i = 0 ∧ e = .spawn 0 1 0) ∨ (i = 1 ∧ e = .preempt 0 1 [] 0) ∨
      (i = 2 ∧ e = .send 1 ⟨0, 0, 0⟩ 0 false none) :=
  xPre_cases i e h

/-- Every synchronisation of the preempt run goes forward in the index. -/
theorem xPre_sw : ∀ i j, Sw xPre i j → i < j := by
  intro i j hs
  rcases hs with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, _⟩ | ⟨_, hh⟩ | ⟨c, c', d, e, hlt, hi, hj, hc, _⟩ |
    ⟨c, c', _shp, hi, _⟩ | ⟨hlt, ⟨c, c', hsx, e, shp, hj, hi, hctxe⟩ | ⟨c, c', hsx, c'', shp, hi, hj⟩⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hp, -⟩ | ⟨_, _, _, hi, _, _⟩ |
    ⟨_, _, _, _, _, _, _, hj, _, _⟩
  · rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases hh with ⟨_, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, hi, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ |
      ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩
    · rcases xPre_cases' hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xPre_cases' hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hi with hi | hi <;>
        (rcases xPre_cases' hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
    · rcases xPre_cases' hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xPre_cases' hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xPre_cases' hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hi with hi | hi <;>
        (rcases xPre_cases' hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
    · rcases xPre_cases' hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xPre_cases _ _ hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases xPre_cases _ _ hi with ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      · cases heq
        omega
      · cases heq
      · cases heq
    · rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      · cases heq
        cases hc
      · cases heq
      · cases heq
    · have hi0 : i = 0 := by
        rcases xPre_cases _ _ hi with ⟨h0, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
        · exact h0
        · cases heq
        · cases heq
      omega
  · rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xPre_cases _ _ hj with ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩
    · cases heq
    · simp only [Ev.preempt.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      rcases xPre_cases _ _ hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hctxe with ⟨h1, _⟩ | ⟨c₁, h1, a1, shp1, he⟩ | ⟨c₁, h1, shp1, he⟩
        · cases h1
        · cases he
        · cases he
      · omega
      · omega
    · cases heq
  · rcases xPre_cases _ _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xPre_cases _ _ hp.1 with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xPre_cases _ _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The preempt run is well formed. -/
theorem xPre_wf : xPre.WellFormed := ofList_wf _ _ xPre_sw

/-- Happens-before of the preempt run goes forward. -/
theorem xPre_hb : ∀ a b, Hb xPre a b → a < b :=
  fun a b h => hb_forward_of (ofList_po_forward evsPre (fun _ => 0)) xPre_sw h

/-- The preempt run keeps spawns confined: context `1` is spawned once and forced out after. -/
theorem xPre_spawnsConfined : SpawnsConfined xPre (fun _ => false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i c d hi
    rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
    · simp only [Ev.spawn.injEq, reduceCtorEq] at heq
      obtain ⟨_, h0, _⟩ := heq
      cases h0
    · cases heq
    · cases heq
  · intro i j c₁ c₂ c' d₁ d₂ hi hj hij
    have hi0 : i = 0 := by
      rcases xPre_cases _ _ hi with ⟨h0, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      · exact h0
      · cases heq
      · cases heq
    have hj0 : j = 0 := by
      rcases xPre_cases _ _ hj with ⟨h0, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      · exact h0
      · cases heq
      · cases heq
    exact (hij (hi0.trans hj0.symm)).elim
  · intro j c c' hs shp hj
    have hj1 : j = 1 ∧ c = 0 ∧ c' = 1 ∧ hs = [] ∧ shp = 0 := by
      rcases xPre_cases _ _ hj with ⟨_, heq⟩ | ⟨h1, heq⟩ | ⟨_, heq⟩
      · cases heq
      · simp only [Ev.preempt.injEq] at heq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨h1, rfl, rfl, rfl, rfl⟩
      · cases heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hj1
    refine Or.inr ⟨rfl, 0, 0, rfl, by omega, fun k hk1 hk2 => ?_⟩
    exact (by omega : False).elim

/-- The preempt run keeps every one of the nineteen guarantees of B. -/
theorem xPre_guarantees {o : Gabbro.Core.Ref.Ctx → Bool} : ∀ j, j < guaranteeCount →
    (GuaranteeList xPre (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) o true)[j]! := by
  intro j hj
  have hj' : j < 19 := hj
  interval_cases j
  · exact xPre_wf
  · refine ⟨⟨fun i h e a d hi => ?_, fun i h e hi => ?_⟩, fun i c a b d fa fb told hi => ?_⟩ <;>
      (rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i ev c h hi hu
      rcases xPre_cases _ _ hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact (hu : False).elim
    · intro i c key dest hi
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key nl v purpose algo dur nf hi
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro f g base gen hf _
      rcases hf with ⟨c, h, d, shp, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
        (rcases xPre_cases _ _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2)
    · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca _
      rcases hca with ⟨c, dur, ly, shp, heq⟩ | ⟨c, dur, ly, shp, cv, heq⟩ <;>
        (rcases xPre_cases _ _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2)
    · intro i l w h e hi _
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i l hi
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i h e v hi
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i h e v w hi _
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_⟩
    · intro a b s g o l k p ha
      rcases ha with ⟨c, dur, ly, shp, heq⟩ | ⟨c, dur, ly, shp, cv, heq⟩ <;>
        (rcases xPre_cases _ _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2)
    · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha _
      rcases ha with ⟨c, dur, ly, shp, heq⟩ | ⟨c, dur, ly, shp, cv, heq⟩ <;>
        (rcases xPre_cases _ _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d l w hh ee _ hdrain _ _ _
      rcases xPre_cases _ _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j l w hh ee h e a d hdrain _ _ _
      rcases xPre_cases _ _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d h' e' v w _ hdrain _ _
      rcases xPre_cases _ _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h' e' v w h e a d hdrain _ _ _
      rcases xPre_cases _ _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c m ch r a hi
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      · cases heq
      · cases heq
      · simp only [Ev.send.injEq, reduceCtorEq] at heq
        obtain ⟨_, _, _, _, h5⟩ := heq
        cases h5
    · intro i c d h a shp hi
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h shp hi _
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l r shp hi
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h shp hi _
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d l r shp hi
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c₀ c hs l r shp hi
      refine ⟨fun a ha _ => ?_, fun w hw _ => ?_⟩
      · rcases xPre_cases _ _ ha with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · rcases xPre_cases _ _ hw with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a shp hi
    rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨fun i c l rank hi => ?_, fun i c l hi => ?_⟩ <;>
      (rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
  · intro i e a c m he hcite _
    rcases xPre_cases _ _ he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hcite
  · intro i c a b dur fa fb told n hi _
    rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
    · cases heq
    · cases heq
    · simp only [Ev.send.injEq] at heq
      obtain ⟨rfl, rfl, rfl, _, _⟩ := heq
      rfl
  · refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
    · intro i h e a d hi n size owner label purpose hc
      rcases hc with ⟨c, dur, _, _, hn⟩ | ⟨c, dur, _, _, _, hn⟩ <;>
        (rcases xPre_cases _ _ hn with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
    · intro i c key nonce purpose algo d nf hi
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest hi
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c a b dur fa fb told hct
      rcases xPre_cases _ _ hct with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest hi
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i hi
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i hi
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_, fun i h hi => ?_,
      fun i h hi => ?_⟩
    · rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hi with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        (rcases xPre_cases _ _ he with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
    · rcases hi with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        (rcases xPre_cases _ _ he with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
  · intro d b hb
    cases hb
  · exact required_ofList _ _ rfl
  · exact crash_ofList _ _ rfl
  · exact exclusive_ofList _ _ rfl
  · exact readsFromReal_ofList _ _ rfl

/-- The preempt run keeps every further leg but its silence leg and the legs beyond the nineteen. -/
theorem xPre_faithfulJoinFifo : FaithfulB xPre ∧ JoinEnded xPre ∧ LockFifo xPre := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro j h e a d hj
    rcases xPre_cases _ _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro j h e a d w hj
    rcases xPre_cases _ _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro j c c' hj
    rcases xPre_cases _ _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i j c c' l hi
    rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro w₁ w₂ a₂ c₁ c₂ l r₂ h1
    rcases xPre_cases _ _ h1 with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro a c l r ha
    rcases xPre_cases _ _ ha with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro w₁ w₂ c l h1
    rcases xPre_cases _ _ h1 with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The preempt run breaks `PreemptSilent` and keeps every other leg of the goal over B. -/
theorem indepPreempt : (∀ j, j < 19 → (GuaranteeList xPre (fun ch => ch) (some 0) (fun _ => none) (fun _ => true)
      (fun _ => false) true)[j]!) ∧
    (∀ j, j < 16 → (bExtraList xPre PPre).getD j True) ∧
    FaithfulB xPre ∧ JoinEnded xPre ∧ LockFifo xPre ∧ ¬ PreemptSilent xPre (fun _ => false) := by
  refine ⟨xPre_guarantees, ?_, xPre_faithfulJoinFifo.1, xPre_faithfulJoinFifo.2.1,
    xPre_faithfulJoinFifo.2.2, fun h => ?_⟩
  · intro j hj
    interval_cases j <;> first
      | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
      | exact outsideCleared_of rfl rfl _ | exact sharesConfined_of rfl | exact holdWithin_none _
      | exact releasesDeclared_all _ (Nat.le_of_ble_eq_true rfl) | exact typed_of rfl | exact protocolsKept_none _
      | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl rfl | exact xPre_spawnsConfined
      | exact lockRanked_of rfl | exact erasesOrdered_of rfl rfl rfl rfl | exact crashScoped_noCrash rfl
      | exact switchesDeclared_of rfl
  · obtain ⟨evs, hevs, hsil, -⟩ := h 1 rfl
    have hmem : (2, .send 1 ⟨0, 0, 0⟩ 0 false none) ∈ evs :=
      hevs.1 2 _ rfl (Or.inl ⟨rfl, rfl⟩)
    have h2 := hsil 1 0 [] 0 rfl (2, .send 1 ⟨0, 0, 0⟩ 0 false none) hmem (by omega)
    rcases h2 with ⟨m, hm⟩ | hm | hm | ⟨k, hk1, hk2, hke⟩ | ⟨c', d, hm⟩ | hm
    · cases hm
    · cases hm
    · cases hm
    · rcases hke with hke | hke <;>
        (rcases xPre_cases _ _ hke with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
    · cases hm
    · cases hm

end Gabbro.Core.Axiomatic
