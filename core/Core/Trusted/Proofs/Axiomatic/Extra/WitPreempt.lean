module

public import Core.Trusted.Proofs.Axiomatic.Extra.Lock
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon
import Mathlib.Tactic.IntervalCases

/-
  The remaining two further legs of B, each broken by an execution that keeps every other leg of the
  goal: a context that acts after its forced exit breaks `PreemptSilent`, and a plain read of a word
  holding `7` under an allocation that zeroes it breaks `FaithfulB`.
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
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hp, -⟩
  · rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases hh with ⟨_, _, _, _, hi, _⟩ | ⟨_, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, hi, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ |
      ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩
    · rcases xPre_cases' hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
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
    refine ⟨rfl, 0, 0, rfl, by omega, fun k hk1 hk2 => ?_⟩
    exact (by omega : False).elim

/-- The preempt run keeps every one of the nineteen guarantees of B. -/
theorem xPre_guarantees {o : Gabbro.Core.Ref.Ctx → Bool} : ∀ j, j < guaranteeCount →
    (GuaranteeList xPre (some 0) (fun _ => none) (fun _ => true) o true)[j]! := by
  intro j hj
  have hj' : j < 19 := hj
  interval_cases j
  · exact xPre_wf
  · refine ⟨⟨fun i h e a d hi => ?_, fun i h e hi => ?_⟩, fun i c a b d fa fb hi => ?_⟩ <;>
      (rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · refine ⟨?_, ?_⟩
    · intro a b s g o l k p ha
      rcases ha with ⟨c, dur, ly, shp, heq⟩ | ⟨c, dur, ly, shp, cv, heq⟩ <;>
        (rcases xPre_cases _ _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2)
    · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha _
      rcases ha with ⟨c, dur, ly, shp, heq⟩ | ⟨c, dur, ly, shp, cv, heq⟩ <;>
        (rcases xPre_cases _ _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2)
  · refine ⟨?_, ?_, ?_⟩
    · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d l w hh ee _ hdrain _ _ _
      rcases xPre_cases _ _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j l w hh ee h e a d hdrain _ _ _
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
  · intro i c a b dur fa fb n hi _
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
    · intro i c a b dur fa fb hct
      rcases xPre_cases _ _ hct with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest hi
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i hi
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i hi
      rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_⟩ <;>
      (rcases xPre_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
  · intro d b hb
    cases hb
  · exact required_ofList _ _ rfl
  · exact crash_ofList _ _ rfl
  · exact exclusive_ofList _ _ rfl
  · exact readsFromReal_ofList _ _ rfl

/-- The preempt run keeps every further leg but its silence leg and the legs beyond the nineteen. -/
theorem xPre_faithfulJoinFifo : FaithfulB xPre ∧ JoinEnded xPre ∧ LockFifo xPre := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro j h e a d hj
    rcases xPre_cases _ _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro j h e a d w hj
    rcases xPre_cases _ _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro j h e a d hj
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
theorem indepPreempt : (∀ j, j < 19 → (GuaranteeList xPre (some 0) (fun _ => none) (fun _ => true)
      (fun _ => false) true)[j]!) ∧
    (∀ j, j < 16 → (bExtraList xPre PPre).getD j True) ∧
    FaithfulB xPre ∧ JoinEnded xPre ∧ LockFifo xPre ∧ ¬ PreemptSilent xPre := by
  refine ⟨xPre_guarantees, ?_, xPre_faithfulJoinFifo.1, xPre_faithfulJoinFifo.2.1,
    xPre_faithfulJoinFifo.2.2, fun h => ?_⟩
  · exact extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) (sharesConfined_of rfl)
      (typed_of rfl) (askOnce_of rfl) xPre_spawnsConfined (lockRanked_of rfl)
      (erasesOrdered_of rfl rfl rfl rfl) (crashScoped_noCrash rfl) (switchesDeclared_of rfl)
      (fun cl => outsideCleared_of rfl rfl cl)
  · have h2 := h.1 1 0 1 [] 0 rfl 2 (.send 1 ⟨0, 0, 0⟩ 0 false none) rfl (by omega) rfl rfl
    rcases h2 with ⟨m, hm⟩ | hm | hm | ⟨k, hk1, hk2, hke⟩ | ⟨c', d, hm⟩ | hm
    · cases hm
    · cases hm
    · cases hm
    · rcases hke with hke | hke <;>
        (rcases xPre_cases _ _ hke with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
    · cases hm
    · cases hm

/-- The handle of the read run's one cell. -/
def hR : Handle := ⟨10, 0, true⟩

/-- The read of the read run: word `10`, value `7`, naming no source. -/
def eR : Event := ⟨0, .read, 10, .na, 7, none, 1, 0, 0⟩

/-- Context `0` creates a one-word cell at `10` and reads word `10` as `7`, naming no source. -/
def evsRead : List Ev :=
  [.alloc 0 10 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0, .access hR eR none 0]

def xRead : Execution := Execution.ofList evsRead (fun _ => 0)

def PRead : BParams := BParams.neutral (some 0) (fun _ => some 0) (fun _ => true)

/-- Every event of the read run is one of its two entries. -/
theorem xRead_cases : ∀ i (e : Ev), xRead.event i = some e →
    (i = 0 ∧ e = .alloc 0 10 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) ∨
      (i = 1 ∧ e = .access hR eR none 0) := by
  intro i e h
  have h' : ([.alloc 0 10 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
      .access hR eR none 0] : List Ev)[i]? = some e := h
  have hlt : i < 2 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inl ⟨rfl, h'.symm⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inr ⟨rfl, h'.symm⟩

/-- Membership in the read list is one of its two entries. -/
theorem xRead_mem_cases : ∀ {e : Ev}, e ∈ evsRead →
    e = .alloc 0 10 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0 ∨ e = .access hR eR none 0 := by
  intro e he
  simp only [evsRead, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the read run lies in its list. -/
theorem xRead_mem_of {l : Nat} {e : Ev} (h : xRead.event l = some e) : e ∈ evsRead :=
  List.mem_of_getElem? h

/-- The read run has no synchronisation. -/
theorem xRead_noSw : ∀ i j, ¬ Sw xRead i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', _shp, hi, hj⟩ |
    ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _⟩ |
    ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hp, -⟩
  · obtain ⟨hr1, _, _⟩ := hw2
    have hc := xRead_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨rfl, he⟩
    · cases heq
    · cases he
      cases hr1
  · rcases h with ⟨_, ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, hi, _, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ | ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩⟩
    all_goals
      first
        | (have hc := xRead_cases _ _ hi; rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
        | (rcases hi with hi | hi <;> (have hc := xRead_cases _ _ hi; rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq))
  · have hc := xRead_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRead_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRead_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRead_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRead_cases j _ hj
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRead_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRead_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRead_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRead_cases i _ hp.1
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The read run is well formed. -/
theorem xRead_wf : xRead.WellFormed := ofList_wellFormed _ _ xRead_noSw

/-- Program order of the read run links allocation to the read. -/
theorem xRead_po01 : xRead.po 0 1 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- The read run ends no cell and loses no handle. -/
theorem xRead_noEndsLoses : (∀ f base gen, ¬ xRead.Ends f base gen) ∧
    (∀ c h l, ¬ xRead.Loses c h l) := by
  constructor
  · intro f base gen hE
    simp only [Execution.Ends] at hE
    rcases hE with ⟨c, h, d, shp, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
      rcases xRead_mem_cases (xRead_mem_of heq) with h | h <;> cases h
  · intro c h l hL
    simp only [Execution.Loses] at hL
    rcases hL with ⟨d, a, _, heq⟩ | ⟨d, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, heq, -, -⟩ | ⟨_, heq⟩ | heq | heq | heq | ⟨_, _, _, heq⟩ | ⟨d, _, heq⟩ <;>
      rcases xRead_mem_cases (xRead_mem_of heq) with h | h <;> cases h

/-- The read run keeps every one of the nineteen guarantees of B. -/
theorem xRead_guarantees {o : Gabbro.Core.Ref.Ctx → Bool} : ∀ j, j < guaranteeCount →
    (GuaranteeList xRead (some 0) (fun _ => some 0) (fun _ => true) o true)[j]! := by
  intro j hj
  have hj' : j < 19 := hj
  interval_cases j
  · exact xRead_wf
  · refine ⟨⟨?_, ?_⟩, fun i c a b d fa fb hi => ?_⟩
    · intro i h e a d hi
      rcases xRead_cases i _ hi with ⟨_, heq⟩ | ⟨rfl, he⟩
      · cases heq
      · cases he
        refine ⟨?_, ?_, ?_⟩
        · intro _
          rfl
        · show (10 : Nat) < 2 ^ 64
          omega
        · exact ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, le_rfl,
            (by show (10 : Nat) < 10 + 1; omega), (by show (0 : Nat) < 1; omega),
            (by show (10 : Nat) + 1 ≤ 2 ^ 64; omega), fun _ h => by cases h⟩
    · intro i h e hi
      rcases xRead_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xRead_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i ev c h hi hu
      rcases xRead_cases i _ hi with ⟨_, rfl⟩ | ⟨rfl, he⟩
      · exact (hu : False).elim
      · cases he
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨⟨0, Hb.po xRead_po01, Or.inl ⟨1, 0, 0, .data, 0, 0, _, _, rfl, rfl⟩,
          fun l _ _ => xRead_noEndsLoses.2 _ _ _⟩,
          ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, Hb.po xRead_po01,
            noCrashBetween_ofList rfl, fun f hf => (xRead_noEndsLoses.1 f 10 0 hf).elim⟩⟩
    · intro i c key dest hi
      rcases xRead_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key nl v purpose algo dur nf hi
      rcases xRead_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro f g base gen hf _
      rcases hf with ⟨c, h, d, shp, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
        (rcases xRead_cases _ _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2)
    · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
      have ha0 : a = 0 := by
        rcases hca with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
          rcases xRead_cases a _ heq with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
        · exact h
        · cases heq2
      have hb0 : b = 0 := by
        rcases hcb with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
          rcases xRead_cases b _ heq with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
        · exact h
        · cases heq2
      exact ha0.trans hb0.symm
    · intro i l w h e hi _
      rcases xRead_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_⟩
    · intro a b s g o l k p ha
      rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
        rcases xRead_cases a _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2 <;>
        exact ⟨by omega, by omega⟩
    · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
      rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
        rcases hb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩
      all_goals
        have ha0 : a = 0 := by
          have hc := xRead_cases a _ heq
          rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
          · exact h
          · cases heq2
        have hb0 : b = 0 := by
          have hc := xRead_cases b _ heq'
          rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
          · exact h
          · cases heq2
        exact absurd (ha0.trans hb0.symm) hne
  · show RaceFree xRead
    refine ⟨?_, ?_, ?_⟩
    · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
      have hi1 : i = 1 := by
        rcases xRead_cases i _ hi with ⟨_, heq⟩ | ⟨h, _⟩
        · cases heq
        · exact h
      have hj1 : j = 1 := by
        rcases xRead_cases j _ hj with ⟨_, heq⟩ | ⟨h, _⟩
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
      rcases xRead_cases j _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j l w hh ee h e a d hdrain _ _ _
      rcases xRead_cases i _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      rcases xRead_cases i _ hi with ⟨_, heq⟩ | ⟨rfl, heq⟩
      · cases heq
      · rw [Ev.access.injEq] at heq
        cases heq.2.2.1
    · intro i c m ch r a hi
      rcases xRead_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h a shp hi
      rcases xRead_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h shp hi _
      rcases xRead_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l r shp hi
      rcases xRead_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h shp hi _
      rcases xRead_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d l r shp hi
      rcases xRead_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c₀ c hs l r shp hi
      rcases xRead_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a shp hi
    rcases xRead_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨fun i c l rank hi => ?_, fun i c l hi => ?_⟩ <;>
      (rcases xRead_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
  · intro i e a c m he hcite _
    rcases xRead_cases _ _ he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hcite
  · intro i c a b dur fa fb n hi _
    rcases xRead_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    rcases xRead_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
    · intro i h e a d hi n size owner label purpose hc
      rcases hc with ⟨c, dur, _, _, hn⟩ | ⟨c, dur, _, _, _, hn⟩ <;>
        rcases xRead_cases n _ hn with ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        first | (simp only [Ev.alloc.injEq, reduceCtorEq, and_false, false_and] at heq) | cases heq
    · intro i c key nonce purpose algo d nf hi
      rcases xRead_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest hi
      rcases xRead_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c a b dur fa fb hct
      rcases xRead_cases i _ hct with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest hi
      rcases xRead_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i hi
      rcases xRead_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i hi
      rcases xRead_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_⟩ <;>
      (rcases xRead_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
  · exact ofList_budgetsMet _ 0 0
      (by intro e he
          rcases xRead_mem_cases he with rfl | rfl <;> exact le_rfl)
      (by show (0 : ℕ) ≤ 0; omega)
  · exact required_ofList _ _ rfl
  · exact crash_ofList _ _ rfl
  · exact exclusive_ofList _ _ rfl
  · exact readsFromReal_ofList _ _ rfl

/-- The read run keeps every further leg but its faithful-read leg and the legs beyond the nineteen. -/
theorem xRead_joinFifoSilent : JoinEnded xRead ∧ LockFifo xRead ∧ PreemptSilent xRead := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro j c c' hj
    rcases xRead_cases _ _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i j c c' l hi
    rcases xRead_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro w₁ w₂ a₂ c₁ c₂ l r₂ h1
    rcases xRead_cases _ _ h1 with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro a c l r ha
    rcases xRead_cases _ _ ha with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro w₁ w₂ c l h1
    rcases xRead_cases _ _ h1 with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro j c₀ c hs shp hj p e _
    rcases xRead_cases _ _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro j c₀ c hs shp hj p e _
    rcases xRead_cases _ _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The read run breaks `FaithfulB` and keeps every other leg of the goal over B. -/
theorem indepFaithful : (∀ j, j < 19 → (GuaranteeList xRead (some 0) (fun _ => some 0) (fun _ => true)
      (fun _ => false) true)[j]!) ∧
    (∀ j, j < 16 → (bExtraList xRead PRead).getD j True) ∧
    JoinEnded xRead ∧ LockFifo xRead ∧ PreemptSilent xRead ∧ ¬ FaithfulB xRead := by
  refine ⟨xRead_guarantees, ?_, xRead_joinFifoSilent.1, xRead_joinFifoSilent.2.1,
    xRead_joinFifoSilent.2.2, fun h => ?_⟩
  · exact extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) (sharesConfined_of rfl)
      (typed_of rfl) (askOnce_of rfl) (spawnOnce_of rfl rfl rfl) (lockRanked_of rfl)
      (erasesOrdered_of rfl rfl rfl rfl) (crashScoped_noCrash rfl) (switchesDeclared_of rfl)
      (fun cl => outsideCleared_of rfl rfl cl)
  · have h1 := (h.1 1 hR eR none 0 rfl (by decide) rfl).1
    have hseed : xRead.seedVal eR.loc = 0 := rfl
    rw [hseed] at h1
    have hv : eR.value = 7 := rfl
    omega

end Gabbro.Core.Axiomatic
