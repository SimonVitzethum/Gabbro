module

public import Core.Trusted.Proofs.Axiomatic.Extra.Lock
public import Core.Trusted.Proofs.Axiomatic.Extra.New.PreemptSilent
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon
import Mathlib.Tactic.IntervalCases

/-
  Crash consistency over B, broken by the run whose only event is a crash, under a recovery invariant
  that admits no contents: at that crash every word may hold its seed, and the constant zero image is
  admitted. The run keeps every other leg.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The crash-only run. -/
def evsCrashOnly : List Ev := [.crash]

def xCrashOnly : Execution := Execution.ofList evsCrashOnly (fun _ => 0)

/-- Every event of the crash-only run is its only entry. -/
theorem xCrashOnly_cases : ∀ i (e : Ev), xCrashOnly.event i = some e → i = 0 ∧ e = .crash := by
  intro i e h
  have h' : ([.crash] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- Membership in the crash-only list is a crash. -/
theorem xCrashOnly_mem_cases : ∀ {e : Ev}, e ∈ evsCrashOnly → e = .crash := by
  intro e he
  simp only [evsCrashOnly, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- Every synchronisation of the crash-only run goes forward in the index. -/
theorem xCrashOnly_sw_fwd : ∀ i j, Sw xCrashOnly i j → i < j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', _shp, hi, hj⟩ |
    ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _⟩ |
    ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hp, -⟩ | ⟨_, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, hi, _, _, _⟩
  · have hc := xCrashOnly_cases i _ hi
    cases hc.2
  · obtain ⟨hlt, -⟩ := h
    exact hlt
  · have hc := xCrashOnly_cases i _ hi
    cases hc.2
  · have hc := xCrashOnly_cases i _ hi
    cases hc.2
  · have hc := xCrashOnly_cases _ _ hi
    cases hc.2
  · have hc := xCrashOnly_cases _ _ hi
    cases hc.2
  · have hc := xCrashOnly_cases _ _ hi
    cases hc.2
  · have hc := xCrashOnly_cases _ _ hi
    cases hc.2
  · have hc := xCrashOnly_cases _ _ hi
    cases hc.2
  · have hc := xCrashOnly_cases _ _ hi
    cases hc.2
  · have hc := xCrashOnly_cases i _ hp.1
    cases hc.2
  · have hc := xCrashOnly_cases i _ hi
    cases hc.2
  · have hc := xCrashOnly_cases i _ hi
    cases hc.2

/-- The crash-only run is well formed. -/
theorem xCrashOnly_wf : xCrashOnly.WellFormed := ofList_wf _ _ xCrashOnly_sw_fwd

/-- Happens-before of the crash-only run goes forward. -/
theorem xCrashOnly_hb : ∀ a b, Hb xCrashOnly a b → a < b :=
  fun a b h => hb_forward_of (ofList_po_forward _ _) xCrashOnly_sw_fwd h

/-- The crash-only run ends no cell. -/
theorem xCrashOnly_noEnds : ∀ f base gen, ¬ xCrashOnly.Ends f base gen := by
  intro f base gen hE
  simp only [Execution.Ends] at hE
  rcases hE with ⟨c, h, d, shp, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
    cases (xCrashOnly_cases _ _ heq).2

/-- The crash-only run keeps every one of the nineteen guarantees of B but crash consistency, under a
recovery invariant that admits nothing. -/
theorem xCrashOnly_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 16 → (GuaranteeList xCrashOnly (fun ch => ch) (some 0) (fun _ => none) (fun _ => false)
      (fun _ => false) true)[j]!) ∧
    ¬ (GuaranteeList xCrashOnly (fun ch => ch) (some 0) (fun _ => none) (fun _ => false) (fun _ => false) true)[16]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj' : j < 19 := hj
    have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
        j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 17 ∨ j = 18 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · show xCrashOnly.WellFormed
      exact xCrashOnly_wf
    · show Spatial xCrashOnly
      refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
      · intro i h e a d hi
        have hc := xCrashOnly_cases i _ hi
        cases hc.2
      · intro i h e hi
        have hc := xCrashOnly_cases i _ hi
        cases hc.2
    · show Temporal xCrashOnly
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i ev c h hi hu
        obtain ⟨_, rfl⟩ := xCrashOnly_cases i _ hi
        exact (hu : False).elim
      · intro i c key dest hi
        have hc := xCrashOnly_cases i _ hi
        cases hc.2
      · intro i c key nl v purpose algo dur nf hi
        have hc := xCrashOnly_cases i _ hi
        cases hc.2
      · intro f g base gen hf _
        exact (xCrashOnly_noEnds f base gen hf).elim
      · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca _
        rcases hca with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
          cases (xCrashOnly_cases a _ heq).2
      · intro i l w h e hi _
        have hc := xCrashOnly_cases i _ hi
        cases hc.2
      · intro i l hi
        have hc := xCrashOnly_cases i _ hi
        cases hc.2
      · intro i h e v hi
        have hc := xCrashOnly_cases i _ hi
        cases hc.2
      · intro i h e v w hi _
        have hc := xCrashOnly_cases i _ hi
        cases hc.2
    · show Disjoint xCrashOnly
      refine ⟨?_, ?_⟩
      · intro a b s g o l k p ha
        rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
          cases (xCrashOnly_cases a _ heq).2
      · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne _ _
        rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
          cases (xCrashOnly_cases a _ heq).2
    · show RaceFree xCrashOnly
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj _ _ _ _
        have hc := xCrashOnly_cases i _ hi
        cases hc.2
      · intro i j h e a d l w hh ee _ hdrain _ _ _
        have hc := xCrashOnly_cases j _ hdrain
        cases hc.2
      · intro i j l w hh ee h e a d hdrain _ _ _
        have hc := xCrashOnly_cases i _ hdrain
        cases hc.2
      · intro i j h e a d h' e' v w _ hdrain _ _
        have hc := xCrashOnly_cases j _ hdrain
        cases hc.2
      · intro i j h' e' v w h e a d hdrain _ _ _
        have hc := xCrashOnly_cases i _ hdrain
        cases hc.2
    · show Current xCrashOnly
      refine ⟨fun i h e a d hi => ?_, fun i c m ch r a hi => ?_, fun i c d h a shp hi => ?_⟩ <;>
        (have hc := xCrashOnly_cases _ _ hi; cases hc.2)
    · show NoLeak xCrashOnly
      refine noLeak_of_held ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i c h shp hi _
        have hc := xCrashOnly_cases i _ hi
        cases hc.2
      · intro i c l r shp hi
        have hc := xCrashOnly_cases i _ hi
        cases hc.2
      · intro i c d h shp hi _
        have hc := xCrashOnly_cases i _ hi
        cases hc.2
      · intro i c d l r shp hi
        have hc := xCrashOnly_cases i _ hi
        cases hc.2
      · intro i c₀ c hs l r shp hi
        have hc := xCrashOnly_cases i _ hi
        cases hc.2
    · show Confined xCrashOnly
      intro i c d h a shp hi
      have hc := xCrashOnly_cases i _ hi
      cases hc.2
    · show LockDiscipline xCrashOnly
      refine ⟨fun i c l rank hi => ?_, fun i c l hi => ?_⟩ <;>
        (have hc := xCrashOnly_cases _ _ hi; cases hc.2)
    · show AskProvenance xCrashOnly
      intro i e a c m he hcite _
      obtain ⟨_, rfl⟩ := xCrashOnly_cases _ _ he
      cases hcite
    · show ConstTime xCrashOnly (some 0)
      intro i c a b dur fa fb told n hi _
      have hc := xCrashOnly_cases i _ hi
      cases hc.2
    · show NoDownFlow xCrashOnly (fun ch => ch)
      intro i c m ch r a hi
      have hc := xCrashOnly_cases i _ hi
      cases hc.2
    · show CryptoHygiene xCrashOnly
      refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
      · intro i h e a d hi n size owner label purpose hc
        rcases hc with ⟨c, dur, _, _, hn⟩ | ⟨c, dur, _, _, _, hn⟩ <;>
          cases (xCrashOnly_cases n _ hn).2
      · intro i c key nonce purpose algo d nf hi
        have hc := xCrashOnly_cases i _ hi
        cases hc.2
      · intro i c key dest hi
        have hc := xCrashOnly_cases i _ hi
        cases hc.2
      · intro i c a b dur fa fb told hct
        have hc := xCrashOnly_cases i _ hct
        cases hc.2
      · intro i c key dest hi
        have hc := xCrashOnly_cases i _ hi
        cases hc.2
      · intro i hi
        have hc := xCrashOnly_cases i _ hi
        cases hc.2
      · intro i hi
        have hc := xCrashOnly_cases i _ hi
        cases hc.2
    · show Erasure xCrashOnly (fun _ => false)
      refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_, fun i h hi => ?_,
        fun i h hi => ?_⟩
      · have hc := xCrashOnly_cases _ _ hi; cases hc.2
      · have hc := xCrashOnly_cases _ _ hi; cases hc.2
      · rcases hi with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;> (have hc := xCrashOnly_cases _ _ he; cases hc.2)
      · rcases hi with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;> (have hc := xCrashOnly_cases _ _ he; cases hc.2)
    · show BudgetsMet xCrashOnly (fun _ => none)
      intro d b hb
      cases hb
    · show Required xCrashOnly
      exact required_ofList _ _ rfl
    · show LockExclusive xCrashOnly
      exact exclusive_ofList _ _ rfl
    · show ReadsFromReal xCrashOnly
      exact readsFromReal_ofList _ _ rfl
  · show ¬ CrashConsistent xCrashOnly (fun _ => false) true
    intro hc
    have hd : xCrashOnly.DurableImage 0 (fun _ => 0) true :=
      fun _ => Or.inr ⟨rfl, fun u _ hb _ => absurd (xCrashOnly_hb u 0 hb) (Nat.not_lt_zero u)⟩
    exact Bool.false_ne_true (hc 0 (Or.inl rfl) _ hd)

/-- The crash-only run keeps every further leg under the neutral parameters with no recovery. -/
theorem xCrashOnly_crashScoped : CrashScoped xCrashOnly (fun _ => false) none := by
  constructor
  · intro i e c h hi _ _ a size owner label kind purpose hcr
    rcases hcr with ⟨c', dur, _, _, heq⟩ | ⟨c', dur, _, _, _, heq⟩ <;>
      cases (xCrashOnly_cases a _ heq).2
  · intro a b s g o l k p bn n _ hd _ _
    cases hd

theorem extra_xCrashOnly : ∀ j, j < 20 →
    (bExtraList xCrashOnly (BParams.neutral (some 0) (fun _ => none) (fun _ => false))).getD j True := by
  exact extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) (sharesConfined_of rfl)
    (typed_of rfl) (askOnce_of rfl) (spawnOnce_of rfl rfl rfl) (lockRanked_of rfl)
    (erasesOrdered_of rfl rfl rfl rfl) xCrashOnly_crashScoped (switchesDeclared_of rfl)
    (fun _ => outsideCleared_of rfl rfl _) (faithfulB_of rfl) (joinEnded_of rfl) (lockFifo_of rfl)
    (preemptSilent_of_noPreempt xCrashOnly_wf rfl)

end Gabbro.Core.Axiomatic
