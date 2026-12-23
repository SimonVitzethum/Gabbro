module

public import Core.Trusted.Proofs.Axiomatic.Extra.Cell
public import Core.Trusted.Proofs.Axiomatic.Extra.Lock
public import Core.Trusted.Proofs.Axiomatic.Extra.CrashChecks
import Init.Omega
import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.Axiomatic.Extra.New.PreemptSilent

/-
  The last two legs of B beyond the nineteen guarantees, each broken by a run that keeps every other leg:
  context `0` spawns context `1`, creates a cell and shares it with context `1`, which reads it while context
  `0` erases it with nothing ordering the two; and context `0` creates a cell, the machine crashes, and the
  context writes the cell of the earlier start.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The read of context `1` in the erase run. -/
def eR1 : Event := ⟨1, .write, 0, .na, 0, none, 1, 0, 0⟩

/-- The erase run. -/
def evsEr : List Ev :=
  [.spawn 0 1 0, .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0, .share 0 1 hC 0, .access hC eR1 none 0,
    .erase 0 hC]

def xEr : Execution := Execution.ofList evsEr (fun _ => 0)

theorem xEr_cases : ∀ i (e : Ev), xEr.event i = some e →
    (i = 0 ∧ e = .spawn 0 1 0) ∨ (i = 1 ∧ e = .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) ∨
      (i = 2 ∧ e = .share 0 1 hC 0) ∨ (i = 3 ∧ e = .access hC eR1 none 0) ∨ (i = 4 ∧ e = .erase 0 hC) := by
  intro i e h
  have h' : evsEr[i]? = some e := h
  have hlt : i < 5 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · exact Or.inl ⟨rfl, (Option.some.inj h').symm⟩
  · exact Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (Option.some.inj h').symm⟩)))

theorem xEr_sw : ∀ i j, Sw xEr i j → i < j := by
  intro i j hs
  rcases hs with ⟨_, _, _, _, _, _, _, _, hi, _, hw, hrf⟩ | ⟨hlt, _⟩ | ⟨_, _, _, _, hlt, _, _, _, _⟩ | ⟨_, _, _, hi, _⟩ | ⟨hlt, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, hlt, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hlt, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlt, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hlt, _, _, _⟩ |
      ⟨_, _, _, hp, -⟩ | ⟨_, _, _, _, _, hpdr⟩ | ⟨_, _, _, _, _, _, _, _, hlt, _⟩
  · rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    exact hrf.2.2.2.2
  · exact hlt
  · exact hlt
  · rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact hlt
  · exact hlt
  · exact hlt
  · exact hlt
  · exact hlt

  · exact hp.2.2.2.1
  · exact hpdr.2.2.2.1
  · exact hlt

theorem xEr_hb : ∀ a b, Hb xEr a b → a < b := fun _ _ h => hb_forward_of (ofList_po_forward _ _) xEr_sw h

theorem xEr_hb12 : Hb xEr 1 2 := Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem xEr_hb14 : Hb xEr 1 4 := Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem xEr_hb23 : Hb xEr 2 3 :=
  Hb.sw (Or.inr (Or.inl ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨0, 1, hC, _, _, rfl, rfl, rfl, rfl⟩)))⟩))

theorem xEr_noEnds : ∀ f base gen, ¬ xEr.Ends f base gen := by
  intro f base gen hE
  rcases hE with ⟨_, _, _, _, heq, _⟩ | ⟨_, _, _, heq, _⟩ | ⟨_, _, _, heq, _⟩ <;>
    rcases xEr_cases f _ heq with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

theorem xEr_noLoses : ∀ c h l, ¬ xEr.Loses c h l := by
  intro c h l hL
  rcases hL with ⟨_, _, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, heq, -, -⟩ | ⟨_, heq⟩ | heq | heq | heq | ⟨_, _, _, heq⟩ | ⟨d, _, heq⟩ <;>
    rcases xEr_cases l _ heq with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

theorem xEr_live (i : Nat) (hi : Hb xEr 1 i) : xEr.LiveAt i 0 0 :=
  ⟨1, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, hi, noCrashBetween_ofList rfl, fun f hf => (xEr_noEnds f 0 0 hf).elim⟩

theorem xEr_holds0 (i : Nat) (hi : Hb xEr 1 i) : xEr.Holds 0 hC i :=
  ⟨1, hi, Or.inl ⟨1, 0, 0, .data, 0, 0, _, _, rfl, rfl⟩, fun l _ _ hl => xEr_noLoses _ _ _ hl⟩

/-- The program started context `1` before its access. -/
theorem xEr_started : xEr.StartedAt 1 3 := by
  refine Or.inr ⟨0, 0, 0, rfl, by omega, fun k _ _ => ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
    rcases xEr_cases k _ h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- Nothing happens after the read of context `1`. -/
theorem xEr_noHb2 : ∀ a b, Hb xEr a b → a = 3 → False := by
  intro a b hb
  induction hb with
  | @po i j h =>
    intro hi
    subst hi
    obtain ⟨hlt, x, y, hx, hy, hc, _, _⟩ := h
    rcases xEr_cases 3 x hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
    · omega
    · omega
    · omega
    · rcases xEr_cases j y hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
      · cases hc
      · cases hc
      · cases hc
      · omega
      · cases hc
    · omega
  | @sw i j h =>
    intro hi
    subst hi
    rcases h with ⟨_, _, _, _, _, _, _, _, hx, _, hw, hrf⟩ | ⟨_, hh⟩ | ⟨_, _, _, _, _, hx, _⟩ | ⟨_, _, _, hx, _⟩ |
      ⟨_, ⟨_, _, _, _, _, hy, _⟩ | ⟨_, _, _, _, _, hx, _⟩⟩ | ⟨_, _, _, _, _, _, _, hx, hy, _, _, _, _⟩ |
      ⟨_, _, _, _, _, hx, hy, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, hx, hy, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, hx, hy, _, _, _, _⟩ | ⟨_, _, _, hp, hy⟩ | ⟨_, _, _, hx, hy, _⟩ |
      ⟨_, _, _, _, _, _, hx, _, _, _⟩
    · rcases xEr_cases 3 _ hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ | ⟨h, _⟩
      · omega
      · omega
      · omega
      · cases heq
        cases hrf.1
      · omega
    · rcases hh with ⟨_, _, _, _, hx, hy, _⟩ | ⟨_, _, _, _, _, _, hx, hy, _⟩ | ⟨⟨_, hx⟩, hy⟩ |
        ⟨_, _, _, _, _, hx, hy, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hx, _⟩ | ⟨_, _, _, hx, hy, _⟩ |
        ⟨hx, _, hy⟩ | ⟨_, _, _, hx, hy⟩
      all_goals first
        | (rcases xEr_cases 3 _ hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ | ⟨h, _⟩ <;> first | omega | cases heq
           done)
        | (rcases hy with hy | hy <;> rcases xEr_cases j _ hy with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> (first | cases heq | simp only [reduceCtorEq] at heq))
        | (rcases hx with hx | hx <;> rcases xEr_cases 3 _ hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ | ⟨h, _⟩ <;> (first | omega | cases heq | simp only [reduceCtorEq] at heq))
        | (rcases xEr_cases _ _ hy with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> first | omega | cases heq)
    · rcases xEr_cases 3 _ hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ | ⟨h, _⟩ <;> first | omega | cases heq
    · rcases xEr_cases 3 _ hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ | ⟨h, _⟩ <;> first | omega | cases heq
    · rcases xEr_cases _ _ hy with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xEr_cases 3 _ hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ | ⟨h, _⟩ <;> first | omega | cases heq
    · rcases xEr_cases _ _ hy with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xEr_cases 3 _ hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ | ⟨h, _⟩ <;> first | omega | cases heq
    · rcases xEr_cases 3 _ hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ | ⟨h, _⟩ <;> first | omega | cases heq
    · rcases xEr_cases 3 _ hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ | ⟨h, _⟩ <;> first | omega | cases heq
    · rcases xEr_cases 3 _ hp.1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ | ⟨h, _⟩ <;> first | omega | cases heq
    · rcases xEr_cases 3 _ hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ | ⟨h, _⟩ <;> first | omega | cases heq
    · rcases xEr_cases 3 _ hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ | ⟨h, _⟩ <;> first | omega | cases heq
  | trans _ _ ih1 _ => exact ih1

theorem xEr_temporal : Temporal xEr := by
  refine ⟨fun i ev c h hi hu => ?_, fun i c key dest hi => ?_,
    fun i c key nl v purpose algo dur nf hi => ?_, fun f g base gen hf _ => (xEr_noEnds f base gen hf).elim,
    fun a b base s1 s2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb => ?_, fun i l w hh e hi _ => ?_, fun i l hi => ?_, ⟨fun i hh e v hi => ?_, fun i hh e v w hi _ => ?_⟩⟩
  · rcases xEr_cases i _ hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hu : False).elim
    · exact (hu : False).elim
    · exact (hu : False).elim
    · obtain ⟨rfl, rfl⟩ := hu
      refine Or.inl ?_
      exact ⟨⟨2, xEr_hb23, Or.inr (Or.inr (Or.inr (Or.inl ⟨0, 0, rfl⟩))), fun l h1 h2 _ => by
        have := xEr_hb _ _ h1
        have := xEr_hb _ _ h2
        omega⟩, xEr_live 3 (Hb.trans xEr_hb12 xEr_hb23)⟩
    · obtain ⟨rfl, rfl⟩ := hu
      exact Or.inl ⟨xEr_holds0 4 xEr_hb14, xEr_live 4 xEr_hb14⟩
  · rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases ha with ⟨c, dur, _, _, ha⟩ | ⟨c, dur, _, _, _, ha⟩ <;>
      rcases hb with ⟨c', dur', _, _, hb⟩ | ⟨c', dur', _, _, _, hb⟩
    all_goals
      rcases xEr_cases a _ ha with ⟨_, heq⟩ | ⟨h1, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      · cases heq
      · rcases xEr_cases b _ hb with ⟨_, heq⟩ | ⟨h2, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
        · cases heq
        · omega
        all_goals cases heq
      all_goals cases heq

  · rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

theorem xEr_guarantees {o : Gabbro.Core.Ref.Ctx → Bool} : ∀ j, j < guaranteeCount →
    (GuaranteeList xEr (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) o true)[j]! := by
  intro j hj
  have hj' : j < 19 := hj
  interval_cases j
  · exact ofList_wf _ _ xEr_sw
  · show Spatial xEr
    refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
    · intro i h e a d hi
      rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩ <;> cases heq
      exact ⟨fun _ => rfl, by show (0 : Nat) < 2 ^ 64; omega, 1, 1, 0, 0, .data, 0,
        Or.inl ⟨0, 0, _, _, rfl⟩, le_rfl, (by show (0:ℕ) < 0 + 1; omega), (by omega),
        (by show (0 : Nat) + 1 ≤ 2 ^ 64; omega), fun _ h => by cases h⟩
    · intro i h e hi
      rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact xEr_temporal
  · show Disjoint xEr
    refine ⟨?_, ?_⟩
    · intro a b s g o l k p ha
      rcases ha with ⟨c, dur, _, _, ha⟩ | ⟨c, dur, _, _, _, ha⟩ <;>
        rcases xEr_cases a _ ha with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      · cases heq
      · cases heq
        exact ⟨by omega, by omega⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
    · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne
      rcases ha with ⟨c, dur, _, _, ha⟩ | ⟨c, dur, _, _, _, ha⟩ <;>
        rcases hb with ⟨c', dur', _, _, hb⟩ | ⟨c', dur', _, _, _, hb⟩
      all_goals
        rcases xEr_cases a _ ha with ⟨_, heq⟩ | ⟨h1, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
        · cases heq
        · rcases xEr_cases b _ hb with ⟨_, heq⟩ | ⟨h2, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
          · cases heq
          · exact absurd (h1.trans h2.symm) hne
          all_goals cases heq
        all_goals cases heq
  · show RaceFree xEr
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hc
      rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩ <;> cases heq
      rcases xEr_cases j _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩ <;> cases heq
      exact (hc rfl).elim
    · intro i j h e a d l w hh ee _ hdrain _ _ _
      rcases xEr_cases j _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j l w hh ee h e a d hdrain _ _ _
      rcases xEr_cases i _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d h' e' v w hi hj _ _ _
      rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      all_goals cases heq
      rcases xEr_cases j _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h' e' v w h e a d hi _ _ _ _
      rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show Current xEr
    refine ⟨fun i h e a d hi => ?_, fun i c m ch r a hi => ?_, fun i c d h a shp hi => ?_⟩ <;>
      rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show NoLeak xEr
    refine noLeak_of_held ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h shp hi
      rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h shp hi
      rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c₀ c hsx l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show Confined xEr
    intro i c d h a shp hi
    rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show LockDiscipline xEr
    refine ⟨fun i c l rank hi => ?_, fun i c l hi => ?_⟩ <;>
      rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show AskProvenance xEr
    intro i e a c m he hcite _
    rcases xEr_cases i _ he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hcite
  · show ConstTime xEr (some 0)
    intro i c a b dur fa fb told n hi
    rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show NoDownFlow xEr (fun ch => ch)
    intro i c m ch r a hi
    rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show CryptoHygiene xEr
    refine ⟨fun i h e a d hi n size owner label purpose hc => ?_, fun i c key nonce purpose algo d hc hi => ?_,
      fun i c key dest hi => ?_, fun i c a b dur fa fb told hi => ?_,
      fun i c key dest j h e a d hi => ?_, fun i c key dest j c' a b dur fa fb told hi => ?_,
      ⟨⟨fun i c key dest j c' hh hi => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩⟩
    · rcases hc with ⟨c, dur, _, _, hn⟩ | ⟨c, dur, _, _, _, hn⟩ <;>
        rcases xEr_cases n _ hn with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        first | (simp only [Ev.alloc.injEq, reduceCtorEq, and_false, false_and] at heq) | cases heq
    · rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    all_goals rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show Erasure xEr o
    refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_, fun i h hend => ?_, fun i h hend => ?_⟩
    · rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        rcases xEr_cases i _ he with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        rcases xEr_cases i _ he with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show BudgetsMet xEr (fun _ => none)
    intro d b hb
    cases hb
  · exact required_ofList _ _ rfl
  · exact crash_ofList _ _ rfl
  · exact exclusive_ofList _ _ rfl
  · exact readsFromReal_ofList _ _ rfl

theorem xEr_sharesConfined : SharesConfined xEr := by
  intro i c d h shp hi
  rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  exact ⟨xEr_holds0 2 xEr_hb12, xEr_live 2 xEr_hb12⟩

def PEr : BParams := BParams.neutral (some 0) (fun _ => none) (fun _ => true)

theorem extraEr : ∀ j, j < 20 → j + 19 ≠ 32 → (bExtraList xEr PEr).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_of rfl rfl _ | exact xEr_sharesConfined | exact holdWithin_none _
    | exact releasesDeclared_all _ (Nat.le_of_ble_eq_true rfl) | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl rfl
    | exact lockRanked_of rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact faithfulB_of rfl | exact joinEnded_of rfl
    | exact lockFifo_of rfl | exact preemptSilent_of_noPreempt (ofList_wf _ _ xEr_sw) rfl | exact (hne rfl).elim

/-- No device is compromised in the erase run. -/
theorem xEr_notTaken {c j : Nat} : ¬ xEr.TakenOver c j := by
  rintro ⟨k, _, _, _, hk, _⟩
  rcases xEr_cases k _ hk with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

theorem indepEr : (∀ j, j < bLegCount → j ≠ 32 → (bFullList xEr PEr).getD j True) ∧
    ¬ (bFullList xEr PEr).getD 32 True := by
  refine ⟨bFull_of (fun j hj _ => xEr_guarantees j hj) extraEr, fun h => ?_⟩
  have h' : ErasesOrdered xEr := h
  rcases h'.1 3 4 hC eR1 none 0 0 hC rfl rfl xEr_started xEr_notTaken rfl rfl with hb | hb
  · exact xEr_noHb2 3 4 hb rfl
  · exact absurd (xEr_hb _ _ hb) (by omega)

/-- The crash-scope run: the cell run, under a declared durable region of two words that its cell of one word
    overlaps without being it. -/
def xCr : Execution := xCell 0 0 (fun _ => some (0, 1))

def PCr : BParams := { BParams.neutral (some 0) (fun _ => some 0) (fun _ => true) with dur := some (0, 2) }

theorem extraCr : ∀ j, j < 20 → j + 19 ≠ 33 → (bExtraList xCr PCr).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_of rfl rfl _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ (Nat.le_of_ble_eq_true rfl) | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl rfl rfl rfl
    | exact switchesDeclared_of rfl | exact faithfulB_of rfl | exact joinEnded_of rfl
    | exact lockFifo_of rfl | exact preemptSilent_of_noPreempt xCell_wf rfl | exact (hne rfl).elim

theorem indepCr : (∀ j, j < bLegCount → j ≠ 33 → (bFullList xCr PCr).getD j True) ∧
    ¬ (bFullList xCr PCr).getD 33 True := by
  refine ⟨bFull_of (fun j hj _ => xCell_guarantees j hj) extraCr, fun h => ?_⟩
  have h' : CrashScoped xCr (fun _ => false) (some (0, 2)) := h
  have := (h'.2 0 0 1 0 0 0 .data 0 0 2 (Or.inl ⟨0, 0, _, _, rfl⟩) rfl (by omega) (by omega)).2
  omega

end Gabbro.Core.Axiomatic
