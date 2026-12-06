module

public import Core.Trusted.Proofs.Axiomatic.Extra.Cell
public import Core.Trusted.Proofs.Axiomatic.Extra.Lock
import Init.Omega
import Mathlib.Tactic.IntervalCases

/-
  The last two legs of B beyond the twenty guarantees, each broken by a run that keeps every other leg:
  context `0` creates a cell and shares it with context `1`, which reads it while context `0` erases it with
  nothing ordering the two; and context `0` creates a cell, the machine crashes, and the context writes the
  cell of the earlier start.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The read of context `1` in the erase run. -/
def eR1 : Event := ⟨1, .read, 0, .na, 0, none, 1, 0, 0⟩

/-- The erase run. -/
def evsEr : List Ev :=
  [.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)), .share 0 1 hC, .access hC eR1 none 0, .erase 0 hC]

def xEr : Execution := Execution.ofList evsEr (fun _ => 0)

theorem xEr_cases : ∀ i (e : Ev), xEr.event i = some e →
    (i = 0 ∧ e = .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1))) ∨ (i = 1 ∧ e = .share 0 1 hC) ∨
      (i = 2 ∧ e = .access hC eR1 none 0) ∨ (i = 3 ∧ e = .erase 0 hC) := by
  intro i e h
  have h' : evsEr[i]? = some e := h
  have hlt : i < 4 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · exact Or.inl ⟨rfl, (Option.some.inj h').symm⟩
  · exact Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, (Option.some.inj h').symm⟩))

theorem xEr_sw : ∀ i j, Sw xEr i j → i < j := by
  intro i j hs
  rcases hs with ⟨_, _, _, _, _, _, _, _, hi, _, hw, _⟩ | ⟨hlt, _⟩ | ⟨_, _, _, _, hi, _⟩ | ⟨_, _, hi, _⟩
  · rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    cases hw
  · exact hlt
  · rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

theorem xEr_hb : ∀ a b, Hb xEr a b → a < b := fun _ _ h => hb_forward_of (ofList_po_forward _ _) xEr_sw h

theorem xEr_hb01 : Hb xEr 0 1 := Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem xEr_hb03 : Hb xEr 0 3 := Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem xEr_hb12 : Hb xEr 1 2 :=
  Hb.sw (Or.inr (Or.inl ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, 1, hC, _, rfl, rfl, rfl⟩))))⟩))

theorem xEr_noEnds : ∀ f base gen, ¬ xEr.Ends f base gen := by
  intro f base gen hE
  rcases hE with ⟨_, _, _, heq, _⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩ <;>
    rcases xEr_cases f _ heq with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

theorem xEr_noLoses : ∀ c h l, ¬ xEr.Loses c h l := by
  intro c h l hL
  rcases hL with ⟨_, _, heq⟩ | ⟨_, heq⟩ | heq | heq | ⟨_, heq⟩ | heq <;>
    rcases xEr_cases l _ heq with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

theorem xEr_live (i : Nat) (hi : Hb xEr 0 i) : xEr.LiveAt i 0 0 :=
  ⟨0, 1, 0, 0, .data, 0, ⟨0, 0, _, rfl⟩, hi, fun f hf => (xEr_noEnds f 0 0 hf).elim⟩

theorem xEr_holds0 (i : Nat) (hi : Hb xEr 0 i) : xEr.Holds 0 hC i :=
  ⟨0, hi, Or.inl ⟨1, 0, 0, .data, 0, 0, _, rfl, rfl, rfl⟩, fun l _ _ hl => xEr_noLoses _ _ _ hl⟩

/-- Nothing happens after the read of context `1`. -/
theorem xEr_noHb2 : ∀ a b, Hb xEr a b → a = 2 → False := by
  intro a b hb
  induction hb with
  | @po i j h =>
    intro hi
    subst hi
    obtain ⟨hlt, x, y, hx, hy, hc, _, _⟩ := h
    rcases xEr_cases 2 x hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
    · omega
    · omega
    · rcases xEr_cases j y hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
      · cases hc
      · cases hc
      · omega
      · cases hc
    · omega
  | @sw i j h =>
    intro hi
    subst hi
    rcases h with ⟨_, _, _, _, _, _, _, _, hx, _, hw, _⟩ | ⟨_, hh⟩ | ⟨_, _, _, _, hx, _⟩ | ⟨_, _, hx, _⟩
    · rcases xEr_cases 2 _ hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ | ⟨h, _⟩
      · omega
      · omega
      · cases heq
        cases hw
      · omega
    · rcases hh with ⟨_, _, _, _, hx, hy, _⟩ | ⟨_, _, _, hx, hy⟩ | ⟨_, _, _, _, _, hx, hy, _⟩ | ⟨⟨_, hx⟩, hy⟩ |
        ⟨_, _, _, _, hx, hy, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hx, _⟩ | ⟨_, _, _, hx, hy, _⟩ |
        ⟨hx, _, hy⟩ | ⟨_, _, _, hx, hy⟩
      all_goals first
        | (rcases xEr_cases 2 _ hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ | ⟨h, _⟩ <;> first | omega | cases heq
           done)
        | (rcases xEr_cases j _ hy with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
           done)
    · rcases xEr_cases 2 _ hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ | ⟨h, _⟩ <;> first | omega | cases heq
    · rcases xEr_cases 2 _ hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ | ⟨h, _⟩ <;> first | omega | cases heq
  | trans _ _ ih1 _ => exact ih1

theorem xEr_temporal : Temporal xEr := by
  refine ⟨fun i ev c h hi hu => ?_, fun f g base gen hf _ => (xEr_noEnds f base gen hf).elim,
    fun a b base s1 s2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb => ?_⟩
  · rcases xEr_cases i _ hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hu : False).elim
    · exact (hu : False).elim
    · obtain ⟨rfl, rfl⟩ := hu
      exact ⟨⟨1, xEr_hb12, Or.inr (Or.inr (Or.inl ⟨0, rfl⟩)), fun l h1 h2 _ => by
        have := xEr_hb _ _ h1
        have := xEr_hb _ _ h2
        omega⟩, xEr_live 2 (Hb.trans xEr_hb01 xEr_hb12)⟩
    · obtain ⟨rfl, rfl⟩ := hu
      exact ⟨xEr_holds0 3 xEr_hb03, xEr_live 3 xEr_hb03⟩
  · obtain ⟨_, _, _, ha⟩ := ha
    obtain ⟨_, _, _, hb⟩ := hb
    rcases xEr_cases a _ ha with ⟨h1, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
    · rcases xEr_cases b _ hb with ⟨h2, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      · omega
      all_goals cases heq
    all_goals cases heq

theorem xEr_guarantees : ∀ j, j < guaranteeCount →
    (GuaranteeList xEr (some 0) (fun _ => none) (fun _ => true))[j]! := by
  intro j hj
  have hj' : j < 20 := hj
  interval_cases j
  · exact ofList_wf _ _ xEr_sw
  · show Spatial xEr
    intro i h e a d hi
    rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    exact ⟨fun hw => (by cases hw), 0, 1, 0, 0, .data, 0, ⟨0, 0, _, rfl⟩, le_rfl, (by show (0:ℕ) < 0 + 1; omega)⟩
  · exact xEr_temporal
  · show Disjoint xEr
    intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne
    obtain ⟨_, _, _, ha⟩ := ha
    obtain ⟨_, _, _, hb⟩ := hb
    rcases xEr_cases a _ ha with ⟨h1, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
    · rcases xEr_cases b _ hb with ⟨h2, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      · exact absurd (h1.trans h2.symm) hne
      all_goals cases heq
    all_goals cases heq
  · show RaceFree xEr
    intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hc
    rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩ <;> cases heq
    rcases xEr_cases j _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩ <;> cases heq
    exact (hc rfl).elim
  · show Current xEr
    refine ⟨fun i h e a d hi => ?_, fun i c m ch r a hi => ?_, fun i c d h a hi => ?_⟩ <;>
      rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show NoLeak xEr
    intro i c h hi
    rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show Confined xEr
    intro i c d h a hi
    rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show RightsShrink xEr
    intro i c h r hi
    rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show LockDiscipline xEr
    refine ⟨fun i c l rank hi => ?_, fun i c l hi => ?_⟩ <;>
      rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show AskProvenance xEr
    intro i e a c m he hcite _
    rcases xEr_cases i _ he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hcite
  · show ConstTime xEr (some 0)
    intro i c a b dur n hi
    rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show NoDownFlow xEr
    intro i c m ch r a hi
    rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show CryptoHygiene xEr
    refine ⟨fun i h e a d hi n size owner label purpose hc => ?_, fun i c key nonce purpose algo d hi => ?_,
      fun i c key dest hi => ?_⟩
    · obtain ⟨_, _, _, hn⟩ := hc
      rcases xEr_cases n _ hn with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        first | (simp only [Ev.alloc.injEq, reduceCtorEq, and_false, false_and] at heq) | cases heq
    all_goals rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show Erasure xEr
    intro i c d' hi
    rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show BudgetsMet xEr (fun _ => none)
    intro d b hb
    cases hb
  · exact required_ofList _ _ rfl
  · exact crash_ofList _ _ rfl
  · exact exclusive_ofList _ _ rfl
  · exact readsFromReal_ofList _ _ rfl

theorem xEr_sharesConfined : SharesConfined xEr := by
  intro i c d h hi
  rcases xEr_cases i _ hi with ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  exact ⟨xEr_holds0 1 xEr_hb01, xEr_live 1 xEr_hb01⟩

def PEr : BParams := BParams.neutral (some 0) (fun _ => none) (fun _ => true)

theorem extraEr : ∀ j, j < 15 → j + 20 ≠ 33 → (bExtraList xEr PEr).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_none _ _ | exact xEr_sharesConfined | exact holdWithin_none _
    | exact releasesDeclared_all _ | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl
    | exact lockRanked_of rfl | exact crashScoped_noCrash rfl
    | exact (hne rfl).elim

theorem indepEr : (∀ j, j < bLegCount → j ≠ 33 → (bFullList xEr PEr).getD j True) ∧
    ¬ (bFullList xEr PEr).getD 33 True := by
  refine ⟨bFull_of (fun j hj _ => xEr_guarantees j hj) extraEr, fun h => ?_⟩
  have h' : ErasesOrdered xEr := h
  rcases h' 2 3 hC eR1 none 0 0 hC rfl rfl rfl rfl with hb | hb
  · exact xEr_noHb2 2 3 hb rfl
  · exact absurd (xEr_hb _ _ hb) (by omega)

/-- The crash run: a cell, a crash, and a write of the earlier start's cell. -/
def evsCr : List Ev := [.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)), .crash, .access hC (eW 0) none 0]

def xCr : Execution := Execution.ofList evsCr (fun _ => 0)

theorem xCr_cases : ∀ i (e : Ev), xCr.event i = some e →
    (i = 0 ∧ e = .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1))) ∨ (i = 1 ∧ e = .crash) ∨
      (i = 2 ∧ e = .access hC (eW 0) none 0) := by
  intro i e h
  have h' : evsCr[i]? = some e := h
  have hlt : i < 3 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · exact Or.inl ⟨rfl, (Option.some.inj h').symm⟩
  · exact Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩)
  · exact Or.inr (Or.inr ⟨rfl, (Option.some.inj h').symm⟩)

theorem xCr_sw : ∀ i j, Sw xCr i j → i < j := by
  intro i j hs
  rcases hs with ⟨_, _, _, _, _, _, _, _, _, hj, _, _, _, hrf⟩ | ⟨hlt, _⟩ | ⟨_, _, _, _, hi, _⟩ | ⟨_, _, hi, _⟩
  · rcases xCr_cases j _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    cases hrf
  · exact hlt
  · rcases xCr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xCr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

theorem xCr_hb : ∀ a b, Hb xCr a b → a < b := fun _ _ h => hb_forward_of (ofList_po_forward _ _) xCr_sw h

theorem xCr_hb02 : Hb xCr 0 2 := Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem xCr_noEnds : ∀ f base gen, ¬ xCr.Ends f base gen := by
  intro f base gen hE
  rcases hE with ⟨_, _, _, heq, _⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩ <;>
    rcases xCr_cases f _ heq with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

theorem xCr_guarantees : ∀ j, j < guaranteeCount →
    (GuaranteeList xCr (some 0) (fun _ => none) (fun _ => true))[j]! := by
  intro j hj
  have hj' : j < 20 := hj
  interval_cases j
  · exact ofList_wf _ _ xCr_sw
  · show Spatial xCr
    intro i h e a d hi
    rcases xCr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    exact ⟨fun _ => rfl, 0, 1, 0, 0, .data, 0, ⟨0, 0, _, rfl⟩, le_rfl, (by show (0:ℕ) < 0 + 1; omega)⟩
  · show Temporal xCr
    refine ⟨fun i ev c h hi hu => ?_, fun f g base gen hf _ => (xCr_noEnds f base gen hf).elim,
      fun a b base s1 s2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb => ?_⟩
    · rcases xCr_cases i _ hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hu : False).elim
      · exact (hu : False).elim
      · obtain ⟨rfl, rfl⟩ := hu
        refine ⟨⟨0, xCr_hb02, Or.inl ⟨1, 0, 0, .data, 0, 0, _, rfl, rfl, rfl⟩, fun l _ _ hl => ?_⟩,
          ⟨0, 1, 0, 0, .data, 0, ⟨0, 0, _, rfl⟩, xCr_hb02, fun f hf => (xCr_noEnds f 0 0 hf).elim⟩⟩
        rcases hl with ⟨_, _, heq⟩ | ⟨_, heq⟩ | heq | heq | ⟨_, heq⟩ | heq <;>
          rcases xCr_cases l _ heq with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · obtain ⟨_, _, _, ha⟩ := ha
      obtain ⟨_, _, _, hb⟩ := hb
      rcases xCr_cases a _ ha with ⟨h1, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      · rcases xCr_cases b _ hb with ⟨h2, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
        · omega
        all_goals cases heq
      all_goals cases heq
  · show Disjoint xCr
    intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne
    obtain ⟨_, _, _, ha⟩ := ha
    obtain ⟨_, _, _, hb⟩ := hb
    rcases xCr_cases a _ ha with ⟨h1, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
    · rcases xCr_cases b _ hb with ⟨h2, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      · exact absurd (h1.trans h2.symm) hne
      all_goals cases heq
    all_goals cases heq
  · show RaceFree xCr
    intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hc
    rcases xCr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
    rcases xCr_cases j _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
    exact (hc rfl).elim
  · show Current xCr
    refine ⟨fun i h e a d hi => ?_, fun i c m ch r a hi => ?_, fun i c d h a hi => ?_⟩ <;>
      rcases xCr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show NoLeak xCr
    intro i c h hi
    rcases xCr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show Confined xCr
    intro i c d h a hi
    rcases xCr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show RightsShrink xCr
    intro i c h r hi
    rcases xCr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show LockDiscipline xCr
    refine ⟨fun i c l rank hi => ?_, fun i c l hi => ?_⟩ <;>
      rcases xCr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show AskProvenance xCr
    intro i e a c m he hcite _
    rcases xCr_cases i _ he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hcite
  · show ConstTime xCr (some 0)
    intro i c a b dur n hi
    rcases xCr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show NoDownFlow xCr
    intro i c m ch r a hi
    rcases xCr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show CryptoHygiene xCr
    refine ⟨fun i h e a d hi n size owner label purpose hc => ?_, fun i c key nonce purpose algo d hi => ?_,
      fun i c key dest hi => ?_⟩
    · obtain ⟨_, _, _, hn⟩ := hc
      rcases xCr_cases n _ hn with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        first | (simp only [Ev.alloc.injEq, reduceCtorEq, and_false, false_and] at heq) | cases heq
    all_goals rcases xCr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show Erasure xCr
    intro i c d' hi
    rcases xCr_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · show BudgetsMet xCr (fun _ => none)
    intro d b hb
    cases hb
  · exact required_ofList _ _ rfl
  · show CrashConsistent xCr (fun _ => true)
    intro _ _ _ _
    rfl
  · exact exclusive_ofList _ _ rfl
  · exact readsFromReal_ofList _ _ rfl

def PCr : BParams := BParams.neutral (some 0) (fun _ => none) (fun _ => true)

theorem extraCr : ∀ j, j < 15 → j + 20 ≠ 34 → (bExtraList xCr PCr).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_none _ _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl
    | exact (hne rfl).elim

theorem indepCr : (∀ j, j < bLegCount → j ≠ 34 → (bFullList xCr PCr).getD j True) ∧
    ¬ (bFullList xCr PCr).getD 34 True := by
  refine ⟨bFull_of (fun j hj _ => xCr_guarantees j hj) extraCr, fun h => ?_⟩
  have h' : CrashScoped xCr (fun _ => false) none := h
  rcases h' 2 _ 0 hC rfl ⟨rfl, rfl⟩ rfl 0 1 0 0 .data 0 ⟨0, 0, _, rfl⟩ with hn | ⟨b, n, hd, _⟩
  · exact hn ⟨1, rfl, Hb.sw (Or.inr (Or.inl ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨_, rfl⟩, rfl⟩)))⟩)),
      Hb.sw (Or.inr (Or.inl ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, _, rfl⟩)))))))⟩))⟩
  · cases hd

end Gabbro.Core.Axiomatic
