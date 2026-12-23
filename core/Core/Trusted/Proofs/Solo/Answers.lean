module

public import Core.Trusted.Proofs.Solo.Events
public import Core.Trusted.Axiomatic.FlowB

/-
  The events a context still has before it (`Left`), and what the steps of the others leave in the shadow of the
  program: every answer it names, and none of theirs.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {n : Nat} {evs rest : List (Nat × Ev)}

/-- The events of context `c` from `n` on are `evs`, in their order. -/
structure Left (x : Execution) (c : Ctx) (n : Nat) (evs : List (Nat × Ev)) : Prop where
  le : n ≤ x.size
  is : ∀ q ∈ evs, n ≤ q.1 ∧ x.event q.1 = some q.2 ∧ q.2.Of c
  sorted : evs.Pairwise fun p q => p.1 < q.1
  all : ∀ i e, n ≤ i → x.event i = some e → e.Of c → (i, e) ∈ evs

theorem Execution.EventsOf.left (hw : x.WellFormed) (h : x.EventsOf c evs) : Left x c 0 evs :=
  ⟨Nat.zero_le _, fun q hq => ⟨Nat.zero_le _, h.2.1 q hq⟩, h.sorted hw, fun i e _ he hc => h.1 i e he hc⟩

/-- The context does nothing before the next event of the list. -/
theorem Left.next (hw : x.WellFormed) (h : Left x c n evs) : n ≤ nextIndex x evs ∧ Left x c (nextIndex x evs) evs ∧
    ∀ k e, n ≤ k → k < nextIndex x evs → x.event k = some e → ¬ e.Of c := by
  have hm : n ≤ nextIndex x evs ∧ nextIndex x evs ≤ x.size ∧ ∀ p ∈ evs, nextIndex x evs ≤ p.1 := by
    cases evs with
    | nil => exact ⟨h.le, Nat.le_refl _, fun p hp => by cases hp⟩
    | cons p evs =>
      obtain ⟨h2, h3, -⟩ := h.is p List.mem_cons_self
      refine ⟨h2, Nat.le_of_lt (hw.lt_size h3), fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.mp h.sorted).1 q hq)
  exact ⟨hm.1, ⟨hm.2.1, fun q hq => ⟨hm.2.2 q hq, (h.is q hq).2⟩, h.sorted,
    fun i e hi => h.all i e (Nat.le_trans hm.1 hi)⟩,
    fun k e hk hk' he hc => absurd (hm.2.2 _ (h.all k e hk he hc)) (Nat.not_le.mpr hk')⟩

/-- What is left after some events and one more. -/
theorem Left.drop (hw : x.WellFormed) {l : List (Nat × Ev)} {k : Nat} {e : Ev} (h : Left x c n (l ++ (k, e) :: rest)) :
    n ≤ k ∧ x.event k = some e ∧ Left x c (k + 1) rest := by
  obtain ⟨h1, h2, -⟩ := h.is (k, e) (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨-, h3, h4⟩ := List.pairwise_append.mp h.sorted
  obtain ⟨h5, h6⟩ := List.pairwise_cons.mp h3
  refine ⟨h1, h2, hw.lt_size h2, fun q hq => ⟨h5 q hq, (h.is q (List.mem_append_right _
    (List.mem_cons_of_mem _ hq))).2⟩, h6, fun i e' hi he hc => ?_⟩
  rcases List.mem_append.mp (h.all i e' (Nat.le_trans h1 (Nat.le_of_succ_le hi)) he hc) with h7 | h7
  · exact absurd (h4 _ h7 _ List.mem_cons_self) (Nat.not_lt.mpr (Nat.le_of_succ_le hi))
  · rcases List.mem_cons.mp h7 with h8 | h8
    · cases h8; exact absurd hi (Nat.not_succ_le_self _)
    · exact h8

/-- Planting leaves the answers of registers, handles and branches as they are, and those of the words without a
    fault. -/
theorem _root_.Gabbro.Core.Ref.Shadow.plantTo_same {outside : Ctx → Bool} (hf : ∀ i l v, x.event i ≠ some (.fault l v))
    (n : Nat) : ∀ sh : Shadow Nat, (Shadow.plantTo x code hw outside c n sh).ans = sh.ans ∧
      (Shadow.plantTo x code hw outside c n sh).capAns = sh.capAns ∧
      (Shadow.plantTo x code hw outside c n sh).ctl = sh.ctl ∧
      (Shadow.plantTo x code hw outside c n sh).memAns = sh.memAns := by
  unfold Shadow.plantTo
  generalize List.range n = js
  induction js with
  | nil => exact fun _ => ⟨rfl, rfl, rfl, rfl⟩
  | cons j js ih =>
    intro sh
    rw [List.foldl_cons]
    obtain ⟨h1, h2, h3, h4⟩ := ih (if sh.faultsTo ≤ j then _ else sh)
    rw [h1, h2, h3, h4]
    split
    · split
      · exact (hf _ _ _ (by assumption)).elim
      · split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩

theorem Main.ctx {e : Ev} (h : Main x e) : e.ctx = 0 := by cases h <;> rfl

theorem Side.quiet {i : Nat} {e : Ev} (h : Side x hw i e) : e.ofHw = false ∧ e.shapeContrib = 0 := by
  cases h <;> exact ⟨rfl, rfl⟩

theorem Bare.shapeless {e : Ev} (h : Bare e) : e.shapeCarrying = false := by cases h <;> rfl

/-- Whoever acts beside context 0 is an outside party or the hardware. -/
def OnlyMain (x : Execution) (outside : Ctx → Bool) : Prop :=
  ∀ i e, x.event i = some e → e.ofHw = false → e.ctx ≠ 0 → outside e.ctx = true

/-- The events of the others bring no answer into the shape of memory. -/
theorem Solo.plant_shape {outside : Ctx → Bool} (S : Solo x hw) (h : OnlyMain x outside) (n : Nat) :
    ∀ sh, (Shadow.plantTo x code hw outside 0 n sh).shapeAns = sh.shapeAns := by
  unfold Shadow.plantTo
  generalize List.range n = js
  induction js with
  | nil => exact fun _ => rfl
  | cons j js ih =>
    intro sh
    rw [List.foldl_cons, ih]
    split
    · split
      · rfl
      · rename_i e _ he
        split
        · rename_i hc
          rw [Bool.and_eq_true, decide_eq_true_eq] at hc
          rcases S.ev j e he with h1 | h1 | h1
          · exact absurd h1.ctx hc.2
          · exact if_pos ⟨h j e he h1.quiet.1 hc.2, h1.quiet.2⟩
          · rw [h1.shapeless] at hc
            cases hc.1
        · rfl
      · rfl
    · rfl

end Gabbro.Core.Axiomatic
