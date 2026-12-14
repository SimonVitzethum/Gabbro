module

public import Core.Trusted.Proofs.K3.B.HeadB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Observational equivalence of executions at `p0` (assignment K3-B4): two executions with the
  same size, events, starting domains and durable region, agreeing program order below their
  size and hand-overs everywhere, are indistinguishable by every observation of machine B.
  Adversaries may pick executions differing only in program order outside the event range;
  such differences are invisible here.
-/

/-- Observational equivalence of executions: same size, events, domains and durable region,
    program order agreeing below the size, hand-overs agreeing everywhere. -/
def ExecEqv (x x' : Execution) : Prop :=
  x.size = x'.size ∧ (∀ i, x.event i = x'.event i) ∧ x.domain0 = x'.domain0 ∧
  x.durRegion = x'.durRegion ∧
  (∀ i j, i < x.size → j < x.size → (x.po i j ↔ x'.po i j)) ∧
  ∀ i j, x.handoff i j ↔ x'.handoff i j

/-- Observational equivalence is symmetric. -/
theorem ExecEqv.symm {x x' : Execution} (h : ExecEqv x x') : ExecEqv x' x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1.symm, (fun i => (h2 i).symm), h3.symm, h4.symm, ?_, ?_⟩
  · intro i j hi hj
    exact (h5 i j (by rw [h1]; exact hi) (by rw [h1]; exact hj)).symm
  · intro i j
    exact (h6 i j).symm

/-- Happens-before respects an index bound given bounds on program order and hand-overs. -/
theorem hb_lt_of_bounds {x : Execution} (hpo : ∀ a b, x.po a b → a < b)
    (hhand : ∀ a b, x.handoff a b → a < b) {a b : Nat} : Hb x a b → a < b := by
  intro h
  induction h with
  | po h => exact hpo _ _ h
  | sw h =>
      simp only [Gabbro.Core.Axiomatic.Sw] at h
      rcases h with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlt⟩ | h |
        ⟨-, -, -, -, hlt, -⟩ | ⟨-, -, -, -, hlt⟩ | ⟨hlt, -⟩
      · exact hlt
      · exact hhand _ _ h
      · exact hlt
      · exact hlt
      · exact hlt
  | trans _ _ ih1 ih2 => omega

/-- Happens-before below the size is the same for observationally equivalent executions. -/
theorem hb_agree {x x' : Execution} (heqv : ExecEqv x x')
    (hpo : ∀ a b, x.po a b → a < b) (hpo' : ∀ a b, x'.po a b → a < b)
    (hhand : ∀ a b, x.handoff a b → a < b) (hhand' : ∀ a b, x'.handoff a b → a < b)
    {a b : Nat} (ha : a < x.size) (hb : b < x.size) : Hb x a b ↔ Hb x' a b := by
  obtain ⟨hsize, hev, -, -, hpoeq, hhandEq⟩ := heqv
  have key : ∀ {a b : Nat}, Hb x a b → a < x.size → b < x.size → Hb x' a b := by
    intro a b h
    induction h with
    | po h =>
        intro ha hb
        exact Hb.po ((hpoeq _ _ ha hb).mp h)
    | sw h =>
        intro _ _
        simp only [Gabbro.Core.Axiomatic.Sw, hev, hhandEq] at h
        exact Hb.sw h
    | trans h1 h2 ih1 ih2 =>
        intro ha hb
        have hac := hb_lt_of_bounds hpo hhand h1
        have hcb := hb_lt_of_bounds hpo hhand h2
        have hc1 : _ < x.size := by omega
        exact Hb.trans (ih1 ha hc1) (ih2 hc1 hb)
  constructor
  · intro h
    exact key h ha hb
  · intro h
    have key' : ∀ {a b : Nat}, Hb x' a b → a < x'.size → b < x'.size → Hb x a b := by
      intro a b h
      induction h with
      | po h =>
          intro ha hb
          exact Hb.po ((hpoeq _ _ (by rw [hsize]; exact ha) (by rw [hsize]; exact hb)).mpr h)
      | sw h =>
          intro _ _
          simp only [Gabbro.Core.Axiomatic.Sw, ← hev, ← hhandEq] at h
          exact Hb.sw h
      | trans h1 h2 ih1 ih2 =>
          intro ha hb
          have hac := hb_lt_of_bounds hpo' hhand' h1
          have hcb := hb_lt_of_bounds hpo' hhand' h2
          have hc1 : _ < x'.size := by omega
          exact Hb.trans (ih1 ha hc1) (ih2 hc1 hb)
    exact key' h (by rw [← hsize]; exact ha) (by rw [← hsize]; exact hb)

end Gabbro.Core.Goal
