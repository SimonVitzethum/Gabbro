module

public import Core.Trusted.Proofs.Bridge.Memory.Access

/-
  Spatial safety, disjoint allocations and race freedom of the reading of every admitted run.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv)

theorem cellInv_start (p : Program) : CellInv [] (startReader p) Book.empty := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a c b sz g o l pu du kd ha
    cases ha
  · intro b cell hc
    cases hc
  · intro a a' c c' b sz sz' h1
    obtain ⟨_, _, _, _, _, _, h1⟩ := h1
    cases h1
  · intro a a' c c' b b' sz sz' _ h1
    obtain ⟨_, _, _, _, _, _, h1⟩ := h1
    cases h1
  · intro x cap hcap
    cases hcap

theorem memInv_start (p : Program) : MemInv [] (startReader p) Book.empty :=
  ⟨cellInv_start p, fun i h e a dd hi => by cases hi⟩

theorem memInv_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) :
    ∃ rd k, MemInv (readEvents (startReader p) 0 run) rd k :=
  kept_readB memInv_kept (memInv_start p) h

/-- Every access in the reading of an admitted run lies inside the cell of its handle. -/
theorem spatial_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : Spatial (readB p run) := by
  obtain ⟨_, _, _, ha⟩ := memInv_readB h
  intro i hd e a dd hi
  obtain ⟨hw, n, sz, o, l, kd, pu, du, hn, _, hlo, hhi⟩ := ha i hd e a dd hi
  exact ⟨hw, n, sz, o, l, kd, pu, ⟨e.ctx, du, hn⟩, hlo, hhi⟩

/-- No two allocations in the reading of an admitted run overlap. -/
theorem disjoint_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : Disjoint (readB p run) := by
  obtain ⟨_, _, hc, _⟩ := memInv_readB h
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
  obtain ⟨c1, d1, ha⟩ := ha
  obtain ⟨c2, d2, hb⟩ := hb
  rcases hc.disj a b c1 c2 b1 b2 s1 s2 hne ⟨g1, o1, l1, k1, p1, d1, ha⟩ ⟨g2, o2, l2, k2, p2, d2, hb⟩ with h3 | h3 <;>
    omega

/-- Two accesses of different contexts in the reading of an admitted run never touch the same address. -/
theorem raceFree_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : RaceFree (readB p run) := by
  obtain ⟨_, _, hc, ha⟩ := memInv_readB h
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hloc _ _
  exfalso
  obtain ⟨_, n1, sz1, o1, l1, kd1, pu1, du1, hn1, _, hlo1, hhi1⟩ := ha i h1 e1 a1 d1 hi
  obtain ⟨_, n2, sz2, o2, l2, kd2, pu2, du2, hn2, _, hlo2, hhi2⟩ := ha j h2 e2 a2 d2 hj
  by_cases hn : n1 = n2
  · subst hn
    have he := Option.some.inj (hn1.symm.trans hn2)
    injection he with hc'
    exact hctx hc'
  · have hl2 : h2.base ≤ e1.loc := by rw [hloc]; exact hlo2
    have hh2 : e1.loc < h2.base + sz2 := by rw [hloc]; exact hhi2
    rcases hc.disj n1 n2 e1.ctx e2.ctx h1.base h2.base sz1 sz2 hn ⟨_, _, _, _, _, _, hn1⟩ ⟨_, _, _, _, _, _, hn2⟩
      with h3 | h3
    · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hhi1 (Nat.le_trans h3 hl2))
    · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hh2 (Nat.le_trans h3 hlo1))

end Gabbro.Core.Bridge
