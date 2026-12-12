module

public import Core.Trusted.Platform.MemoryModel

/-
  The happens-before of RC11 over executions of B, and the first half of DRF-SC (PERFECT-MODEL §8
  step M3): `hbR` is RC11's happens-before on a B execution — program order and the synchronising
  read-from of a releasing write read by an acquiring read — as a tail-inductive reachability, so
  that paths decompose one step at a time from a `seq_cst` start. `hbR` is inside B's `Hb`, and
  the coherence axiom of `Rc11ConsistentB` is stated over `Hb`, so every `hbR` fact below feeds
  the model through that inclusion. What `hbR` deliberately omits against B's `Hb` is every other
  synchronisation edge of B (lock hand-overs, spawn and join, crash and reuse, preemption): a
  `hbR` path never crosses them, which is exactly the fragment in which the published DRF-SC
  argument decomposes. Race freedom in this file is race freedom over `hbR`, named as such where
  it is assumed.
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Axiomatic

/-- Reachability by steps appended one at a time at the end of the path. -/
inductive TailReach (r : Nat → Nat → Prop) : Nat → Nat → Prop
  | one {a b} : r a b → TailReach r a b
  | more {a b c} : TailReach r a b → r b c → TailReach r a c

/-- Transitivity of tail reachability, by induction on the second path. -/
theorem TailReach.trans {r : Nat → Nat → Prop} {a b c : Nat} :
    TailReach r a b → TailReach r b c → TailReach r a c
  | h1, .one h => .more h1 h
  | h1, .more h2 h3 => .more (TailReach.trans h1 h2) h3

/-- The synchronising read-from of RC11 on a B execution: a releasing write read by an acquiring
    read (the first clause of B's `Sw`, and nothing else). -/
def SwR (x : Execution) (a b : Nat) : Prop :=
  ∃ h1 e1 a1 d1 h2 e2 a2 d2, x.event a = some (.access h1 e1 a1 d1) ∧
    x.event b = some (.access h2 e2 a2 d2) ∧ e1.kind.writes = true ∧
    e1.order.releases = true ∧ e2.order.acquires = true ∧ e2.rf = some a

/-- One step of RC11 happens-before: program order or a synchronising read-from. -/
def HbStepR (x : Execution) (a b : Nat) : Prop := x.po a b ∨ SwR x a b

/-- RC11 happens-before on a B execution. -/
def HbR (x : Execution) : Nat → Nat → Prop := TailReach (HbStepR x)

theorem HbR.po {x : Execution} {a b : Nat} (h : x.po a b) : HbR x a b :=
  .one (Or.inl h)

theorem HbR.swR {x : Execution} {a b : Nat} (h : SwR x a b) : HbR x a b :=
  .one (Or.inr h)

theorem HbR.trans {x : Execution} {a b c : Nat} (h1 : HbR x a b) (h2 : HbR x b c) :
    HbR x a c :=
  TailReach.trans h1 h2

/-- RC11 happens-before is inside B's happens-before. -/
theorem HbR_hb {x : Execution} {a b : Nat} (h : HbR x a b) : Hb x a b := by
  induction h with
  | one hstep =>
      cases hstep with
      | inl hpo => exact Hb.po hpo
      | inr hsw => exact Hb.sw (Or.inl hsw)
  | more _ hstep ih =>
      obtain ⟨c, hc, hac, hce⟩ := ih
      cases hstep with
      | inl hpo =>
          refine ⟨c, hc, hac, Or.inr ?_⟩
          cases hce with
          | inl hce => rw [hce]; exact hpo
          | inr hce => exact hk.wellFormed.poTrans c _ _ hce hpo
      | inr hsw =>
          have hp := swR_psc hk hn hsw
          refine ⟨_, hp.2.1, Or.inr ?_, Or.inl rfl⟩
          cases hac with
          | inl hac =>
              cases hce with
              | inl hce => rw [← hac, hce]; exact Reach.step hp
              | inr hce =>
                  rw [← hac]
                  exact Reach.trans (Reach.step (po_psc hc hp.1 hce)) (Reach.step hp)
          | inr hac =>
              cases hce with
              | inl hce =>
                  rw [hce] at hac
                  exact Reach.trans hac (Reach.step hp)
              | inr hce =>
                  exact Reach.trans (Reach.trans hac (Reach.step (po_psc hc hp.1 hce)))
                    (Reach.step hp)

/-- Between `seq_cst` events, `hbR` is inside `psc` reachability (with only `seq_cst` atomics). -/
theorem hbR_sc_psc {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) (hn : NurScB x) {a b : Nat} (ha : IsSc x a) (hb : IsSc x b)
    (h : HbR x a b) : Reach (Psc x co) a b := by
  obtain ⟨c, hc, hac, hcb⟩ := hbR_zerlegung hk hn ha h
  cases hcb with
  | inl hcb =>
      cases hac with
      | inl hac =>
          have hab : a = b := hac.symm.trans hcb
          subst hab
          exact absurd (HbR_hb h) (hb_irrefl_of_wellFormed hk.wellFormed _)
      | inr hac =>
          rw [← hcb]
          exact hac
  | inr hcb =>
      have hp := po_psc hc hb hcb
      cases hac with
      | inl hac =>
          rw [← hac]
          exact Reach.step hp
      | inr hac => exact Reach.trans hac (Reach.step hp)

end Gabbro.Core.Ref
