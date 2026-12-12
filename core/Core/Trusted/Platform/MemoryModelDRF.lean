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
    read (the first clause of B's `Sw`, and nothing else). It carries no same-location or
    read-kind condition (B's clause 1 has none); `readsFromReal` supplies the location on
    consistent executions. -/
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
      cases hstep with
      | inl hpo => exact Hb.trans ih (Hb.po hpo)
      | inr hsw => exact Hb.trans ih (Hb.sw (Or.inl hsw))

/-- Every atomic access is `seq_cst`, `na` accesses aside. -/
def OnlyScB (x : Execution) : Prop :=
  ∀ i h e a d, x.event i = some (.access h e a d) → e.order = .na ∨ e.order = .sc

/-- Event `i` is a plain (non-atomic) access. -/
def IsNa (x : Execution) (i : Nat) : Prop :=
  ∃ h e a d, x.event i = some (.access h e a d) ∧ e.order = .na

theorem sc_releases {e : Event} (h : e.order = .sc) : e.order.releases = true := by
  rw [h]
  rfl

theorem sc_acquires {e : Event} (h : e.order = .sc) : e.order.acquires = true := by
  rw [h]
  rfl

theorem writes_true {e : Event} (h : e.kind = .write ∨ e.kind = .rmw) :
    e.kind.writes = true := by
  cases h with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; rfl

/-- Under only-`seq_cst` atomics, a releasing access is `seq_cst`. -/
theorem sc_of_releases {x : Execution} (hn : OnlyScB x) {i : Nat} {e : Event}
    (hi : ∃ h a d, x.event i = some (.access h e a d)) (h : e.order.releases = true) :
    e.order = .sc := by
  obtain ⟨hh, aa, dd, hiev⟩ := hi
  cases hn i hh e aa dd hiev with
  | inl hna =>
      rw [hna] at h
      exact (Bool.false_ne_true h).elim
  | inr hsc => exact hsc

/-- Under only-`seq_cst` atomics, an acquiring access is `seq_cst`. -/
theorem sc_of_acquires {x : Execution} (hn : OnlyScB x) {i : Nat} {e : Event}
    (hi : ∃ h a d, x.event i = some (.access h e a d)) (h : e.order.acquires = true) :
    e.order = .sc := by
  obtain ⟨hh, aa, dd, hiev⟩ := hi
  cases hn i hh e aa dd hiev with
  | inl hna =>
      rw [hna] at h
      exact (Bool.false_ne_true h).elim
  | inr hsc => exact hsc

/-- A synchronising read-from between two accesses is a `psc` step when only `seq_cst` atomics
    exist: both ends are `seq_cst` by strength, and the read's location is the write's by
    reads-from. -/
theorem swR_psc {x : Execution} {co : Nat → Nat → Prop} (hk : Rc11ConsistentB x co)
    (hn : OnlyScB x) {a b : Nat} (h : SwR x a b) : Psc x co a b := by
  obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, ha, hb, hw1, hrel, hacq, hrf⟩ := h
  have hsc1 : e1.order = .sc := sc_of_releases hn ⟨h1, a1, d1, ha⟩ hrel
  have hsc2 : e2.order = .sc := sc_of_acquires hn ⟨h2, a2, d2, hb⟩ hacq
  have hloc : SameLoc x a b := by
    cases hk.readsFromReal b h2 e2 a2 d2 a hb hrf with
    | inl hsrc =>
        obtain ⟨h3, e3, a3, d3, ha3, _hw3, hloc3, _hnhb3, _hval3⟩ := hsrc
        exact ⟨e3.loc, ⟨h3, e3, a3, d3, ha3, rfl⟩, ⟨h2, e2, a2, d2, hb, hloc3.symm⟩⟩
    | inr hzero =>
        cases hzero with
        | inl h01 =>
            obtain ⟨h01, -, -⟩ := h01
            cases h01 with
            | inl h011 =>
                obtain ⟨_c, _base, _size, _gen, _own, _lab, _kind, _purp, _d, _ly, hz, -, -, -⟩ :=
                  h011
                rw [ha] at hz
                cases hz
            | inr h012 =>
                obtain ⟨_c, _h, hz, -⟩ := h012
                rw [ha] at hz
                cases hz
        | inr h02 =>
            obtain ⟨_v, hz, -, -⟩ := h02
            unfold Execution.Faults at hz
            rw [ha] at hz
            cases hz
  exact ⟨⟨h1, e1, a1, d1, ha, hsc1⟩, ⟨h2, e2, a2, d2, hb, hsc2⟩,
    Or.inr (Or.inr (Or.inl ⟨Hb.sw (Or.inl ⟨h1, e1, a1, d1, h2, e2, a2, d2, ha, hb, hw1, hrel, hacq, hrf⟩), hloc⟩))⟩

/-- A program-order edge between two `seq_cst` accesses is a `psc` step. -/
theorem po_psc {x : Execution} {co : Nat → Nat → Prop} {a b : Nat}
    (ha : IsSc x a) (hb : IsSc x b) (h : x.po a b) : Psc x co a b :=
  ⟨ha, hb, Or.inl h⟩

/-- The shape of an `hbR` path from a `seq_cst` event: a `psc` path to a last `seq_cst` event,
    then a program-order stretch (or nothing). -/
theorem hbR_decomposition {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) (hn : OnlyScB x) {a e : Nat} (ha : IsSc x a)
    (h : HbR x a e) : ∃ c, IsSc x c ∧ (c = a ∨ Reach (Psc x co) a c) ∧
      (c = e ∨ x.po c e) := by
  induction h with
  | one hstep =>
      cases hstep with
      | inl hpo => exact ⟨a, ha, Or.inl rfl, Or.inr hpo⟩
      | inr hsw =>
          have hp := swR_psc hk hn hsw
          exact ⟨_, hp.2.1, Or.inr (Reach.step hp), Or.inl rfl⟩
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
    (hk : Rc11ConsistentB x co) (hn : OnlyScB x) {a b : Nat} (ha : IsSc x a) (hb : IsSc x b)
    (h : HbR x a b) : Reach (Psc x co) a b := by
  obtain ⟨c, hc, hac, hcb⟩ := hbR_decomposition hk hn ha h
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
      have hp : Psc x co c b := po_psc hc hb hcb
      cases hac with
      | inl hac =>
          rw [← hac]
          exact Reach.step hp
      | inr hac => exact Reach.trans hac (Reach.step hp)

end Gabbro.Core.Ref
