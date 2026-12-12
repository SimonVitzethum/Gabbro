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
      cases hstep with
      | inl hpo => exact Hb.trans ih (Hb.po hpo)
      | inr hsw => exact Hb.trans ih (Hb.sw (Or.inl hsw))

/-- Every atomic access is `seq_cst`, `na` accesses aside. -/
def NurScB (x : Execution) : Prop :=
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
theorem sc_of_releases {x : Execution} (hn : NurScB x) {i : Nat} {e : Event}
    (hi : ∃ h a d, x.event i = some (.access h e a d)) (h : e.order.releases = true) :
    e.order = .sc := by
  obtain ⟨hh, aa, dd, hiev⟩ := hi
  cases hn i hh e aa dd hiev with
  | inl hna =>
      rw [hna] at h
      exact (Bool.false_ne_true h).elim
  | inr hsc => exact hsc

/-- Under only-`seq_cst` atomics, an acquiring access is `seq_cst`. -/
theorem sc_of_acquires {x : Execution} (hn : NurScB x) {i : Nat} {e : Event}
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
    (hn : NurScB x) {a b : Nat} (h : SwR x a b) : Psc x co a b := by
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
theorem hbR_zerlegung {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) (hn : NurScB x) {a e : Nat} (ha : IsSc x a)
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
      have hp : Psc x co c b := po_psc hc hb hcb
      cases hac with
      | inl hac =>
          rw [← hac]
          exact Reach.step hp
      | inr hac => exact Reach.trans hac (Reach.step hp)

/-- Two distinct accesses to one location, one of which writes. -/
def KonfliktB (x : Execution) (a b : Nat) : Prop :=
  a ≠ b ∧ SameLoc x a b ∧ (IsWrite x a ∨ IsWrite x b)

/-- Race freedom over `hbR`: two conflicting accesses, one of which is plain, are ordered by
    `hbR`. This is the race-freedom premise of DRF-SC below, stated over RC11 happens-before as
    in Lahav et al.; it implies B's own `RaceFree` leg (`RennfreiR.raceFree` below), not
    conversely: B's `Hb` has the further synchronisation edges, and B's leg does not order
    pairs of one context. -/
def RennfreiR (x : Execution) : Prop :=
  ∀ a b, KonfliktB x a b → (IsNa x a ∨ IsNa x b) → HbR x a b ∨ HbR x b a

theorem writes_of_writes_true {e : Event} (h : e.kind.writes = true) :
    e.kind = .write ∨ e.kind = .rmw := by
  cases hk : e.kind with
  | read => rw [hk] at h; exact (Bool.false_ne_true h).elim
  | write => exact Or.inl rfl
  | rmw => exact Or.inr rfl

theorem na_of_atomic_false {o : Order} (h : o.atomic = false) : o = .na := by
  cases o with
  | na => rfl
  | rlx => exact (Bool.false_ne_true h.symm).elim
  | acq => exact (Bool.false_ne_true h.symm).elim
  | rel => exact (Bool.false_ne_true h.symm).elim
  | acqRel => exact (Bool.false_ne_true h.symm).elim
  | sc => exact (Bool.false_ne_true h.symm).elim

/-- Race freedom over `hbR` implies B's `RaceFree` leg: every B-conflicting pair is a
    `KonfliktB` pair with a plain end, and `hbR` is inside B's `Hb`. The converse fails: B's
    leg does not order pairs of one context, and B's `Hb` has edges `hbR` does not. -/
theorem RennfreiR.raceFree {x : Execution} (hr : RennfreiR x) : RaceFree x := by
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hev1 hev2 hctx hloc hw hna
  have hne : i ≠ j := by
    rintro rfl
    rw [hev1] at hev2
    cases hev2
    exact hctx rfl
  have hkon : KonfliktB x i j := by
    refine ⟨hne, ⟨e1.loc, ⟨h1, e1, a1, d1, hev1, rfl⟩, ⟨h2, e2, a2, d2, hev2, hloc.symm⟩⟩, ?_⟩
    cases hw with
    | inl hw => exact Or.inl ⟨h1, e1, a1, d1, hev1, writes_of_writes_true hw⟩
    | inr hw => exact Or.inr ⟨h2, e2, a2, d2, hev2, writes_of_writes_true hw⟩
  have hna' : IsNa x i ∨ IsNa x j := by
    cases hna with
    | inl hna => exact Or.inl ⟨h1, e1, a1, d1, hev1, na_of_atomic_false hna⟩
    | inr hna => exact Or.inr ⟨h2, e2, a2, d2, hev2, na_of_atomic_false hna⟩
  cases hr i j hkon hna' with
  | inl h => exact Or.inl (HbR_hb h)
  | inr h => exact Or.inr (HbR_hb h)

/-- One step of the sequentially consistent order `po ∪ rf ∪ co ∪ rb`. -/
def ScStep (x : Execution) (co : Nat → Nat → Prop) (a b : Nat) : Prop :=
  x.po a b ∨ Rf x a b ∨ co a b ∨ Rb x co a b

/-- Sequential consistency in Shasha–Snir form: `po ∪ rf ∪ co ∪ rb` is acyclic. -/
def ScConsistentB (x : Execution) (co : Nat → Nat → Prop) : Prop :=
  Acyclic (ScStep x co)

/-- On a consistent execution, `rf` is irreflexive (an update never reads itself). -/
theorem rf_irreflB {x : Execution} {co : Nat → Nat → Prop} (hk : Rc11ConsistentB x co)
    (a : Nat) : ¬ Rf x a a :=
  fun h => hk.ohneLB a (Reach.step (Or.inr h))

/-- The location of an access event is unique where it exists. -/
theorem locOf_unique {x : Execution} {i l1 l2 : Nat} (h1 : LocOf x i l1) (h2 : LocOf x i l2) :
    l1 = l2 := by
  obtain ⟨ha1, ea1, aa1, da1, hev1, hloc1⟩ := h1
  obtain ⟨ha2, ea2, aa2, da2, hev2, hloc2⟩ := h2
  rw [hev1] at hev2
  cases hev2
  exact hloc1.symm.trans hloc2

/-- `SameLoc` is transitive through a common event. -/
theorem sameLoc_trans {x : Execution} {a b c : Nat} (h1 : SameLoc x a b) (h2 : SameLoc x b c) :
    SameLoc x a c := by
  obtain ⟨l1, hla, hlb1⟩ := h1
  obtain ⟨l2, hlb2, hlc⟩ := h2
  have hll : l1 = l2 := locOf_unique hlb1 hlb2
  exact ⟨l1, hla, hll.symm ▸ hlc⟩

/-- A reads-from edge stays at one location on a consistent execution. -/
theorem rf_sameLoc {x : Execution} {co : Nat → Nat → Prop} (hk : Rc11ConsistentB x co)
    {w r : Nat} (h : Rf x w r) : SameLoc x w r := by
  obtain ⟨h2, e2, a2, d2, hb, hrf⟩ := h
  cases hk.readsFromReal r h2 e2 a2 d2 w hb hrf with
  | inl hsrc =>
      obtain ⟨h3, e3, a3, d3, ha3, _hw3, hloc3, _hnhb3, _hval3⟩ := hsrc
      exact ⟨e3.loc, ⟨h3, e3, a3, d3, ha3, rfl⟩, ⟨h2, e2, a2, d2, hb, hloc3.symm⟩⟩
  | inr hzero =>
      have hw' := hk.sourcesWrite w r ⟨h2, e2, a2, d2, hb, hrf⟩
      obtain ⟨h1, e1, a1, d1, ha, _hk1⟩ := hw'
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

/-- On a consistent execution, the direction of an `eco` pair that `hbR` orders in either
    direction is the `eco` direction. -/
theorem hbR_richtung {x : Execution} {co : Nat → Nat → Prop} (hk : Rc11ConsistentB x co)
    {a b : Nat} (he : Eco x co a b) (h : HbR x a b ∨ HbR x b a) : HbR x a b := by
  cases h with
  | inl h => exact h
  | inr h => exact ((hk.kohaerent b a (HbR_hb h)) he).elim

/-- A reads-from edge between two `seq_cst` accesses is a synchronising read-from: the source
    write releases and the target acquires at `sc`, and the write writes. -/
theorem swR_of_rf_sc {x : Execution} {co : Nat → Nat → Prop} (hk : Rc11ConsistentB x co)
    {a b : Nat} (h : Rf x a b) (ha : IsSc x a) (hb : IsSc x b) : SwR x a b := by
  obtain ⟨h2, e2, a2, d2, hbv, hrf⟩ := h
  obtain ⟨h1, e1, a1, d1, hav, hkind⟩ := hk.sourcesWrite a b ⟨h2, e2, a2, d2, hbv, hrf⟩
  obtain ⟨h1', e1', a1', d1', ha', hsc1⟩ := ha
  obtain ⟨h2', e2', a2', d2', hb', hsc2⟩ := hb
  rw [hav] at ha'
  cases ha'
  rw [hbv] at hb'
  cases hb'
  exact ⟨h1, e1, a1, d1, h2, e2, a2, d2, hav, hbv, writes_true hkind, sc_releases hsc1,
    sc_acquires hsc2, hrf⟩

/-- Every step of `po ∪ rf ∪ co ∪ rb` is in `hbR` or in `psc` reachability (consistent, only
    `seq_cst` atomics, race-free over `hbR`). -/
theorem scSchritt_einbetten {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) (hn : NurScB x) (hr : RennfreiR x) {a b : Nat}
    (h : ScStep x co a b) : HbR x a b ∨ Reach (Psc x co) a b := by
  cases h with
  | inl hpo => exact Or.inl (HbR.po hpo)
  | inr h =>
      cases h with
      | inl hrf =>
          have hne : a ≠ b := by
            rintro rfl
            exact rf_irreflB hk a hrf
          have hkf : KonfliktB x a b :=
            ⟨hne, rf_sameLoc hk hrf, Or.inl (hk.sourcesWrite a b hrf)⟩
          have hrf0 := hrf
          obtain ⟨h1, e1, a1, d1, hav, _hk1⟩ := hk.sourcesWrite a b hrf
          obtain ⟨h2, e2, a2, d2, hbv, _hrfb⟩ := hrf
          cases hn a h1 e1 a1 d1 hav with
          | inl hna =>
              exact Or.inl (hbR_richtung hk (Reach.step (Or.inl hrf0))
                (hr a b hkf (Or.inl ⟨h1, e1, a1, d1, hav, hna⟩)))
          | inr hsc1 =>
              cases hn b h2 e2 a2 d2 hbv with
              | inl hna =>
                  exact Or.inl (hbR_richtung hk (Reach.step (Or.inl hrf0))
                    (hr a b hkf (Or.inr ⟨h2, e2, a2, d2, hbv, hna⟩)))
              | inr hsc2 =>
                  exact Or.inl (HbR.swR (swR_of_rf_sc hk hrf0 ⟨h1, e1, a1, d1, hav, hsc1⟩
                    ⟨h2, e2, a2, d2, hbv, hsc2⟩))
      | inr h =>
          cases h with
          | inl hmo =>
              have hne : a ≠ b := by
                rintro rfl
                exact hk.coWellFormed.irrefl a hmo
              have hkf : KonfliktB x a b :=
                ⟨hne, hk.coWellFormed.sameLoc a b hmo,
                  Or.inl (hk.coWellFormed.writes a b hmo).1⟩
              obtain ⟨h1, e1, a1, d1, hav, _hk1⟩ := (hk.coWellFormed.writes a b hmo).1
              obtain ⟨h2, e2, a2, d2, hbv, _hk2⟩ := (hk.coWellFormed.writes a b hmo).2
              cases hn a h1 e1 a1 d1 hav with
              | inl hna =>
                  exact Or.inl (hbR_richtung hk (Reach.step (Or.inr (Or.inl hmo)))
                    (hr a b hkf (Or.inl ⟨h1, e1, a1, d1, hav, hna⟩)))
              | inr hsc1 =>
                  cases hn b h2 e2 a2 d2 hbv with
                  | inl hna =>
                      exact Or.inl (hbR_richtung hk (Reach.step (Or.inr (Or.inl hmo)))
                        (hr a b hkf (Or.inr ⟨h2, e2, a2, d2, hbv, hna⟩)))
                  | inr hsc2 =>
                      exact Or.inr (Reach.step ⟨⟨h1, e1, a1, d1, hav, hsc1⟩,
                        ⟨h2, e2, a2, d2, hbv, hsc2⟩,
                        Or.inr (Or.inr (Or.inr (Or.inl hmo)))⟩)
          | inr hrb =>
              have hrb0 := hrb
              obtain ⟨w', hrfw', hco, hrw⟩ := hrb
              have hkf : KonfliktB x a b :=
                ⟨hrw, sameLoc_trans (by
                    obtain ⟨l, hlw, hla⟩ := rf_sameLoc hk hrfw'
                    exact ⟨l, hla, hlw⟩) (hk.coWellFormed.sameLoc w' b hco),
                  Or.inr (hk.coWellFormed.writes w' b hco).2⟩
              obtain ⟨h2, e2, a2, d2, hbv, _hrfb⟩ := hrfw'
              obtain ⟨h3, e3, a3, d3, hb3, _hk3⟩ := (hk.coWellFormed.writes w' b hco).2
              cases hn a h2 e2 a2 d2 hbv with
              | inl hna =>
                  exact Or.inl (hbR_richtung hk (Reach.step (Or.inr (Or.inr hrb0)))
                    (hr a b hkf (Or.inl ⟨h2, e2, a2, d2, hbv, hna⟩)))
              | inr hsc1 =>
                  cases hn b h3 e3 a3 d3 hb3 with
                  | inl hna =>
                      exact Or.inl (hbR_richtung hk (Reach.step (Or.inr (Or.inr hrb0)))
                        (hr a b hkf (Or.inr ⟨h3, e3, a3, d3, hb3, hna⟩)))
                  | inr hsc2 =>
                      exact Or.inr (Reach.step ⟨⟨h2, e2, a2, d2, hbv, hsc1⟩,
                        ⟨h3, e3, a3, d3, hb3, hsc2⟩,
                        Or.inr (Or.inr (Or.inr (Or.inr hrb0)))⟩)

/-- The folded order: `hbR`, or `hbR?` then `psc` reachability then `hbR?`. -/
def KetteB (x : Execution) (co : Nat → Nat → Prop) (a b : Nat) : Prop :=
  HbR x a b ∨ ∃ c d, (c = a ∨ HbR x a c) ∧ Reach (Psc x co) c d ∧ (d = b ∨ HbR x d b)

theorem verbinde {x : Execution} {a b y : Nat} (hx : a = b ∨ HbR x a b)
    (hy : y = b ∨ HbR x b y) : a = y ∨ HbR x a y := by
  cases hx with
  | inl hx =>
      subst hx
      cases hy with
      | inl hy => exact Or.inl hy.symm
      | inr hy => exact Or.inr hy
  | inr hx =>
      cases hy with
      | inl hy => subst hy; exact Or.inr hx
      | inr hy => exact Or.inr (HbR.trans hx hy)

/-- The endpoints of a `psc` path are `seq_cst`. -/
theorem psc_reach_sc {x : Execution} {co : Nat → Nat → Prop} {a b : Nat}
    (h : Reach (Psc x co) a b) : IsSc x a ∧ IsSc x b := by
  induction h with
  | step hstep => exact ⟨hstep.1, hstep.2.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

/-- Two `psc` stretches joined by `hbR` form one (with only `seq_cst` atomics). -/
theorem psc_kleben {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) (hn : NurScB x) {c d c' d' : Nat}
    (h1 : Reach (Psc x co) c d) (hm : d = c' ∨ HbR x d c')
    (h2 : Reach (Psc x co) c' d') : Reach (Psc x co) c d' := by
  cases hm with
  | inl hm => rw [← hm] at h2; exact Reach.trans h1 h2
  | inr hm =>
      exact Reach.trans h1
        (Reach.trans (hbR_sc_psc hk hn (psc_reach_sc h1).2 (psc_reach_sc h2).1 hm) h2)

theorem KetteB_trans {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) (hn : NurScB x) {a b e : Nat}
    (h1 : KetteB x co a b) (h2 : KetteB x co b e) : KetteB x co a e := by
  cases h1 with
  | inl h1 =>
      cases h2 with
      | inl h2 => exact Or.inl (HbR.trans h1 h2)
      | inr h2' =>
          obtain ⟨c', d', hc', hcd', hd'⟩ := h2'
          refine Or.inr ⟨c', d', Or.inr ?_, hcd', hd'⟩
          cases hc' with
          | inl hc' => rw [hc']; exact h1
          | inr hc' => exact HbR.trans h1 hc'
  | inr h1' =>
      obtain ⟨c, d, hc, hcd, hd⟩ := h1'
      cases h2 with
      | inl h2 =>
          refine Or.inr ⟨c, d, hc, hcd, Or.inr ?_⟩
          cases hd with
          | inl hd => rw [hd]; exact h2
          | inr hd => exact HbR.trans hd h2
      | inr h2' =>
          obtain ⟨c', d', hc', hcd', hd'⟩ := h2'
          exact Or.inr ⟨c, d', hc, psc_kleben hk hn hcd (verbinde hd hc') hcd', hd'⟩

theorem KetteB_irrefl {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) (hn : NurScB x) (a : Nat) : ¬ KetteB x co a a := by
  rintro (h | ⟨c, d, hc, hcd, hd⟩)
  · exact hb_irrefl_of_wellFormed hk.wellFormed a (HbR_hb h)
  · cases verbinde hd hc with
    | inl hdc =>
        rw [hdc] at hcd
        exact hk.psc c hcd
    | inr hdc =>
        exact hk.psc c
          (Reach.trans hcd (hbR_sc_psc hk hn (psc_reach_sc hcd).2 (psc_reach_sc hcd).1 hdc))

/-- **DRF-SC.** A consistent execution (in the fragment of `MemoryModel`: `co` named, every read
    naming a writing access) whose atomic accesses are all `seq_cst` and which is race-free over
    `hbR` is sequentially consistent: `po ∪ rf ∪ co ∪ rb` is acyclic. -/
theorem drf_sc {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) (hn : NurScB x) (hr : RennfreiR x) :
    ScConsistentB x co := by
  intro a ha
  have key : ∀ {u v : Nat}, Reach (ScStep x co) u v → Reach (KetteB x co) u v := by
    intro u v huv
    induction huv with
    | step hstep =>
        cases scSchritt_einbetten hk hn hr hstep with
        | inl h => exact Reach.step (Or.inl h)
        | inr h => exact Reach.step (Or.inr ⟨_, _, Or.inl rfl, h, Or.inl rfl⟩)
    | trans _ _ ih1 ih2 => exact Reach.trans ih1 ih2
  have key2 : ∀ {u v : Nat}, Reach (KetteB x co) u v → KetteB x co u v := by
    intro u v huv
    induction huv with
    | step hstep => exact hstep
    | trans _ _ ih1 ih2 => exact KetteB_trans hk hn ih1 ih2
  exact KetteB_irrefl hk hn a (key2 (key ha))

end Gabbro.Core.Ref
