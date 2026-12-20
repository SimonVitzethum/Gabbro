module

public import Core.MemoryModel.DRF
public import Mathlib.Order.Extension.Linear

/-
  DRF-SC over executions of B (PERFECT-MODEL §8 step M3), completing the decomposition of
  `MemoryModelDRF`: every step of `po ∪ rf ∪ co ∪ rb` lies in RC11 happens-before or in `psc`
  reachability, the folded order `FoldedChainB` is transitive and irreflexive, and so a consistent
  execution with only `seq_cst` atomics and no race over `hbR` is sequentially consistent
  (`drf_sc`). Race freedom here is over `hbR`; `RaceFreeR.raceFree` records that it implies the
  access-access conjunct of B's own `RaceFree` leg, not conversely (and not the leg's drain
  conjuncts, whose pairs are no accesses and which `hbR` race freedom does not order).
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Axiomatic

/-- Two distinct accesses to one location, one of which writes. -/
def ConflictB (x : Execution) (a b : Nat) : Prop :=
  a ≠ b ∧ SameLoc x a b ∧ (IsWrite x a ∨ IsWrite x b)

/-- Race freedom over `hbR`: two conflicting accesses, one of which is plain, are ordered by
    `hbR`. This is the race-freedom premise of DRF-SC below, stated over RC11 happens-before as
    in Lahav et al.; it implies the access-access conjunct of B's own `RaceFree` leg
    (`RaceFreeR.raceFree` below), not conversely: B's `Hb` has the further synchronisation edges, and B's leg does not order
    pairs of one context. -/
def RaceFreeR (x : Execution) : Prop :=
  ∀ a b, ConflictB x a b → (IsNa x a ∨ IsNa x b) → HbR x a b ∨ HbR x b a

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

/-- Race freedom over `hbR` implies the access-access conjunct of B's `RaceFree` leg: every
    B-conflicting pair is a `ConflictB` pair with a plain end, and `hbR` is inside B's `Hb`. The
    converse fails: B's leg does not order pairs of one context, and B's `Hb` has edges `hbR`
    does not. The leg's drain conjuncts (an access against the drain of another context's queued
    device write) are not implied: a drain is no access, so no `ConflictB` pair speaks of it. -/
theorem RaceFreeR.raceFree {x : Execution} (hr : RaceFreeR x) :
    ∀ i j h1 e1 a1 d1 h2 e2 a2 d2, x.event i = some (.access h1 e1 a1 d1) →
      x.event j = some (.access h2 e2 a2 d2) → e1.ctx ≠ e2.ctx → e1.loc = e2.loc →
      (e1.kind.writes = true ∨ e2.kind.writes = true) →
      (e1.order.atomic = false ∨ e2.order.atomic = false) → Hb x i j ∨ Hb x j i := by
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hev1 hev2 hctx hloc hw hna
  have hne : i ≠ j := by
    rintro rfl
    rw [hev1] at hev2
    cases hev2
    exact hctx rfl
  have hkon : ConflictB x i j := by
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
def ScEdge (x : Execution) (co : Nat → Nat → Prop) (a b : Nat) : Prop :=
  x.po a b ∨ Rf x a b ∨ co a b ∨ Rb x co a b

/-- Sequential consistency in Shasha–Snir form: `po ∪ rf ∪ co ∪ rb` is acyclic. -/
def ScConsistentB (x : Execution) (co : Nat → Nat → Prop) : Prop :=
  Acyclic (ScEdge x co)

/-- On a consistent execution, `rf` is irreflexive (an update never reads itself). -/
theorem rf_irreflB {x : Execution} {co : Nat → Nat → Prop} (hk : Rc11ConsistentB x co)
    (a : Nat) : ¬ Rf x a a :=
  fun h => hk.noLoadBuffering a (Reach.step (Or.inr h))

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
              obtain ⟨_c, _base, _size, _gen, _own, _lab, _kind, _purp, _d, _ly, _shp, hz, -, -, -⟩ :=
                h011
              rw [ha] at hz
              cases hz
          | inr h012 =>
              obtain ⟨_c, _h, hz, -⟩ := h012
              rw [ha] at hz
              cases hz
      | inr h02 =>
          cases h02 with
          | inl h02 =>
              obtain ⟨_v, hz, -, -⟩ := h02
              unfold Execution.Faults at hz
              rw [ha] at hz
              cases hz
          | inr h02 =>
              cases h02 with
              | inl h02 =>
                  obtain ⟨_l', _w, _hh, _ee, he1, -, -, -, -, -, -, -, -⟩ := h02
                  rw [ha] at he1
                  cases he1
              | inr h02 =>
                  cases h02 with
                  | inl h02 =>
                      obtain ⟨_c, _base, _size, _gen, _own, _lab, _kind, _purp, _d, _ly, _shp, _content, hz, -, -, -, -⟩ := h02
                      rw [ha] at hz
                      cases hz
                  | inr h02 =>
                      obtain ⟨hres, -, -, -⟩ := h02
                      obtain ⟨_, _, _, _, _, _, _, _, _, _, hevU, -⟩ := hres
                      rw [ha] at hevU
                      cases hevU

/-- On a consistent execution, the direction of an `eco` pair that `hbR` orders in either
    direction is the `eco` direction. -/
theorem hbR_richtung {x : Execution} {co : Nat → Nat → Prop} (hk : Rc11ConsistentB x co)
    {a b : Nat} (he : Eco x co a b) (h : HbR x a b ∨ HbR x b a) : HbR x a b := by
  cases h with
  | inl h => exact h
  | inr h => exact ((hk.coherent b a (HbR_hb h)) he).elim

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
  have hloclt : e1.loc = e2.loc ∧ a < b := by
    cases hk.readsFromReal b h2 e2 a2 d2 a hbv hrf with
    | inl hsrc =>
        obtain ⟨h3, e3, a3, d3, ha3, _hw3, hloc3, hlt3, _hn3, _hv3⟩ := hsrc
        rw [hav] at ha3
        cases ha3
        exact ⟨hloc3, hlt3⟩
    | inr hzero =>
        cases hzero with
        | inl h01 =>
            obtain ⟨h01a, -, -⟩ := h01
            cases h01a with
            | inl h011 =>
                obtain ⟨_c, _base, _size, _gen, _own, _lab, _kind, _purp, _d, _ly, _shp, hz, -, -, -⟩ :=
                  h011
                rw [hav] at hz
                cases hz
            | inr h012 =>
                obtain ⟨_c, _h, hz, -⟩ := h012
                rw [hav] at hz
                cases hz
        | inr h02 =>
            cases h02 with
            | inl h02 =>
                obtain ⟨_v, hz, -, -⟩ := h02
                unfold Execution.Faults at hz
                rw [hav] at hz
                cases hz
            | inr h02 =>
                cases h02 with
                | inl h02 =>
                    obtain ⟨_l', _w, _hh, _ee, he1, -, -, -, -, -, -, -, -⟩ := h02
                    rw [hav] at he1
                    cases he1
                | inr h02 =>
                    cases h02 with
                    | inl h02 =>
                        obtain ⟨_c, _base, _size, _gen, _own, _lab, _kind, _purp, _d, _ly, _shp, _content, hz, -, -, -, -⟩ := h02
                        rw [hav] at hz
                        cases hz
                    | inr h02 =>
                        obtain ⟨hres, -, -, -⟩ := h02
                        obtain ⟨_, _, _, _, _, _, _, _, _, _, hevU, -⟩ := hres
                        rw [hav] at hevU
                        cases hevU
  exact ⟨h1, e1, a1, d1, h2, e2, a2, d2, hav, hbv, writes_true hkind, sc_releases hsc1,
    sc_acquires hsc2, hrf, hloclt.1, hloclt.2⟩

/-- Every step of `po ∪ rf ∪ co ∪ rb` is in `hbR` or in `psc` reachability (consistent, only
    `seq_cst` atomics, race-free over `hbR`). -/
theorem scEdge_embed {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) (hn : OnlyScB x) (hr : RaceFreeR x) {a b : Nat}
    (h : ScEdge x co a b) : HbR x a b ∨ Reach (Psc x co) a b := by
  cases h with
  | inl hpo => exact Or.inl (HbR.po hpo)
  | inr h =>
      cases h with
      | inl hrf =>
          have hne : a ≠ b := by
            rintro rfl
            exact rf_irreflB hk a hrf
          have hkf : ConflictB x a b :=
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
              have hkf : ConflictB x a b :=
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
              cases hrb with
              | inl hrb =>
                  obtain ⟨w', hrfw', hco, hrw⟩ := hrb
                  have hkf : ConflictB x a b :=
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
              | inr hinit =>
                  obtain ⟨hinitr, hwrb, hlocrb, hnerb⟩ := hinit
                  have hkf : ConflictB x a b := ⟨hnerb, hlocrb, Or.inr hwrb⟩
                  obtain ⟨h2, e2, a2, d2, hbv, _hk2, _hf2⟩ := hinitr
                  obtain ⟨h3, e3, a3, d3, hb3, _hk3⟩ := hwrb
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
def FoldedChainB (x : Execution) (co : Nat → Nat → Prop) (a b : Nat) : Prop :=
  HbR x a b ∨ ∃ c d, (c = a ∨ HbR x a c) ∧ Reach (Psc x co) c d ∧ (d = b ∨ HbR x d b)

theorem chain_link {x : Execution} {a b y : Nat} (hx : a = b ∨ HbR x a b)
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
theorem psc_glue {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) (hn : OnlyScB x) {c d c' d' : Nat}
    (h1 : Reach (Psc x co) c d) (hm : d = c' ∨ HbR x d c')
    (h2 : Reach (Psc x co) c' d') : Reach (Psc x co) c d' := by
  cases hm with
  | inl hm => rw [← hm] at h2; exact Reach.trans h1 h2
  | inr hm =>
      exact Reach.trans h1
        (Reach.trans (hbR_sc_psc hk hn (psc_reach_sc h1).2 (psc_reach_sc h2).1 hm) h2)

theorem FoldedChainB_trans {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) (hn : OnlyScB x) {a b e : Nat}
    (h1 : FoldedChainB x co a b) (h2 : FoldedChainB x co b e) : FoldedChainB x co a e := by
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
          exact Or.inr ⟨c, d', hc, psc_glue hk hn hcd (chain_link hd hc') hcd', hd'⟩

theorem FoldedChainB_irrefl {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) (hn : OnlyScB x) (a : Nat) : ¬ FoldedChainB x co a a := by
  rintro (h | ⟨c, d, hc, hcd, hd⟩)
  · exact hb_irrefl_of_wellFormed hk.wellFormed a (HbR_hb h)
  · cases chain_link hd hc with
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
    (hk : Rc11ConsistentB x co) (hn : OnlyScB x) (hr : RaceFreeR x) :
    ScConsistentB x co := by
  intro a ha
  have key : ∀ {u v : Nat}, Reach (ScEdge x co) u v → Reach (FoldedChainB x co) u v := by
    intro u v huv
    induction huv with
    | step hstep =>
        cases scEdge_embed hk hn hr hstep with
        | inl h => exact Reach.step (Or.inl h)
        | inr h => exact Reach.step (Or.inr ⟨_, _, Or.inl rfl, h, Or.inl rfl⟩)
    | trans _ _ ih1 ih2 => exact Reach.trans ih1 ih2
  have key2 : ∀ {u v : Nat}, Reach (FoldedChainB x co) u v → FoldedChainB x co u v := by
    intro u v huv
    induction huv with
    | step hstep => exact hstep
    | trans _ _ ih1 ih2 => exact FoldedChainB_trans hk hn ih1 ih2
  exact FoldedChainB_irrefl hk hn a (key2 (key ha))

/-- The reflexive-transitive closure of a relation on event indices. -/
def ReflReach (r : Nat → Nat → Prop) (a b : Nat) : Prop := a = b ∨ Reach r a b

/-- The reflexive closure of an acyclic relation is a partial order. -/
theorem reflReach_partialOrder {r : Nat → Nat → Prop} (h : Acyclic r) :
    IsPartialOrder Nat (ReflReach r) where
  refl _ := Or.inl rfl
  trans {a b c} hab hbc := by
    cases hab with
    | inl hab =>
        rw [hab]
        exact hbc
    | inr hab =>
        cases hbc with
        | inl hbc =>
            rw [← hbc]
            exact Or.inr hab
        | inr hbc => exact Or.inr (Reach.trans hab hbc)
  antisymm {a b} hab hba := by
    cases hab with
    | inl hab =>
        rw [hab]
    | inr hab =>
        cases hba with
        | inl hba =>
            rw [← hba]
        | inr hba => exact absurd (Reach.trans hab hba) (h _)

/-- Szpilrajn for an acyclic relation on event indices: a strict total order containing it. -/
theorem linear_extension {r : Nat → Nat → Prop} (h : Acyclic r) :
    ∃ T : Nat → Nat → Prop, (∀ a b c, T a b → T b c → T a c) ∧ (∀ a, ¬ T a a) ∧
      (∀ a b, a ≠ b → T a b ∨ T b a) ∧ (∀ a b, r a b → T a b) := by
  haveI := reflReach_partialOrder h
  obtain ⟨s, hs, hRs⟩ := extend_partialOrder (ReflReach r)
  haveI := hs
  refine ⟨fun a b => s a b ∧ a ≠ b, ?_, ?_, ?_, ?_⟩
  · intro a b c hab hbc
    refine ⟨IsTrans.trans (r := s) _ _ _ hab.1 hbc.1, ?_⟩
    rintro rfl
    exact hab.2 (Std.Antisymm.antisymm (r := s) _ _ hab.1 hbc.1)
  · intro a ha
    exact ha.2 rfl
  · intro a b hne
    cases Std.Total.total (r := s) a b with
    | inl h1 => exact Or.inl ⟨h1, hne⟩
    | inr h1 => exact Or.inr ⟨h1, fun e => hne e.symm⟩
  · intro a b hab
    refine ⟨hRs a b (Or.inr (Reach.step hab)), ?_⟩
    rintro rfl
    exact h a (Reach.step hab)

/-- A sequentially consistent execution is an interleaving on one memory: there is a strict
    total order of all indices (in particular of the events below `size`) extending program
    order and the write order, putting every read that names a source after the write it reads,
    in which no other write to the read's location lies between the two — every such read reads
    the last write before it. Initial reads are not covered by the last-write clause; they
    stand before every write by `Rb`'s initial clause. -/
theorem sc_interleaving {x : Execution} {co : Nat → Nat → Prop}
    (hk : Rc11ConsistentB x co) (hsc : ScConsistentB x co) :
    ∃ T : Nat → Nat → Prop, (∀ a b c, T a b → T b c → T a c) ∧ (∀ a, ¬ T a a) ∧
      (∀ a b, a ≠ b → T a b ∨ T b a) ∧ (∀ a b, x.po a b → T a b) ∧
      (∀ a b, co a b → T a b) ∧
      (∀ w r, Rf x w r → T w r ∧
        ∀ w', IsWrite x w' → SameLoc x w' r → T w' r → w' = w ∨ T w' w) := by
  obtain ⟨T, htr, hirr, htot, hext⟩ := linear_extension hsc
  refine ⟨T, htr, hirr, htot, fun a b h => hext a b (Or.inl h),
    fun a b h => hext a b (Or.inr (Or.inr (Or.inl h))), ?_⟩
  intro w r hrf
  refine ⟨hext w r (Or.inr (Or.inl hrf)), ?_⟩
  intro w' hw' ho hT
  by_cases he : w' = w
  · exact Or.inl he
  · have hort : SameLoc x w' w := by
      obtain ⟨l, hlw, hlr⟩ := rf_sameLoc hk hrf
      exact sameLoc_trans ho ⟨l, hlr, hlw⟩
    obtain ⟨l, hlw', hlw⟩ := hort
    cases hk.coWellFormed.total w' w l hlw' hlw hw' (hk.sourcesWrite w r hrf) he with
    | inl hmo => exact Or.inr (hext _ _ (Or.inr (Or.inr (Or.inl hmo))))
    | inr hmo =>
        have hne : r ≠ w' := by
          rintro rfl
          exact hirr _ hT
        have hrb : Rb x co r w' := Or.inl ⟨w, hrf, hmo, hne⟩
        exact absurd (htr _ _ _ hT (hext _ _ (Or.inr (Or.inr (Or.inr hrb))))) (hirr _)

end Gabbro.Core.Ref
