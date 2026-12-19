module

public import Core.Trusted.Proofs.K3.B.RunsB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The B guarantees at `p0` (assignment K3-B, part 2): every execution of machine B at `p0` keeps
  every guarantee, because every event it contains is classified (`b_class`): a send of
  context `0` at label `0` without release or authority, its tick and touch, an answer at
  label `0`, a transient run at `0` or `1`, a crash, noise or a write-back. No access,
  allocation, lock, clause, grant, share, spawn, switch, erasure or requirement occurs, the
  declared budget and limits are absent, recovery is everywhere and no protocol or reach is
  declared, so each guarantee of `BGuarantees` is vacuous, built in by `ExecutionOf`, or
  discharged at the send form.
-/

/-- The B guarantees conjunct of `GabbroGoal` for `M0` at `p0`: every execution keeps every
    guarantee. -/
theorem k3_bGuarantees : ∀ p h, M0.accepts p → M0.rowsHold p h → h.faults = false →
    h.cpuFaults = false → ∀ x, M0.execsB p h x → M0.BGuarantees p h x := by
  intro p h haccept hrows _ _ x hx
  have hp : p = p0 := (m0_accepts_iff p).mp haccept
  subst hp
  obtain ⟨-, -, hproto, hreach, hbudget, hmem, hhold, hrecover, -, -, hdurable⟩ := p0_declAt
  have hform : ∀ i e, x.event i = some e → BEventForm e := b_class hrows hx
  have hno_access : ∀ i hh e a d, x.event i ≠ some (.access hh e a d) := by
    intro i hh e a d hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨ld, hd2⟩ <;> simp_all only [reduceCtorEq]
  have hno_alloc : ∀ i c base size gen owner label kind purpose dur ly shp,
      x.event i ≠ some (.alloc c base size gen owner label kind purpose dur ly shp) := by
    intro i c base size gen owner label kind purpose dur ly shp hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨ld, hd2⟩ <;> simp_all only [reduceCtorEq]
  have hno_grant : ∀ i c d hh a shp, x.event i ≠ some (.grant c d hh a shp) := by
    intro i c d hh a shp hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨ld, hd2⟩ <;> simp_all only [reduceCtorEq]
  have hno_share : ∀ i c d hh shp, x.event i ≠ some (.share c d hh shp) := by
    intro i c d hh shp hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨ld, hd2⟩ <;> simp_all only [reduceCtorEq]
  have hno_spawn : ∀ i c c' d, x.event i ≠ some (.spawn c c' d) := by
    intro i c c' d hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨ld, hd2⟩ <;> simp_all only [reduceCtorEq]
  have hno_preempt : ∀ i c c' hs, x.event i ≠ some (.preempt c c' hs) := by
    intro i c c' hs hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨ld, hd2⟩ <;> simp_all only [reduceCtorEq]
  have hno_endCtx : ∀ i c, x.event i ≠ some (.endCtx c) := by
    intro i c hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨ld, hd2⟩ <;> simp_all only [reduceCtorEq]
  have hno_switch : ∀ i c d, x.event i ≠ some (.switchDomain c d) := by
    intro i c d hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨ld, hd2⟩ <;> simp_all only [reduceCtorEq]
  have hno_lockAcquire : ∀ i c l r, x.event i ≠ some (.lockAcquire c l r) := by
    intro i c l r hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨ld, hd2⟩ <;> simp_all only [reduceCtorEq]
  have hno_lockRelease : ∀ i c l, x.event i ≠ some (.lockRelease c l) := by
    intro i c l hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨ld, hd2⟩ <;> simp_all only [reduceCtorEq]
  have hno_ask : ∀ i c q, x.event i ≠ some (.ask c q) := by
    intro i c q hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨ld, hd2⟩ <;> simp_all only [reduceCtorEq]
  have hno_require : ∀ i c p, x.event i ≠ some (.require c p) := by
    intro i c p hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨ld, hd2⟩ <;> simp_all only [reduceCtorEq]
  have hno_clause : ∀ i c holds, x.event i ≠ some (.clause c holds) := by
    intro i c holds hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨ld, hd2⟩ <;> simp_all only [reduceCtorEq]
  have hno_crypto : ∀ i c key nonce purpose algo dur nf,
      x.event i ≠ some (.crypto c key nonce purpose algo dur nf) := by
    intro i c key nonce purpose algo dur nf hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨ld, hd2⟩ <;> simp_all only [reduceCtorEq]
  have hno_wrap : ∀ i c key dest, x.event i ≠ some (.wrap c key dest) := by
    intro i c key dest hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨ld, hd2⟩ <;> simp_all only [reduceCtorEq]
  have hno_ctEq : ∀ i c a b dur fa fb, x.event i ≠ some (.ctEq c a b dur fa fb) := by
    intro i c a b dur fa fb hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨ld, hd2⟩ <;> simp_all only [reduceCtorEq]
  have hno_erase : ∀ i c hh, x.event i ≠ some (.erase c hh) := by
    intro i c hh hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨ld, hd2⟩ <;> simp_all only [reduceCtorEq]
  have hno_free : ∀ i c hh d shp, x.event i ≠ some (.free c hh d shp) := by
    intro i c hh d shp hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨ld, hd2⟩ <;> simp_all only [reduceCtorEq]
  have hno_quarantine : ∀ i c hh, x.event i ≠ some (.quarantine c hh) := by
    intro i c hh hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨ld, hd2⟩ <;> simp_all only [reduceCtorEq]
  have hno_revoke : ∀ i c hh, x.event i ≠ some (.revoke c hh) := by
    intro i c hh hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | hd <;> first | (obtain ⟨ld, hd2⟩ := hd; cases hd2) | cases heq | simp_all only [reduceCtorEq]
  have hno_devWrite : ∀ i hh e, x.event i ≠ some (.devWrite hh e) := by
    intro i hh e hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨ld, hd2⟩ <;> simp_all only [reduceCtorEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine {
      wellFormed := hx.1.1
      spatial := ⟨⟨fun i hh e a d hi => (hno_access i hh e a d hi).elim,
        fun i hh e hi => (hno_devWrite i hh e hi).elim⟩,
        fun i c a b dd fa fb hi => (hno_ctEq i c a b dd fa fb hi).elim⟩
      temporal := ⟨?_, fun i c key dest hi => (hno_wrap i c key dest hi).elim,
        fun i c key nl v purpose algo dur nf hi =>
          (hno_crypto i c key (some (nl, v)) purpose algo dur nf hi).elim, ?_, ?_,
        fun i l w hh e hi hnew => ((hno_devWrite w hh e) hnew.1).elim⟩
      disjoint := hx.1.2.2.1.disjoint
      raceFree := ⟨fun i j h1 e1 a1 d1 h2 e2 a2 d2 hi => (hno_access i h1 e1 a1 d1 hi).elim,
        fun i j h e a d l w hh ee hi _ _ _ _ _ _ _ _ _ _ => (hno_access i h e a d hi).elim,
        fun i j l w hh ee h e a d _ _ _ _ _ hev' _ _ _ _ _ => (hno_devWrite w hh ee hev').elim⟩
      current := ⟨fun i hh e a d hi => (hno_access i hh e a d hi).elim, ?_,
        fun i c d hh a hi => (hno_grant i c d hh a hi).elim⟩
      noLeak := ⟨fun i c hh hi => (hno_endCtx i c hi).elim,
        fun i c l r hi => (hno_endCtx i c hi).elim,
        fun i c d hh hi => (hno_switch i c d hi).elim,
        fun i c d l r hi => (hno_switch i c d hi).elim,
        fun i c0 c hs l r hi => (hno_preempt i c0 c hs hi).elim⟩
      confined := fun i c d hh a hi => (hno_grant i c d hh a hi).elim
      lockDiscipline := ⟨fun i c l r hi => (hno_lockAcquire i c l r hi).elim,
        fun i c l hi => (hno_lockRelease i c l hi).elim⟩
      askProvenance := ?_
      constTime := fun i c a b dur fa fb n hi =>
        (hno_ctEq i c a b dur fa fb hi).elim
      noDownFlow := ?_
      cryptoHygiene := ⟨fun i hh e a d hi => (hno_access i hh e a d hi).elim,
        fun i c key nonce purpose algo dur nf hi =>
          (hno_crypto i c key nonce purpose algo dur nf hi).elim,
        fun i c key dest hi => (hno_wrap i c key dest hi).elim,
        fun i c a b dur fa fb hi => (hno_ctEq i c a b dur fa fb hi).elim,
        fun i c key dest j hh e a d hi => (hno_wrap i c key dest hi).elim,
        fun i c key dest j c' a b dur fa fb hi => (hno_wrap i c key dest hi).elim,
        fun i c key dest j c' hh hi => (hno_wrap i c key dest hi).elim⟩
      erasure := ⟨fun i c d' hi => (hno_switch i c d' hi).elim,
        fun i c d' hi => (hno_switch i c d' hi).elim⟩
      budgetsMet := ?_
      required := fun i c p hi => (hno_require i c p hi).elim
      crashConsistent := fun k _ img _ => hrecover img
      lockExclusive := hx.1.2.2.1.lockExclusive
      readsFrom := hx.1.2.2.1.readsFrom }
    · intro i ev c hh hi huses
      rcases hform i ev hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | hd <;>
        first | (rw [heq] at huses; cases huses) | (obtain ⟨ld, hd2⟩ := hd; rw [hd2] at huses; cases huses)
    · intro f g base gen hf _
      rcases hf with ⟨c, hh, d, shp, he⟩ | ⟨c, hh, he⟩ | ⟨c, hh, he⟩
      · exact (hno_free f c hh d shp he.1).elim
      · exact (hno_quarantine f c hh he.1).elim
      · exact (hno_revoke f c hh he.1).elim
    · intro a b base sz1 _sz2 gen o1 o2 l1 l2 k1 k2 p1 _p2 h1 _
      obtain ⟨c, dur, ly, shp, ha⟩ := h1
      exact (hno_alloc a c base sz1 gen o1 l1 k1 p1 dur ly shp ha).elim
    · intro i c m ch r a hi
      rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | heq |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | hd <;> first | (obtain ⟨ld, hd2⟩ := hd; cases hd2) | cases heq | simp_all only [reduceCtorEq]
    · intro i e a c m hi hcite _
      rcases hform i e hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | heq |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | hd <;>
        first | (rw [heq] at hcite; cases hcite) | (obtain ⟨ld, hd2⟩ := hd; rw [hd2] at hcite; cases hcite)
    · intro i c m ch r a hi
      rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | heq |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | hd
      · cases heq
        rfl
      all_goals first | (obtain ⟨ld, hd2⟩ := hd; cases hd2) | cases heq | simp_all only [reduceCtorEq]
    · intro d b hb
      rw [hbudget d] at hb
      cases hb
  · intro i d lim hlim
    rw [hmem d] at hlim
    cases hlim
  · refine ⟨fun i hh e a d hi _ _ _ => (hno_access i hh e a d hi).elim,
      fun i hh e hi _ _ _ => (hno_devWrite i hh e hi).elim⟩
  · intro i c holds hi
    exact (hno_clause i c holds hi).elim
  · refine ⟨?_, fun i c d hh a shp hi => (hno_grant i c d hh a shp hi).elim,
      fun i c d hh shp hi => (hno_share i c d hh shp hi).elim,
      fun i c c' dd hi => (hno_spawn i c c' dd hi).elim⟩
    intro i c d hh hi
    rcases hi with ⟨a, shp, ha⟩ | ⟨shp, ha⟩
    · exact (hno_grant i c d hh a shp ha).elim
    · exact (hno_share i c d hh shp ha).elim
  · intro i c d hh shp hi
    exact (hno_share i c d hh shp hi).elim
  · intro i c l rank lim hi
    exact (hno_lockAcquire i c l rank hi).elim
  · intro i c m ch a hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | hd <;> first | (obtain ⟨ld, hd2⟩ := hd; cases hd2) | cases heq | simp_all only [reduceCtorEq]
  · refine ⟨fun i hh e a d hi => (hno_access i hh e a d hi).elim,
      fun i c hh d shp hi => (hno_free i c hh d shp hi).elim,
      fun i c hh hi => (hno_erase i c hh hi).elim, ?_,
      fun i hh e hi => (hno_devWrite i hh e hi).elim,
      fun i c base size gen owner label kind purpose dur ly shp hi =>
        (hno_alloc i c base size gen owner label kind purpose dur ly shp hi).elim⟩
    intro i c base size gen owner label kind purpose dur ly shp hi
    exact (hno_alloc i c base size gen owner label kind purpose dur ly shp hi).elim
  · intro ch ts hts
    rw [hproto ch] at hts
    cases hts
  · intro i e hi
    rcases hform i e hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | hd <;>
      first
        | (rw [heq]
           show ∀ r, (M0.decl p0).reach 0 = some r → 0 ∈ r.1
           intro r hr
           rw [hreach 0] at hr
           cases hr)
        | (rw [heq]
           exact True.intro)
        | (obtain ⟨ld, hd2⟩ := hd; rw [hd2]; exact True.intro)
  · intro j c q hi
    exact (hno_ask j c q hi).elim
  · refine ⟨fun i c d hi => (hno_spawn i c 0 d hi).elim,
      fun i j c1 c2 c' d1 d2 hi => (hno_spawn i c1 c' d1 hi).elim,
      fun j c c' hs hi => (hno_preempt j c c' hs hi).elim⟩
  · intro i j c c' l r r' hi
    exact (hno_lockAcquire i c l r hi).elim
  · refine ⟨fun i j hh e a d c hh' hi => (hno_access i hh e a d hi).elim, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j e l h2 e2 a2 d2 hi hlm hj _ _
      rcases hform i e hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l2, heq⟩ | hd <;>
        first | (obtain ⟨ld, hd2⟩ := hd; rw [hd2] at hlm; rcases hlm with hu | hu <;> simp only [Ev.ReadsMem, Ev.WritesMem] at hu) |
          (rw [heq] at hlm; rcases hlm with hu | hu <;> simp only [Ev.ReadsMem, Ev.WritesMem] at hu) |
          simp_all only [reduceCtorEq]
    · intro i j e e' l hi hj hwm hrm _
      rcases hform i e hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l2, heq⟩ | hd <;>
        first | (obtain ⟨ld, hd2⟩ := hd; rw [hd2] at hwm; simp only [Ev.WritesMem] at hwm) |
          (rw [heq] at hwm; simp only [Ev.WritesMem] at hwm) | simp_all only [reduceCtorEq]
    · intro i j e l c hh hi hlm hj _
      rcases hform i e hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l2, heq⟩ | hd <;>
        first | (obtain ⟨ld, hd2⟩ := hd; rw [hd2] at hlm; rcases hlm with hu | hu <;> simp only [Ev.ReadsMem, Ev.WritesMem] at hu) |
          (rw [heq] at hlm; rcases hlm with hu | hu <;> simp only [Ev.ReadsMem, Ev.WritesMem] at hu) |
          simp_all only [reduceCtorEq]
    · intro i j hh e c hh' hi hj hb hg
      exact (hno_devWrite i hh e hi).elim
    · intro i j l w hh ee c hh2 hi hj hev' _ _ _ _ _ _ _
      exact (hno_devWrite w hh ee hev').elim
  · refine ⟨?_, ?_⟩
    · intro i e c hh hi huse
      rcases hform i e hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | hd <;>
        first | (obtain ⟨ld, hd2⟩ := hd; rw [hd2] at huse; simp only [Ev.Uses] at huse <;> rcases huse with hu | ⟨d, a, shp, hu⟩ | ⟨d, shp, hu⟩ <;> cases hu) |
          (rw [heq] at huse; rcases huse with hu | ⟨d, a, shp, hu⟩ | ⟨d, shp, hu⟩ <;> cases hu) |
          simp_all only [reduceCtorEq]
    · intro a base size gen owner label kind purpose b n _ hdur
      rw [hdurable] at hdur
      cases hdur
  · refine ⟨fun i c d hi => (hno_switch i c d hi).elim,
      fun i c c' d hi => (hno_spawn i c c' d hi).elim⟩

end Gabbro.Core.Goal
