module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBLegs2.LabEndsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  The `BGuarantees` leg over B at `p_ends` (assignment K3-W8, continuation r4;
  LegsGoal:31-32): every execution keeps every guarantee, because every event is
  classified (`pEnds_b_class`): the ask, a tick or touch, an answer at label `0`, a
  transient run at a body address, the loop send at label `0`, the end, or a hardware
  event. No access, allocation, lock, clause, grant, share, spawn, switch, crypto or
  requirement occurs, the declared budget and limits are absent, recovery is
  everywhere and no protocol or reach is declared, so each guarantee is built in by
  `ExecutionOf`, discharged at the classified form, or vacuous; `AskOnce` is
  `AskOnceEndsB` and the send label is `0` by `LabEndsB`.
-/

/-- The `BGuarantees` leg (LegsGoal:31-32) at `p_ends`. -/
theorem k3m1_pEnds_bGuaranteesB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_ends h) (_hf : h.faults = false) (_hc : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p_ends h x) : M.BGuarantees p_ends h x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hproto, -, hreach, -, hbudget, hmem, hhold, -,
    hrecover, -, -, -, hdurable, -, -⟩ := pEnds_declB
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlab⟩ :=
    pEnds_declB
  have hform : ∀ i e, x.event i = some e → endsBEventForm e :=
    (pEnds_b_class hE hrows hx).1
  have hno_access : ∀ i hh e a d, x.event i ≠ some (.access hh e a d) := by
    intro i hh e a d hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  have hno_devWrite : ∀ i hh e, x.event i ≠ some (.devWrite hh e) := by
    intro i hh e hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  have hno_alloc : ∀ i c base size gen owner label kind purpose dur ly shp,
      x.event i ≠ some (.alloc c base size gen owner label kind purpose dur ly shp) := by
    intro i c base size gen owner label kind purpose dur ly shp hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  have hno_grant : ∀ i c d hh a shp, x.event i ≠ some (.grant c d hh a shp) := by
    intro i c d hh a shp hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  have hno_share : ∀ i c d hh shp, x.event i ≠ some (.share c d hh shp) := by
    intro i c d hh shp hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  have hno_spawn : ∀ i c c' d, x.event i ≠ some (.spawn c c' d) := by
    intro i c c' d hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  have hno_preempt : ∀ i c c' hs, x.event i ≠ some (.preempt c c' hs) := by
    intro i c c' hs hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  have hno_switch : ∀ i c d, x.event i ≠ some (.switchDomain c d) := by
    intro i c d hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  have hno_lockAcquire : ∀ i c l r, x.event i ≠ some (.lockAcquire c l r) := by
    intro i c l r hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  have hno_lockRelease : ∀ i c l, x.event i ≠ some (.lockRelease c l) := by
    intro i c l hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  have hno_lockWait : ∀ i c l, x.event i ≠ some (.lockWait c l) := by
    intro i c l hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  have hno_require : ∀ i c p, x.event i ≠ some (.require c p) := by
    intro i c p hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  have hno_clause : ∀ i c holds, x.event i ≠ some (.clause c holds) := by
    intro i c holds hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  have hno_crypto : ∀ i c key nonce purpose algo dur nf,
      x.event i ≠ some (.crypto c key nonce purpose algo dur nf) := by
    intro i c key nonce purpose algo dur nf hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  have hno_wrap : ∀ i c key dest, x.event i ≠ some (.wrap c key dest) := by
    intro i c key dest hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  have hno_ctEq : ∀ i c a b dur fa fb, x.event i ≠ some (.ctEq c a b dur fa fb) := by
    intro i c a b dur fa fb hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  have hno_erase : ∀ i c hh, x.event i ≠ some (.erase c hh) := by
    intro i c hh hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  have hno_free : ∀ i c hh d shp, x.event i ≠ some (.free c hh d shp) := by
    intro i c hh d shp hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  have hno_quarantine : ∀ i c hh, x.event i ≠ some (.quarantine c hh) := by
    intro i c hh hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  have hno_revoke : ∀ i c hh, x.event i ≠ some (.revoke c hh) := by
    intro i c hh hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  have hno_protect : ∀ i c hh, x.event i ≠ some (.protect c hh) := by
    intro i c hh hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  have hNoLeak : NoLeak x := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c hhh _ hholds _
      obtain ⟨s, -, hgives, -⟩ := hholds
      rcases hgives with ⟨size, owner, label, kind, purpose, dur, ly, shp, hev, -⟩ |
        ⟨d, a, shp, hev⟩ | ⟨d, shp, hev⟩ | ⟨h0, hev, -, -⟩ | ⟨c', hs, hev, -, -⟩
      · exact (hno_alloc s c hhh.base size hhh.gen owner label kind purpose dur ly shp hev).elim
      · exact (hno_grant s d c hhh a shp hev).elim
      · exact (hno_share s d c hhh shp hev).elim
      · exact (hno_protect s c h0 hev).elim
      · exact (hno_preempt s c c' hs hev).elim
    · intro i c l r _
      exact ⟨fun a ha => (hno_lockAcquire a c l r ha).elim,
        fun w hw => (hno_lockWait w c l hw).elim⟩
    · intro i c d _ hi
      exact (hno_switch i c d hi).elim
    · intro i c d l r hi
      exact (hno_switch i c d hi).elim
    · intro i c0 c hs l r hi
      exact (hno_preempt i c0 c hs hi).elim
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine {
      wellFormed := hx.1.1
      spatial := ⟨⟨fun i hh e a d hi => (hno_access i hh e a d hi).elim,
        fun i hh e hi => (hno_devWrite i hh e hi).elim⟩,
        fun i c a b dd fa fb hi => (hno_ctEq i c a b dd fa fb hi).elim⟩
      temporal := ⟨?_, fun i c key dest hi => (hno_wrap i c key dest hi).elim,
        fun i c key nl v purpose algo dur nf hi =>
          (hno_crypto i c key (some (nl, v)) purpose algo dur nf hi).elim, ?_, ?_, ?_⟩
      disjoint := hx.1.2.2.1.disjoint
      raceFree := ⟨fun i j h1 e1 a1 d1 h2 e2 a2 d2 hi =>
        (hno_access i h1 e1 a1 d1 hi).elim,
        fun i j hh e a d l w hh' e' hi => (hno_access i hh e a d hi).elim,
        fun i j l w hh' e' hh e a d _ hj => (hno_access j hh e a d hj).elim⟩
      current := ⟨fun i hh e a d hi => (hno_access i hh e a d hi).elim, ?_,
        fun i c d hh a shp hi => (hno_grant i c d hh a shp hi).elim⟩
      noLeak := hNoLeak
      confined := fun i c d hh a shp hi => (hno_grant i c d hh a shp hi).elim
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
      rcases hform i ev hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> rw [heq] at huses <;> cases huses
    · intro f g base gen hf _
      rcases hf with ⟨c, hh, d, shp, he⟩ | ⟨c, hh, he⟩ | ⟨c, hh, he⟩
      · exact (hno_free f c hh d shp he.1).elim
      · exact (hno_quarantine f c hh he.1).elim
      · exact (hno_revoke f c hh he.1).elim
    · intro a b base sz1 _sz2 gen o1 o2 l1 l2 k1 k2 p1 _p2 h1 _
      obtain ⟨c, dur, ly, shp, ha⟩ := h1
      exact (hno_alloc a c base sz1 gen o1 l1 k1 p1 dur ly shp ha).elim
    · intro i l w hh e _ hw
      exact (hno_devWrite w hh e hw.1).elim
    · intro i c m ch r a hi
      rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
    · intro i e a c m hi hcite _
      rcases hform i e hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> rw [heq] at hcite <;> cases hcite
    · intro i c m ch r a hi
      rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m2, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · simp only [Ev.send.injEq] at heq
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
        have hx2 := hx
        obtain ⟨hEx2, -, hrecv2, -, -, -⟩ := hx2
        have hlabx : ∀ j m, x.event j = some (.recv 0 m) → m.label = 0 := by
          intro j m hj
          rw [(hrecv2 j 0 m hj).1]
          exact hlab m.qid
        obtain ⟨evs0, hevOf0, -, hth0⟩ := pEnds_thread0 hE hrows hx
        have hmem : (i, .send 0 m 0 false none) ∈ evs0 :=
          hevOf0.1 i _ hi (Or.inl ⟨rfl, rfl⟩)
        have hlabel : m.label = 0 :=
          thread_ends_send_label (fun pc i' hi' => pEnds_instr_cases hE hi')
            (pEnds_entry hE 0) (pEnds_rowsHold_faultfree hE hrows).2 hlabx hth0
            (endsInvX_init (pEnds_entry hE 0) x).1
            ⟨fun r => rfl, fun r => rfl, fun e he => by cases he⟩
            (i, .send 0 m 0 false none) hmem m 0 false none rfl
        show m.label &&& 0 = m.label
        rw [hlabel]
        rfl
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
    · intro d b hb
      have hb' : (Decl.ofText p_ends).budget d = some b := hb
      rw [hbudget d] at hb'
      cases hb'
  · intro i d lim hlim
    have hlim' : (Decl.ofText p_ends).memLimit d = some lim := hlim
    rw [hmem d] at hlim'
    cases hlim'
  · refine ⟨fun i hh e a d hi => (hno_access i hh e a d hi).elim,
      fun i hh e hi => (hno_devWrite i hh e hi).elim⟩
  · intro i c holds hi
    exact (hno_clause i c holds hi).elim
  · refine ⟨?_, fun i c d hh a shp hi => (hno_grant i c d hh a shp hi).elim,
      fun i c d hh shp hi => (hno_share i c d hh shp hi).elim,
      fun i c c' d hi => (hno_spawn i c c' d hi).elim⟩
    intro i c d hh hi
    rcases hi with ⟨a, shp, ha⟩ | ⟨shp, ha⟩
    · exact (hno_grant i c d hh a shp ha).elim
    · exact (hno_share i c d hh shp ha).elim
  · intro i c d hh shp hi
    exact (hno_share i c d hh shp hi).elim
  · intro i c l rank lim hi
    exact (hno_lockAcquire i c l rank hi).elim
  · intro i c m ch a hi
    rcases hform i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  · refine ⟨fun i hh e a d hi => (hno_access i hh e a d hi).elim,
      fun i c hh d shp hi => (hno_free i c hh d shp hi).elim,
      fun i c hh hi => (hno_erase i c hh hi).elim, ?_,
      fun i hh e hi => (hno_devWrite i hh e hi).elim,
      fun i c base size gen owner label kind purpose dur ly shp hi =>
        (hno_alloc i c base size gen owner label kind purpose dur ly shp hi).elim⟩
    intro i c base size gen owner label kind purpose dur ly shp hi
    exact (hno_alloc i c base size gen owner label kind purpose dur ly shp hi).elim
  · intro ch ts hts
    have hts' : (Decl.ofText p_ends).protocol ch = some ts := hts
    rw [hproto ch] at hts'
    cases hts'
  · intro i e hi
    rcases hform i e hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;>
      first
        | (rw [heq]
           show ∀ r, (M.decl p_ends).reach 0 = some r → 0 ∈ r.2
           intro r hr
           have hr' : (Decl.ofText p_ends).reach 0 = some r := hr
           rw [hreach 0] at hr'
           cases hr')
        | (rw [heq]
           show ∀ r, (M.decl p_ends).reach 0 = some r → 0 ∈ r.1
           intro r hr
           have hr' : (Decl.ofText p_ends).reach 0 = some r := hr
           rw [hreach 0] at hr'
           cases hr')
        | (rw [heq]
           exact True.intro)
  · exact pEnds_askOnce hE hrows hx
  · refine ⟨fun i c d hi => (hno_spawn i c 0 d hi).elim,
      fun i j c1 c2 c' d1 d2 hi => (hno_spawn i c1 c' d1 hi).elim,
      fun j c c' hs hi => (hno_preempt j c c' hs hi).elim⟩
  · intro i j c c' l r r' hi
    exact (hno_lockAcquire i c l r hi).elim
  · refine ⟨fun i j hh e a d c hh' hi => (hno_access i hh e a d hi).elim, ?_, ?_,
      fun i j e l c hh _ _ hj => (hno_erase j c hh hj).elim,
      fun i j hh e c hh' hi => (hno_devWrite i hh e hi).elim,
      fun i j l w hh' e' c hh _ hj => (hno_erase j c hh hj).elim⟩
    · intro i j e l h2 e2 a2 d2 _ _ hj
      exact (hno_access j h2 e2 a2 d2 hj).elim
    · intro i j e e' l hi _ hwm
      rcases hform i e hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> rw [heq] at hwm <;> simp only [Ev.WritesMem] at hwm
  · refine ⟨?_, ?_⟩
    · intro i e c hh hi huse
      rcases hform i e hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> rw [heq] at huse <;>
          rcases huse with hu | ⟨d, a, shp, hu⟩ | ⟨d, shp, hu⟩ <;>
        cases hu
    · intro a base size gen owner label kind purpose b n _ hdur
      rw [hdurable] at hdur
      cases hdur
  · refine ⟨fun i c d hi => (hno_switch i c d hi).elim,
      fun i c c' d hi => (hno_spawn i c c' d hi).elim⟩

end Gabbro.Core.Goal.M1.ProbB
