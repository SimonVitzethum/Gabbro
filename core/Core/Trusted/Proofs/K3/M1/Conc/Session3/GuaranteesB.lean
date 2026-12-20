module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.AskB
public import Core.Trusted.Proofs.K3.M1.Conc.Session3.RunsBClass

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The B guarantees of the session body (assignment K3-W5b, task 3): every execution
  keeps every guarantee, because every event it contains is classified
  (`sess_b_class`): an ask of context `0`, a send of context `0` at label `0`
  without release or authority, its tick and touch, an answer at label `0`, a
  transient run at a body address, a crash, a fault, noise or a write-back. No
  access, allocation, lock, clause, grant, share, spawn, switch, erasure or
  requirement occurs, the declared budget and limits are absent, recovery is
  everywhere and no protocol or reach is declared, so each guarantee is vacuous,
  built in by `ExecutionOf`, or discharged at the send form; the asks are once
  per start (`sess_askOnceB`, from `thread_ask_props`). This is the `f1_bGuarantees`
  proof over the classified form.
-/

/-- Asks are once per start in an execution of the session body: an ask counted
    before an ask at `j` with no crash between the two would lie in the
    continuation thread of the earlier ask, where the only asks stand after a
    crash, so the counted ask count at an ask is `0`. -/
theorem sess_askOnceB {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {h : Hw} (hc : h.cpuFaults = false) {x : Execution} (hx : M.execsB txt h x) :
    AskOnce x := by
  have hx2 := hx
  obtain ⟨hexec, -, hrecvB, -, -, -⟩ := hx
  obtain ⟨hwf, -, -, -, -, -, -, -, -, -, hctxs, -⟩ := hexec
  have hrecv : ∀ (c : Ctx) (j : Nat) (m : Message), x.event j = some (.recv c m) →
      m.label = 0 ∧ m.payload < 2 ^ 64 := by
    intro c j m hj
    obtain ⟨h1, h2⟩ := hrecvB j c m hj
    rw [labelOfText_eq_qlabel, F.qlabelF] at h1
    exact ⟨h1, h2⟩
  intro j c q hj
  have hform := sess_b_class F hc hx2 j _ hj
  rcases hform with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
    ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
    ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩
  · cases heq
    suffices h0 : x.askCount j 0 0 = 0 by rw [h0]; exact Nat.zero_le _
    unfold Execution.askCount
    rw [List.countP_eq_zero]
    intro k hk htrue
    have hklt : k < j := List.mem_range.mp hk
    obtain ⟨hkask, hnc⟩ : x.event k = some (.ask 0 0) ∧ ¬ x.CrashBetween k j := by
      cases hek : x.event k with
      | none => simp only [hek, reduceCtorEq] at htrue
      | some e =>
        cases e with
        | ask c' q' =>
          simp only [hek, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true,
            decide_eq_false_iff_not] at htrue
          exact ⟨by simp only [hek, htrue.1.1, htrue.1.2],
            by
              classical
              intro hcb
              simp only [decide_eq_true hcb, Bool.not_true, Bool.false_eq_true, and_false] at htrue⟩
        | _ => simp only [hek, reduceCtorEq] at htrue
    obtain ⟨evs, hevOf, hcInfo⟩ := hctxs 0
    have hth : Thread x (M.code txt) h 0 (TCtl.init (M.code txt) 0) evs :=
      (hcInfo.1 (F.outsideF 0)).1
    have hmemk : (k, .ask 0 0) ∈ evs := hevOf.1 k _ hkask (Or.inl ⟨rfl, rfl⟩)
    have hmemj : (j, .ask 0 0) ∈ evs := hevOf.1 j _ hj (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨hA, hD⟩ := thread_ask_props F hc hrecv hth (sessBInv_init F 0)
    obtain ⟨pre, t2, evs2, hdecompk, hth2, hinv2, howed2⟩ := hD _ hmemk rfl
    obtain ⟨hA2, -⟩ := thread_ask_props F hc hrecv hth2 hinv2
    have hpair := hevOf.2.2
    rw [hdecompk] at hmemj hpair
    simp only [List.mem_append, List.mem_cons] at hmemj
    rcases hmemj with hjpre | hjk | hjev2
    · have hcross := (List.pairwise_append.mp hpair).2.2 _ hjpre _ List.mem_cons_self
      have hlt := hwf.hbForward j k hcross
      omega
    · simp only [Prod.mk.injEq] at hjk
      have hjk1 : j = k := hjk.1
      omega
    · rcases hA2 _ hjev2 rfl with hleft | hright
      · exact howed2 hleft.2
      · obtain ⟨pre', suf', qq, hdecomp2, hqq, hjm⟩ := hright
        have hqmem2 : qq ∈ evs2 := by
          rw [hdecomp2]
          exact List.mem_append.mpr (Or.inr List.mem_cons_self)
        have hqmem : qq ∈ evs := by
          rw [hdecompk]
          exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hqmem2)))
        obtain ⟨hqev, -⟩ := hevOf.2.1 qq hqmem
        rw [hqq] at hqev
        have hpair2 : List.Pairwise (fun p q => Hb x p.1 q.1) ((k, .ask 0 0) :: evs2) :=
          (List.pairwise_append.mp hpair).2.1
        have hbkq : Hb x k qq.1 := (List.pairwise_cons.mp hpair2).1 qq hqmem2
        have hpair3 : List.Pairwise (fun p q => Hb x p.1 q.1) evs2 :=
          (List.pairwise_cons.mp hpair2).2
        rw [hdecomp2] at hpair3
        have hbqj : Hb x qq.1 j :=
          (List.pairwise_cons.mp (List.pairwise_append.mp hpair3).2.1).1 (j, .ask 0 0) hjm
        exact hnc ⟨qq.1, hqev, hbkq, hbqj⟩
  all_goals cases heq

/-- Every execution of the session body keeps every B guarantee. -/
theorem k3m1_sessFam_bGuarantees {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {h : Hw} (hc : h.cpuFaults = false) {x : Execution} (hx : M.execsB txt h x) :
    M.BGuarantees txt h x := by
  have hform : ∀ i e, x.event i = some e → SessBEventForm e :=
    sess_b_class F hc hx
  have hno_access : ∀ i hh e a d, x.event i ≠ some (.access hh e a d) := by
    intro i hh e a d hi
    rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_devWrite : ∀ i hh e, x.event i ≠ some (.devWrite hh e) := by
    intro i hh e hi
    rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_alloc : ∀ i c base size gen owner label kind purpose dur ly shp,
      x.event i ≠ some (.alloc c base size gen owner label kind purpose dur ly shp) := by
    intro i c base size gen owner label kind purpose dur ly shp hi
    rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_grant : ∀ i c d hh a shp, x.event i ≠ some (.grant c d hh a shp) := by
    intro i c d hh a shp hi
    rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_share : ∀ i c d hh shp, x.event i ≠ some (.share c d hh shp) := by
    intro i c d hh shp hi
    rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_spawn : ∀ i c c' d, x.event i ≠ some (.spawn c c' d) := by
    intro i c c' d hi
    rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_preempt : ∀ i c c' hs, x.event i ≠ some (.preempt c c' hs) := by
    intro i c c' hs hi
    rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_endCtx : ∀ i c, x.event i ≠ some (.endCtx c) := by
    intro i c hi
    rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_switch : ∀ i c d, x.event i ≠ some (.switchDomain c d) := by
    intro i c d hi
    rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_lockAcquire : ∀ i c l r, x.event i ≠ some (.lockAcquire c l r) := by
    intro i c l r hi
    rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_lockRelease : ∀ i c l, x.event i ≠ some (.lockRelease c l) := by
    intro i c l hi
    rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_require : ∀ i c p, x.event i ≠ some (.require c p) := by
    intro i c p hi
    rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_clause : ∀ i c holds, x.event i ≠ some (.clause c holds) := by
    intro i c holds hi
    rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_crypto : ∀ i c key nonce purpose algo dur nf,
      x.event i ≠ some (.crypto c key nonce purpose algo dur nf) := by
    intro i c key nonce purpose algo dur nf hi
    rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_wrap : ∀ i c key dest, x.event i ≠ some (.wrap c key dest) := by
    intro i c key dest hi
    rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_ctEq : ∀ i c a b dur fa fb, x.event i ≠ some (.ctEq c a b dur fa fb) := by
    intro i c a b dur fa fb hi
    rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_erase : ∀ i c hh, x.event i ≠ some (.erase c hh) := by
    intro i c hh hi
    rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_free : ∀ i c hh d shp, x.event i ≠ some (.free c hh d shp) := by
    intro i c hh d shp hi
    rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_quarantine : ∀ i c hh, x.event i ≠ some (.quarantine c hh) := by
    intro i c hh hi
    rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_revoke : ∀ i c hh, x.event i ≠ some (.revoke c hh) := by
    intro i c hh hi
    rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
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
      noLeak := ⟨fun i c hh hi => (hno_endCtx i c hi).elim,
        fun i c l r hi => (hno_endCtx i c hi).elim,
        fun i c d hh hi => (hno_switch i c d hi).elim,
        fun i c d l r hi => (hno_switch i c d hi).elim,
        fun i c0 c hs l r hi => (hno_preempt i c0 c hs hi).elim⟩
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
      crashConsistent := fun k _ img _ => F.recoverF img
      lockExclusive := hx.1.2.2.1.lockExclusive
      readsFrom := hx.1.2.2.1.readsFrom }
    · intro i ev c hh hi huses
      rcases hform i ev hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
        ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;>
        rw [heq] at huses <;> cases huses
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
      rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
        ⟨m2, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
    · intro i e a c m hi hcite _
      rcases hform i e hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
        ⟨m2, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;>
        rw [heq] at hcite <;> cases hcite
    · intro i c m ch r a hi
      rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
        ⟨m2, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩
      · cases heq
      · cases heq
        show (0 : Nat) &&& 0 = 0
        rfl
      all_goals cases heq
    · intro d b hb
      rw [F.budgetF d] at hb
      cases hb
  · intro i d lim hlim
    rw [F.memLimitF d] at hlim
    cases hlim
  · refine ⟨fun i hh e a d hi => (hno_access i hh e a d hi).elim,
      fun i hh e hi => (hno_devWrite i hh e hi).elim⟩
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
    rcases hform i _ hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m2, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · refine ⟨fun i hh e a d hi => (hno_access i hh e a d hi).elim,
      fun i c hh d shp hi => (hno_free i c hh d shp hi).elim,
      fun i c hh hi => (hno_erase i c hh hi).elim, ?_,
      fun i hh e hi => (hno_devWrite i hh e hi).elim,
      fun i c base size gen owner label kind purpose dur ly shp hi =>
        (hno_alloc i c base size gen owner label kind purpose dur ly shp hi).elim⟩
    intro i c base size gen owner label kind purpose dur ly shp hi
    exact (hno_alloc i c base size gen owner label kind purpose dur ly shp hi).elim
  · intro ch ts hts
    rw [F.protocolF ch] at hts
    cases hts
  · intro i e hi
    rcases hform i e hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;>
      first
        | (rw [heq]
           show ∀ r, (M.decl txt).reach 0 = some r → 0 ∈ r.1
           intro r hr
           rw [F.reachF 0] at hr
           cases hr)
        | (rw [heq]
           show ∀ r, (M.decl txt).reach 0 = some r → 0 ∈ r.2
           intro r hr
           rw [F.reachF 0] at hr
           cases hr)
        | (rw [heq]
           exact True.intro)
  · exact sess_askOnceB F hc hx
  · refine ⟨fun i c d hi => (hno_spawn i c 0 d hi).elim,
      fun i j c1 c2 c' d1 d2 hi => (hno_spawn i c1 c' d1 hi).elim,
      fun j c c' hs hi => (hno_preempt j c c' hs hi).elim⟩
  · intro i j c c' l r r' hi
    exact (hno_lockAcquire i c l r hi).elim
  · refine ⟨fun i j hh e a d c hh' hi => (hno_access i hh e a d hi).elim, ?_, ?_, ?_,
      fun i j hh e c hh' hi => (hno_devWrite i hh e hi).elim,
      fun i j l w hh' e' c hh _ hj => (hno_erase j c hh hj).elim⟩
    · intro i j e l _ _ _ _ hi hlm
      rcases hform i e hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
        ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;>
        rw [heq] at hlm <;> rcases hlm with hu | hu <;>
        simp only [Ev.ReadsMem, Ev.WritesMem] at hu
    · intro i j e e' l hi _ hwm _
      rcases hform i e hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
        ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;>
        rw [heq] at hwm <;> simp only [Ev.WritesMem] at hwm
    · intro i j e l c hh hi hlm _
      rcases hform i e hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
        ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;>
        rw [heq] at hlm <;> rcases hlm with hu | hu <;>
        simp only [Ev.ReadsMem, Ev.WritesMem] at hu
  · refine ⟨?_, ?_⟩
    · intro i e c hh hi huse
      rcases hform i e hi with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
        ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;>
        rw [heq] at huse <;> rcases huse with hu | ⟨d, a, shp, hu⟩ | ⟨d, shp, hu⟩ <;> first | cases hu | exact absurd hu (by decide)
    · intro a base size gen owner label kind purpose b n _ hdur
      rw [F.durableF] at hdur
      cases hdur
  · refine ⟨fun i c d hi => (hno_switch i c d hi).elim,
      fun i c c' d hi => (hno_spawn i c c' d hi).elim⟩

/-- The B guarantees at `p_sessA`. -/
theorem k3m1_sessA_bGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (_hr : M.rowsHold p_sessA h) (hc : h.cpuFaults = false) {x : Execution}
    (hx : M.execsB p_sessA h x) :
    M.BGuarantees p_sessA h x :=
  k3m1_sessFam_bGuarantees (sessFacts_p_sessA hE) hc hx

/-- The B guarantees at `p_sessB`. -/
theorem k3m1_sessB_bGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (_hr : M.rowsHold p_sessB h) (hc : h.cpuFaults = false) {x : Execution}
    (hx : M.execsB p_sessB h x) :
    M.BGuarantees p_sessB h x :=
  k3m1_sessFam_bGuarantees (sessFacts_p_sessB hE) hc hx

end Gabbro.Core.Goal.M1.Session
