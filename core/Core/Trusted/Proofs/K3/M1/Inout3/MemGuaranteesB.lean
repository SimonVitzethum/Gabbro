module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemRunsBClass
public import Core.Trusted.Proofs.K3.M1.Inout3.MemOrderB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The B guarantees for `p_mem` (assignment K3-W2b), under the hypothesis that no
  512-word allocation at label `0` fails in the execution: every execution of
  machine B keeps every guarantee, because every event it contains is classified
  (`b_class_mem`): the allocation of context `0`'s 512-word cell, its sequential
  store and load, its send at label `0`, ticks, touches, answers at label `0`,
  transient runs at body addresses, crashes, noise and write-backs. The allocation
  creating the accessed cell precedes the access with no crash between
  (`thread_mem_alloc_before`), which gives spatial safety, temporal safety, typing,
  stores within label and crash scoping; no ask, grant, share, spawn, switch, lock,
  clause, wrap, comparison, cryptographic step, erasure, free or requirement
  occurs, the declared budget and limits are absent, recovery is everywhere and no
  protocol or reach is declared.
-/

/-- The B guarantees conjunct of `GabbroGoal` for `p_mem`, under the hypothesis that
    no 512-word allocation at label `0` fails in the execution. -/
theorem k3m1_memFam_bGuarantees {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) :
    ∀ h, M.rowsHold txt h → h.faults = false → h.cpuFaults = false →
    ∀ x, (∀ ci i d, x.event i ≠
      some (.allocFail ci 512 0 .data 0 d (fun _ => some (0, 1)) false)) →
    M.execsB txt h x → M.BGuarantees txt h x := by
  intro h hrows _ _ x hallocFail hx
  have hproto := F.protocolF
  have hreach := F.reachF
  have hbudget := F.budgetF
  have hmem := F.memLimitF
  have hhold := F.holdLimitF
  have hrecover := F.recoverF
  have hdurable := F.durableF
  have hx0 := hx
  obtain ⟨hexec, hdurEq, -, -, -, -⟩ := hx0
  have hexec0 := hexec
  obtain ⟨-, -, -, -, -, -, -, -, hctxs, -⟩ := hexec
  obtain ⟨hfaults, hcpu⟩ := F.rowsFF h hrows
  have hout : ∀ c, (M.decl txt).outside c = false := F.outsideF
  have hbf : ∀ {i j : Nat}, Hb x i j → i < j := fun {i j} h => hexec0.1.hbForward i j h
  have hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size := hexec0.1.domain
  have hform : ∀ i e, x.event i = some e → BEventFormMem base e :=
    b_class_mem F hrows hallocFail hx
  obtain ⟨evs0, hevOf0, hcInfo0⟩ := hctxs 0
  have hb_of_lt : ∀ {p q : Nat × Ev}, p ∈ evs0 → q ∈ evs0 → p.1 < q.1 →
      Hb x p.1 q.1 := by
    intro p q hp hq hlt
    obtain ⟨m, hm, hpm⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨n, hn, hqn⟩ := List.mem_iff_getElem.mp hq
    subst hpm
    subst hqn
    have hpair0 := hevOf0.2.2
    have hmn : m < n := by
      by_contra hcon
      push_neg at hcon
      rcases Nat.lt_or_eq_of_le hcon with h | h
      · have h1 := hpair0.rel_getElem_of_lt hn hm h
        have h2 := hbf h1
        omega
      · subst h
        omega
    exact hpair0.rel_getElem_of_lt hm hn hmn
  have halloc_before : ∀ (i : Nat) (b g : Nat),
      ((∃ rf v d, x.event i = some (.access ⟨b, g, true⟩
          ⟨0, .read, b, .sc, v, rf, 1, 0, 0⟩ none d)) ∨
       (∃ d, x.event i = some (.access ⟨b, g, true⟩
          ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d))) →
      ∃ a owner d, x.event a = some (.alloc 0 b 512 g owner 0 .data 0 d
          (fun _ => some (0, 1))) ∧ a < i ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ i ≤ k := by
    intro i b g hacc
    rcases hacc with ⟨rf, v, d, hi⟩ | ⟨d, hi⟩
    · exact thread_mem_alloc_before F hcpu (hallocFail 0) hbf hdom
        (hcInfo0.1 (hout 0)).1 (bInv_init_mem F 0)
        (fun p hp => (hevOf0.2.1 p hp).1) hevOf0.2.2
        (fun j e hj hctx => Or.inl (hevOf0.1 j e hj hctx))
        (fun b2 g2 hcap2 _ => by
          exfalso
          have h2 : (⟨0, 0, false⟩ : Handle) = ⟨b2, g2, true⟩ := hcap2
          have h3 : false = true := congrArg Handle.write h2
          cases h3)
        (i, .access ⟨b, g, true⟩ ⟨0, .read, b, .sc, v, rf, 1, 0, 0⟩ none d)
        (hevOf0.1 i _ hi (Or.inl ⟨rfl, rfl⟩)) b g (Or.inl ⟨rf, v, d, rfl⟩)
    · exact thread_mem_alloc_before F hcpu (hallocFail 0) hbf hdom
        (hcInfo0.1 (hout 0)).1 (bInv_init_mem F 0)
        (fun p hp => (hevOf0.2.1 p hp).1) hevOf0.2.2
        (fun j e hj hctx => Or.inl (hevOf0.1 j e hj hctx))
        (fun b2 g2 hcap2 _ => by
          exfalso
          have h2 : (⟨0, 0, false⟩ : Handle) = ⟨b2, g2, true⟩ := hcap2
          have h3 : false = true := congrArg Handle.write h2
          cases h3)
        (i, .access ⟨b, g, true⟩ ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d)
        (hevOf0.1 i _ hi (Or.inl ⟨rfl, rfl⟩)) b g (Or.inr ⟨d, rfl⟩)
  have hno_grant : ∀ i c d hh a, x.event i ≠ some (.grant c d hh a) := by
    intro i c d hh a hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_share : ∀ i c d hh, x.event i ≠ some (.share c d hh) := by
    intro i c d hh hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_spawn : ∀ i c c' d, x.event i ≠ some (.spawn c c' d) := by
    intro i c c' d hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_preempt : ∀ i c c' hs, x.event i ≠ some (.preempt c c' hs) := by
    intro i c c' hs hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_endCtx : ∀ i c, x.event i ≠ some (.endCtx c) := by
    intro i c hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_switch : ∀ i c d, x.event i ≠ some (.switchDomain c d) := by
    intro i c d hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_lockAcquire : ∀ i c l r, x.event i ≠ some (.lockAcquire c l r) := by
    intro i c l r hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_lockRelease : ∀ i c l, x.event i ≠ some (.lockRelease c l) := by
    intro i c l hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_require : ∀ i c p, x.event i ≠ some (.require c p) := by
    intro i c p hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_clause : ∀ i c holds, x.event i ≠ some (.clause c holds) := by
    intro i c holds hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_crypto : ∀ i c key nonce purpose algo dur nf,
      x.event i ≠ some (.crypto c key nonce purpose algo dur nf) := by
    intro i c key nonce purpose algo dur nf hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_wrap : ∀ i c key dest, x.event i ≠ some (.wrap c key dest) := by
    intro i c key dest hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_ctEq : ∀ i c a b dur fa fb, x.event i ≠ some (.ctEq c a b dur fa fb) := by
    intro i c a b dur fa fb hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_erase : ∀ i c hh, x.event i ≠ some (.erase c hh) := by
    intro i c hh hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_free : ∀ i c hh d, x.event i ≠ some (.free c hh d) := by
    intro i c hh d hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_quarantine : ∀ i c hh, x.event i ≠ some (.quarantine c hh) := by
    intro i c hh hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_revoke : ∀ i c hh, x.event i ≠ some (.revoke c hh) := by
    intro i c hh hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_protect : ∀ i c hh, x.event i ≠ some (.protect c hh) := by
    intro i c hh hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine {
      wellFormed := hexec0.1
      spatial := ⟨?_, fun i c a b dd fa fb hi => (hno_ctEq i c a b dd fa fb hi).elim⟩
      temporal := ⟨?_, fun i c key dest hi => (hno_wrap i c key dest hi).elim,
        fun i c key nl v purpose algo dur nf hi =>
          (hno_crypto i c key (some (nl, v)) purpose algo dur nf hi).elim, ?_, ?_⟩
      disjoint := hexec0.2.2.1.disjoint
      raceFree := ?_
      current := ⟨?_, ?_, fun i c d hh a hi => (hno_grant i c d hh a hi).elim⟩
      noLeak := ⟨fun i c hh hi => (hno_endCtx i c hi).elim,
        fun i c l r hi => (hno_endCtx i c hi).elim,
        fun i c0 c hs l r hi => (hno_preempt i c0 c hs hi).elim⟩
      confined := fun i c d hh a hi => (hno_grant i c d hh a hi).elim
      lockDiscipline := ⟨fun i c l r hi => (hno_lockAcquire i c l r hi).elim,
        fun i c l hi => (hno_lockRelease i c l hi).elim⟩
      askProvenance := ?_
      constTime := fun i c a b dur fa fb n hi =>
        (hno_ctEq i c a b dur fa fb hi).elim
      noDownFlow := ?_
      cryptoHygiene := ⟨?_,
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
      lockExclusive := hexec0.2.2.1.lockExclusive
      readsFrom := hexec0.2.2.1.readsFrom }
    · intro i hh e a d hi
      rcases hform i _ hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
        ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
        ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
        ⟨l, heq⟩
      · cases heq
      · obtain ⟨a2, owner, dd2, ha, halt, hbound, -⟩ :=
          halloc_before i b g (Or.inr ⟨dd, heq ▸ hi⟩)
        cases heq
        exact ⟨fun _ => rfl,
          Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (show (0 : Nat) < 512 by omega)) hbound,
          a2, 512, owner, 0, .data, 0, ⟨0, dd2, fun _ => some (0, 1), ha⟩, Nat.le_refl b,
          Nat.lt_add_of_pos_right (show (0 : Nat) < 512 by omega), halt, hbound,
          fun _ hkk => by cases hkk⟩
      · obtain ⟨a2, owner, dd2, ha, halt, hbound, -⟩ :=
          halloc_before i b g (Or.inl ⟨rf, v, dd, heq ▸ hi⟩)
        cases heq
        exact ⟨fun hkw => (Bool.false_ne_true hkw).elim,
          Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (show (0 : Nat) < 512 by omega)) hbound,
          a2, 512, owner, 0, .data, 0, ⟨0, dd2, fun _ => some (0, 1), ha⟩, Nat.le_refl b,
          Nat.lt_add_of_pos_right (show (0 : Nat) < 512 by omega), halt, hbound,
          fun _ hkk => by cases hkk⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · have h2 : (0 : Nat) = 1 := congrArg (fun ev : Ev => match ev with
          | .access _ _ _ _ => 0 | _ => 1) heq
        cases h2
    · intro i ev c hh hi huses
      rcases hform i ev hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
        ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
        ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
        ⟨l, heq⟩
      · rw [heq] at huses
        cases huses
      · rw [heq] at hi huses
        obtain ⟨rfl, rfl⟩ := huses
        obtain ⟨a2, owner, dd2, ha, halt, hbound, hcrash⟩ :=
          halloc_before i b g (Or.inr ⟨dd, hi⟩)
        have hmem_a : (a2, Ev.alloc 0 b 512 g owner 0 .data 0 dd2
            (fun _ => some (0, 1))) ∈ evs0 :=
          hevOf0.1 a2 _ ha (Or.inl ⟨rfl, rfl⟩)
        have hmem_i : (i, Ev.access ⟨b, g, true⟩ ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩
            none dd) ∈ evs0 :=
          hevOf0.1 i _ hi (Or.inl ⟨rfl, rfl⟩)
        have hb_ai : Hb x a2 i := hb_of_lt hmem_a hmem_i halt
        have hcreated : x.Created a2 b 512 g owner 0 .data 0 :=
          ⟨0, dd2, fun _ => some (0, 1), ha⟩
        refine ⟨⟨a2, hb_ai, Or.inl ⟨512, owner, 0, .data, 0, dd2, fun _ => some (0, 1), ha, rfl⟩, ?_⟩,
          a2, 512, owner, 0, .data, 0, hcreated, hb_ai, ?_, ?_⟩
        · intro l hl1 hl2 hloses
          rcases hloses with ⟨d3, a3, hl⟩ | ⟨d3, hl⟩ | hl | hl | hl | hl | hl |
            ⟨c0, hs, hl⟩ | ⟨d3, hl⟩
          · exact (hno_grant l 0 d3 ⟨b, g, true⟩ a3 hl).elim
          · exact (hno_free l 0 ⟨b, g, true⟩ d3 hl).elim
          · exact (hno_quarantine l 0 ⟨b, g, true⟩ hl).elim
          · exact (hno_revoke l 0 ⟨b, g, true⟩ hl).elim
          · exact (hno_protect l 0 ⟨b, g, true⟩ hl).elim
          · exact (hno_endCtx l 0 hl).elim
          · rcases hcrash l hl with h | h
            · have h3 := hbf hl1
              omega
            · have h3 := hbf hl2
              omega
          · exact (hno_preempt l c0 0 hs hl).elim
          · exact (hno_switch l 0 d3 hl).elim
        · intro hcb
          obtain ⟨k, hk, hk1, hk2⟩ := hcb
          rcases hcrash k hk with h | h
          · have h3 := hbf hk1
            omega
          · have h3 := hbf hk2
            omega
        · intro f hf
          rcases hf with ⟨c2, hh2, d2, he⟩ | ⟨c2, hh2, he⟩ | ⟨c2, hh2, he⟩
          · exact (hno_free f c2 hh2 d2 he.1).elim
          · exact (hno_quarantine f c2 hh2 he.1).elim
          · exact (hno_revoke f c2 hh2 he.1).elim
      · rw [heq] at hi huses
        obtain ⟨rfl, rfl⟩ := huses
        obtain ⟨a2, owner, dd2, ha, halt, hbound, hcrash⟩ :=
          halloc_before i b g (Or.inl ⟨rf, v, dd, hi⟩)
        have hmem_a : (a2, Ev.alloc 0 b 512 g owner 0 .data 0 dd2
            (fun _ => some (0, 1))) ∈ evs0 :=
          hevOf0.1 a2 _ ha (Or.inl ⟨rfl, rfl⟩)
        have hmem_i : (i, Ev.access ⟨b, g, true⟩ ⟨0, .read, b, .sc, v, rf, 1, 0, 0⟩
            none dd) ∈ evs0 :=
          hevOf0.1 i _ hi (Or.inl ⟨rfl, rfl⟩)
        have hb_ai : Hb x a2 i := hb_of_lt hmem_a hmem_i halt
        have hcreated : x.Created a2 b 512 g owner 0 .data 0 :=
          ⟨0, dd2, fun _ => some (0, 1), ha⟩
        refine ⟨⟨a2, hb_ai, Or.inl ⟨512, owner, 0, .data, 0, dd2, fun _ => some (0, 1), ha, rfl⟩, ?_⟩,
          a2, 512, owner, 0, .data, 0, hcreated, hb_ai, ?_, ?_⟩
        · intro l hl1 hl2 hloses
          rcases hloses with ⟨d3, a3, hl⟩ | ⟨d3, hl⟩ | hl | hl | hl | hl | hl |
            ⟨c0, hs, hl⟩ | ⟨d3, hl⟩
          · exact (hno_grant l 0 d3 ⟨b, g, true⟩ a3 hl).elim
          · exact (hno_free l 0 ⟨b, g, true⟩ d3 hl).elim
          · exact (hno_quarantine l 0 ⟨b, g, true⟩ hl).elim
          · exact (hno_revoke l 0 ⟨b, g, true⟩ hl).elim
          · exact (hno_protect l 0 ⟨b, g, true⟩ hl).elim
          · exact (hno_endCtx l 0 hl).elim
          · rcases hcrash l hl with h | h
            · have h3 := hbf hl1
              omega
            · have h3 := hbf hl2
              omega
          · exact (hno_preempt l c0 0 hs hl).elim
          · exact (hno_switch l 0 d3 hl).elim
        · intro hcb
          obtain ⟨k, hk, hk1, hk2⟩ := hcb
          rcases hcrash k hk with h | h
          · have h3 := hbf hk1
            omega
          · have h3 := hbf hk2
            omega
        · intro f hf
          rcases hf with ⟨c2, hh2, d2, he⟩ | ⟨c2, hh2, he⟩ | ⟨c2, hh2, he⟩
          · exact (hno_free f c2 hh2 d2 he.1).elim
          · exact (hno_quarantine f c2 hh2 he.1).elim
          · exact (hno_revoke f c2 hh2 he.1).elim
      · rw [heq] at huses
        cases huses
      · rw [heq] at huses
        cases huses
      · rw [heq] at huses
        cases huses
      · rw [heq] at huses
        cases huses
      · rw [heq] at huses
        cases huses
      · rw [heq] at huses
        cases huses
      · rw [heq] at huses
        cases huses
      · rw [heq] at huses
        cases huses
    · intro f g base gen hf _
      rcases hf with ⟨c, hh, d, he⟩ | ⟨c, hh, he⟩ | ⟨c, hh, he⟩
      · exact (hno_free f c hh d he.1).elim
      · exact (hno_quarantine f c hh he.1).elim
      · exact (hno_revoke f c hh he.1).elim
    · intro a b2 base sz1 _sz2 gen o1 o2 l1 l2 k1 k2 p1 _p2 h1 h2
      obtain ⟨c1, dur1, ly1, ha⟩ := h1
      obtain ⟨c2, dur2, ly2, hb⟩ := h2
      by_cases hab : a = b2
      · exact hab
      · exfalso
        exact hexec0.2.2.1.freshGen a b2 c1 c2 base sz1 _sz2 gen o1 o2 l1 l2 k1 k2 p1 _p2
          dur1 dur2 ly1 ly2 hab ha hb
    · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hne _ _ _
      have hctx1 : e1.ctx = 0 := by
        rcases hform i _ hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
          ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
          ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
          ⟨l, heq⟩
        · cases heq
        · exact congrArg Ev.ctx heq
        · exact congrArg Ev.ctx heq
        · cases heq
        · cases heq
        · cases heq
        · cases heq
        · cases heq
        · cases heq
        · cases heq
        · cases heq
      have hctx2 : e2.ctx = 0 := by
        rcases hform j _ hj with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
          ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
          ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
          ⟨l, heq⟩
        · cases heq
        · exact congrArg Ev.ctx heq
        · exact congrArg Ev.ctx heq
        · cases heq
        · cases heq
        · cases heq
        · cases heq
        · cases heq
        · cases heq
        · cases heq
        · cases heq
      exact absurd (hctx1.trans hctx2.symm) hne
    · intro i hh e a d hi
      rcases hform i _ hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
        ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
        ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
        ⟨l, heq⟩
      · cases heq
      · have h2 := congrArg (fun ev : Ev => match ev with
          | .access _ _ a _ => a | _ => none) heq
        cases h2
      · have h2 := congrArg (fun ev : Ev => match ev with
          | .access _ _ a _ => a | _ => none) heq
        cases h2
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · have h2 : (0 : Nat) = 1 := congrArg (fun ev : Ev => match ev with
          | .access _ _ _ _ => 0 | _ => 1) heq
        cases h2
    · intro i c m ch r a hi
      rcases hform i _ hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
        ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
        ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
        ⟨l, heq⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · have h2 := congrArg (fun ev : Ev => match ev with
          | .send _ _ _ _ a => a | _ => none) heq
        cases h2
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · have h2 : (0 : Nat) = 1 := congrArg (fun ev : Ev => match ev with
          | .send _ _ _ _ _ => 0 | _ => 1) heq
        cases h2
    · intro i e a c m hi hcite _
      rcases hform i e hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
        ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
        ⟨m2, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
        ⟨l, heq⟩ <;> rw [heq] at hcite <;> cases hcite
    · intro i c m ch r a hi
      rcases hform i _ hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
        ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
        ⟨m2, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
        ⟨l, heq⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
        show (0 : Nat) &&& 0 = 0
        rfl
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
    · intro i hh e a d hi n size owner label purpose hcreated
      obtain ⟨c2, dur2, ly2, hevent⟩ := hcreated
      rcases hform i _ hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
        ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
        ⟨m, heq, -, -⟩ | heq | ⟨pc, n2, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
        ⟨l, heq⟩
      · cases heq
      · cases heq
        rcases hform n _ hevent with ⟨b3, gen3, owner3, dd3, heq3, -⟩ |
          ⟨b3, g3, dd3, heq3⟩ | ⟨b3, g3, rf3, v3, dd3, heq3⟩ | ⟨dd3, _rd, heq3⟩ |
          ⟨cell, w, heq3⟩ | heq3 | ⟨m, heq3, -, -⟩ | heq3 |
          ⟨pc, n3, cell, w, sc, ds, heq3, -⟩ | ⟨cell, w, heq3⟩ | ⟨l, heq3⟩
        · have hkind : CellKind.key = .data := congrArg (fun ev : Ev => match ev with
            | .alloc _ _ _ _ _ _ k _ _ _ => k | _ => .data) heq3
          cases hkind
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
      · cases heq
        rcases hform n _ hevent with ⟨b3, gen3, owner3, dd3, heq3, -⟩ |
          ⟨b3, g3, dd3, heq3⟩ | ⟨b3, g3, rf3, v3, dd3, heq3⟩ | ⟨dd3, _rd, heq3⟩ |
          ⟨cell, w, heq3⟩ | heq3 | ⟨m, heq3, -, -⟩ | heq3 |
          ⟨pc, n3, cell, w, sc, ds, heq3, -⟩ | ⟨cell, w, heq3⟩ | ⟨l, heq3⟩
        · have hkind : CellKind.key = .data := congrArg (fun ev : Ev => match ev with
            | .alloc _ _ _ _ _ _ k _ _ _ => k | _ => .data) heq3
          cases hkind
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
    · intro d b hb
      rw [hbudget d] at hb
      cases hb
  · intro i d lim hlim
    rw [hmem d] at hlim
    cases hlim
  · intro i hh e a d hi hwrites lb hcell
    rcases hform i _ hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
      ⟨l, heq⟩
    · cases heq
    · cases heq
      rcases hcell with ⟨a2, size2, owner, kind2, purpose, hcreated⟩ | ⟨-, hlb0⟩
      · obtain ⟨c2, dur2, ly2, hevent⟩ := hcreated
        rcases hform a2 _ hevent with ⟨b3, gen3, owner3, dd3, heq3, -⟩ |
          ⟨b3, g3, dd3, heq3⟩ | ⟨b3, g3, rf3, v3, dd3, heq3⟩ | ⟨dd3, _rd, heq3⟩ |
          ⟨cell, w, heq3⟩ | heq3 | ⟨m, heq3, -, -⟩ | heq3 |
          ⟨pc, n, cell, w, sc, ds, heq3, -⟩ | ⟨cell, w, heq3⟩ | ⟨l, heq3⟩
        · have h2 : lb = 0 := congrArg (fun ev : Ev => match ev with
            | .alloc _ _ _ _ _ l _ _ _ _ => l | _ => 0) heq3
          rw [h2]
          show (0 : Nat) &&& 0 = 0
          rfl
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
        · cases heq3
      · rw [hlb0]
        show (0 : Nat) &&& 0 = 0
        rfl
    · cases heq
      cases hwrites
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
  · intro i c holds hi
    exact (hno_clause i c holds hi).elim
  · refine ⟨?_, fun i c d hh a hi => (hno_grant i c d hh a hi).elim,
      fun i c d hh hi => (hno_share i c d hh hi).elim,
      fun i c c' dd hi => (hno_spawn i c c' dd hi).elim⟩
    intro i c d hh hi
    rcases hi with ⟨a, ha⟩ | ha
    · exact (hno_grant i c d hh a ha).elim
    · exact (hno_share i c d hh ha).elim
  · intro i c d hh hi
    exact (hno_share i c d hh hi).elim
  · intro i c l rank lim hi
    exact (hno_lockAcquire i c l rank hi).elim
  · intro i c m ch a hi
    rcases hform i _ hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
      ⟨m2, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
      ⟨l, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hh e a d hi
      rcases hform i _ hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
        ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
        ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
        ⟨l, heq⟩
      · cases heq
      · obtain ⟨a2, owner, dd2, ha, halt, hbound, -⟩ :=
          halloc_before i b g (Or.inr ⟨dd, heq ▸ hi⟩)
        cases heq
        exact ⟨a2, 0, 512, owner, 0, .data, 0, dd2, fun _ => some (0, 1), ha, halt,
          Nat.le_refl b, rfl, Nat.zero_lt_one, by show b - b + 1 ≤ 512; rw [Nat.sub_self]; exact Nat.succ_le_succ (Nat.zero_le 511),
          fun _ hkk => by cases hkk⟩
      · obtain ⟨a2, owner, dd2, ha, halt, hbound, -⟩ :=
          halloc_before i b g (Or.inl ⟨rf, v, dd, heq ▸ hi⟩)
        cases heq
        exact ⟨a2, 0, 512, owner, 0, .data, 0, dd2, fun _ => some (0, 1), ha, halt,
          Nat.le_refl b, rfl, Nat.zero_lt_one, by show b - b + 1 ≤ 512; rw [Nat.sub_self]; exact Nat.succ_le_succ (Nat.zero_le 511),
          fun _ hkk => by cases hkk⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
    · intro i c hh d hi
      exact (hno_free i c hh d hi).elim
    · intro i c hh hi
      exact (hno_erase i c hh hi).elim
    · intro i c base size gen owner label kind purpose dur ly hi b2 n hdur
      rw [hdurEq, hdurable] at hdur
      cases hdur
  · intro ch ts hts
    rw [hproto ch] at hts
    cases hts
  · intro i e hi
    rcases hform i e hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
      ⟨l, heq⟩ <;>
      first
        | (rw [heq]; exact True.intro)
        | (rw [heq]; intro r hr; rw [hreach 0] at hr; cases hr)
  · intro j c q hj
    rcases hform j _ hj with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
      ⟨l, heq⟩ <;> cases heq
  · refine ⟨fun i c d hi => (hno_spawn i c 0 d hi).elim,
      fun i j c1 c2 c' d1 d2 hi => (hno_spawn i c1 c' d1 hi).elim,
      fun j c c' hs hi => (hno_preempt j c c' hs hi).elim⟩
  · intro i j c c' l r r' hi
    exact (hno_lockAcquire i c l r hi).elim
  · refine ⟨fun i j hh e a d c hh' hi hj _ _ => (hno_erase j c hh' hj).elim, ?_, ?_, ?_⟩
    · intro i j e l _ _ _ _ hi hlm
      rcases hform i e hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
        ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
        ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
        ⟨l2, heq⟩ <;>
        rw [heq] at hlm <;> rcases hlm with hu | hu <;>
        simp only [Ev.ReadsMem, Ev.WritesMem] at hu
    · intro i j e e' l hi _ hwm _
      rcases hform i e hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
        ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
        ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
        ⟨l2, heq⟩ <;>
        rw [heq] at hwm <;> simp only [Ev.WritesMem] at hwm
    · intro i j e l c hh hi hlm _
      rcases hform i e hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
        ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
        ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
        ⟨l2, heq⟩ <;>
        rw [heq] at hlm <;> rcases hlm with hu | hu <;>
        simp only [Ev.ReadsMem, Ev.WritesMem] at hu
  · refine ⟨?_, ?_⟩
    · intro i e c hh hi huse hout a size owner label kind purpose hcreated
      rcases huse with hu | ⟨d, a2, rfl⟩ | ⟨d, rfl⟩
      · rcases hform i e hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨b, g, dd, heq⟩ |
          ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
          ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
          ⟨l, heq⟩
        · rw [heq] at hu
          cases hu
        · rw [heq] at hi hu
          obtain ⟨rfl, rfl⟩ := hu
          obtain ⟨a2, owner2, dd2, ha, halt, hbound, hcrash⟩ :=
            halloc_before i b g (Or.inr ⟨dd, hi⟩)
          have hcreated2 : x.Created a2 b 512 g owner2 0 .data 0 :=
            ⟨0, dd2, fun _ => some (0, 1), ha⟩
          have haa : a = a2 := by
            by_contra hne
            obtain ⟨c1, dur1, ly1, ha1⟩ := hcreated
            obtain ⟨c2, dur2, ly2, ha2⟩ := hcreated2
            exact hexec0.2.2.1.freshGen a a2 c1 c2 b size 512 g owner owner2 label 0 kind
              .data purpose 0 dur1 dur2 ly1 ly2 hne ha1 ha2
          subst haa
          intro hcb
          obtain ⟨k, hk, hk1, hk2⟩ := hcb
          rcases hcrash k hk with h | h
          · have h3 := hbf hk1
            omega
          · have h3 := hbf hk2
            omega
        · rw [heq] at hi hu
          obtain ⟨rfl, rfl⟩ := hu
          obtain ⟨a2, owner2, dd2, ha, halt, hbound, hcrash⟩ :=
            halloc_before i b g (Or.inl ⟨rf, v, dd, hi⟩)
          have hcreated2 : x.Created a2 b 512 g owner2 0 .data 0 :=
            ⟨0, dd2, fun _ => some (0, 1), ha⟩
          have haa : a = a2 := by
            by_contra hne
            obtain ⟨c1, dur1, ly1, ha1⟩ := hcreated
            obtain ⟨c2, dur2, ly2, ha2⟩ := hcreated2
            exact hexec0.2.2.1.freshGen a a2 c1 c2 b size 512 g owner owner2 label 0 kind
              .data purpose 0 dur1 dur2 ly1 ly2 hne ha1 ha2
          subst haa
          intro hcb
          obtain ⟨k, hk, hk1, hk2⟩ := hcb
          rcases hcrash k hk with h | h
          · have h3 := hbf hk1
            omega
          · have h3 := hbf hk2
            omega
        · rw [heq] at hu
          cases hu
        · rw [heq] at hu
          cases hu
        · rw [heq] at hu
          cases hu
        · rw [heq] at hu
          cases hu
        · rw [heq] at hu
          cases hu
        · rw [heq] at hu
          cases hu
        · rw [heq] at hu
          cases hu
        · rw [heq] at hu
          cases hu
      · exact (hno_grant i c d hh a2 hi).elim
      · exact (hno_share i c d hh hi).elim
    · intro a base size gen owner label kind purpose b2 n hcreated hdur _ _
      rw [hdurable] at hdur
      cases hdur
  · refine ⟨fun i c d hi => (hno_switch i c d hi).elim,
      fun i c c' d hi => (hno_spawn i c c' d hi).elim⟩

/-- The B guarantees conjunct of `GabbroGoal` at `p_mem`, for a model elaborating by
    `elaborateText`, under the hypothesis that no 512-word allocation at label `0`
    fails in the execution. -/
theorem k3m1_mem_bGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_mem h → h.faults = false → h.cpuFaults = false →
    ∀ x, (∀ ci i d, x.event i ≠
      some (.allocFail ci 512 0 .data 0 d (fun _ => some (0, 1)) false)) →
    M.execsB p_mem h x → M.BGuarantees p_mem h x :=
  k3m1_memFam_bGuarantees (memFacts_p_mem hE)

end Gabbro.Core.Goal.M1.Inout
