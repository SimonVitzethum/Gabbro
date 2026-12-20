module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemNoEvB
public import Core.Trusted.Proofs.K3.M1.Inout3.MemUpToThreadB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The `Consistent` conjunct of the B guarantees for `p_mem` (assignment K3-W2b),
  factored out of `MemGuaranteesB.lean`: every event is classified
  (`BEventFormMem`), the creating allocation precedes every access with no
  crash between (`halloc_before`), and the excluded events do not occur
  (`mem_no_*`), which discharge the spatial, temporal, current, provenance,
  flow, cryptographic, erasure, budget, requirement and crash components;
  well-formedness, disjointness, lock exclusivity and reads-from come from the
  execution itself.
-/

/-- The `Consistent` conjunct of `GabbroGoal` for a `p_mem` execution family. -/
theorem mem_consistent {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} {x : Execution}
    (hexec0 : ExecutionOf (M.code txt) h (M.decl txt).outside (M.decl txt).device
      (M.initDom txt) x)
    (hform : ∀ i e, x.event i = some e → BEventFormMem base e)
    (halloc_before : ∀ (i : Nat) (b g : Nat),
      ((∃ rf v d, x.event i = some (.access ⟨b, g, true⟩
          ⟨0, .read, b, .sc, v, rf, 1, 0, 0⟩ none d)) ∨
       (∃ d, x.event i = some (.access ⟨b, g, true⟩
          ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d))) →
      ∃ a owner d shp, x.event a = some (.alloc 0 b 512 g owner 0 .data 0 d
          (fun _ => some (0, 1)) shp) ∧ a < i ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ i ≤ k)
    (hbf : ∀ {i j : Nat}, Hb x i j → i < j)
    (evs0 : List (Nat × Ev)) (hevOf0 : x.EventsOf 0 evs0)
    (hb_of_lt : ∀ {p q : Nat × Ev}, p ∈ evs0 → q ∈ evs0 → p.1 < q.1 → Hb x p.1 q.1) :
    Consistent x (M.decl txt).constDuration (M.decl txt).budget (M.decl txt).recover
      (M.decl txt).outside := by
  have hbudget := F.budgetF
  have hrecover := F.recoverF
  have hno_grant := mem_no_grant hform
  have hno_share := mem_no_share hform
  have hno_spawn := mem_no_spawn hform
  have hno_preempt := mem_no_preempt hform
  have hno_endCtx := mem_no_endCtx hform
  have hno_switch := mem_no_switch hform
  have hno_lockAcquire := mem_no_lockAcquire hform
  have hno_lockRelease := mem_no_lockRelease hform
  have hno_require := mem_no_require hform
  have hno_clause := mem_no_clause hform
  have hno_crypto := mem_no_crypto hform
  have hno_wrap := mem_no_wrap hform
  have hno_ctEq := mem_no_ctEq hform
  have hno_erase := mem_no_erase hform
  have hno_free := mem_no_free hform
  have hno_quarantine := mem_no_quarantine hform
  have hno_revoke := mem_no_revoke hform
  have hno_protect := mem_no_protect hform
  have hno_devWrite : ∀ i hh e, x.event i ≠ some (.devWrite hh e) := by
    intro i hh e hi
    rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
      heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  refine Consistent.mk hexec0.1 ⟨⟨?_, fun i hh e hi => (hno_devWrite i hh e hi).elim⟩,
    fun i c a b dd fa fb hi => (hno_ctEq i c a b dd fa fb hi).elim⟩
    ⟨?_, fun i c key dest hi => (hno_wrap i c key dest hi).elim,
      fun i c key nl v purpose algo dur nf hi =>
        (hno_crypto i c key (some (nl, v)) purpose algo dur nf hi).elim, ?_, ?_, ?_⟩
    hexec0.2.2.1.disjoint ?_
    ⟨?_, ?_, fun i c d hh a hi => (hno_grant i c d hh a hi).elim⟩
    ⟨fun i c hh hi => (hno_endCtx i c hi).elim,
      fun i c l r hi => (hno_endCtx i c hi).elim,
      fun i c d hh hi => (hno_switch i c d hi).elim,
      fun i c d l r hi => (hno_switch i c d hi).elim,
      fun i c0 c hs l r hi => (hno_preempt i c0 c hs hi).elim⟩
    (fun i c d hh a hi => (hno_grant i c d hh a hi).elim)
    ⟨fun i c l r hi => (hno_lockAcquire i c l r hi).elim,
      fun i c l hi => (hno_lockRelease i c l hi).elim⟩
    ?_
    (fun i c a b dur fa fb n hi => (hno_ctEq i c a b dur fa fb hi).elim)
    ?_
    ⟨?_, fun i c key nonce purpose algo dur nf hi =>
        (hno_crypto i c key nonce purpose algo dur nf hi).elim,
      fun i c key dest hi => (hno_wrap i c key dest hi).elim,
      fun i c a b dur fa fb hi => (hno_ctEq i c a b dur fa fb hi).elim,
      fun i c key dest j hh e a d hi => (hno_wrap i c key dest hi).elim,
      fun i c key dest j c' a b dur fa fb hi => (hno_wrap i c key dest hi).elim,
      fun i c key dest j c' hh hi => (hno_wrap i c key dest hi).elim⟩
    ⟨fun i c d' hi => (hno_switch i c d' hi).elim,
      fun i c d' hi => (hno_switch i c d' hi).elim⟩
    ?_
    (fun i c p hi => (hno_require i c p hi).elim)
    (fun k _ img _ => hrecover img)
    hexec0.2.2.1.lockExclusive hexec0.2.2.1.readsFrom
  · intro i hh e a d hi
    rcases hform i _ hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
      ⟨l, heq⟩ | ⟨l', heq⟩
    · cases heq
    · cases heq
    · obtain ⟨a2, owner, dd2, shp2, ha, halt, hbound, -⟩ :=
        halloc_before i b g (Or.inr ⟨dd, heq ▸ hi⟩)
      cases heq
      exact ⟨fun _ => rfl,
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (show (0 : Nat) < 512 by omega)) hbound,
        a2, 512, owner, 0, .data, 0, ⟨0, dd2, fun _ => some (0, 1), shp2, ha⟩, Nat.le_refl b,
        Nat.lt_add_of_pos_right (show (0 : Nat) < 512 by omega), halt, hbound,
        fun _ hkk => by cases hkk⟩
    · obtain ⟨a2, owner, dd2, shp2, ha, halt, hbound, -⟩ :=
        halloc_before i b g (Or.inl ⟨rf, v, dd, heq ▸ hi⟩)
      cases heq
      exact ⟨fun hkw => (Bool.false_ne_true hkw).elim,
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (show (0 : Nat) < 512 by omega)) hbound,
        a2, 512, owner, 0, .data, 0, ⟨0, dd2, fun _ => some (0, 1), shp2, ha⟩, Nat.le_refl b,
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
    · cases heq
  · intro i ev c hh hi huses
    rcases hform i ev hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
      ⟨l, heq⟩ | ⟨l', heq⟩
    · rw [heq] at huses
      cases huses
    · rw [heq] at huses
      cases huses
    · rw [heq] at hi huses
      obtain ⟨rfl, rfl⟩ := huses
      obtain ⟨a2, owner, dd2, shp2, ha, halt, hbound, hcrash⟩ :=
        halloc_before i b g (Or.inr ⟨dd, hi⟩)
      have hmem_a : (a2, Ev.alloc 0 b 512 g owner 0 .data 0 dd2
          (fun _ => some (0, 1)) shp2) ∈ evs0 :=
        hevOf0.1 a2 _ ha (Or.inl ⟨rfl, rfl⟩)
      have hmem_i : (i, Ev.access ⟨b, g, true⟩ ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩
          none dd) ∈ evs0 :=
        hevOf0.1 i _ hi (Or.inl ⟨rfl, rfl⟩)
      have hb_ai : Hb x a2 i := hb_of_lt hmem_a hmem_i halt
      have hcreated : x.Created a2 b 512 g owner 0 .data 0 :=
        ⟨0, dd2, fun _ => some (0, 1), shp2, ha⟩
      refine ⟨⟨a2, hb_ai, Or.inl ⟨512, owner, 0, .data, 0, dd2, fun _ => some (0, 1), shp2, ha, rfl⟩, ?_⟩,
        a2, 512, owner, 0, .data, 0, hcreated, hb_ai, ?_, ?_⟩
      · intro l hl1 hl2 hloses
        rcases hloses with ⟨d3, a3, shp3, hl⟩ | ⟨d3, hl⟩ | hl | hl | hl | hl | hl |
          ⟨c0, hs, hl⟩ | ⟨d3, hl⟩
        · exact (hno_grant l 0 d3 ⟨b, g, true⟩ a3 shp3 hl).elim
        · obtain ⟨shp3, hl⟩ := hl
          exact (hno_free l 0 ⟨b, g, true⟩ d3 shp3 hl).elim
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
        · obtain ⟨shp, heq, -, -⟩ := he
          exact (hno_free f c2 hh2 d2 shp heq).elim
        · exact (hno_quarantine f c2 hh2 he.1).elim
        · exact (hno_revoke f c2 hh2 he.1).elim
    · rw [heq] at hi huses
      obtain ⟨rfl, rfl⟩ := huses
      obtain ⟨a2, owner, dd2, shp2, ha, halt, hbound, hcrash⟩ :=
        halloc_before i b g (Or.inl ⟨rf, v, dd, hi⟩)
      have hmem_a : (a2, Ev.alloc 0 b 512 g owner 0 .data 0 dd2
          (fun _ => some (0, 1)) shp2) ∈ evs0 :=
        hevOf0.1 a2 _ ha (Or.inl ⟨rfl, rfl⟩)
      have hmem_i : (i, Ev.access ⟨b, g, true⟩ ⟨0, .read, b, .sc, v, rf, 1, 0, 0⟩
          none dd) ∈ evs0 :=
        hevOf0.1 i _ hi (Or.inl ⟨rfl, rfl⟩)
      have hb_ai : Hb x a2 i := hb_of_lt hmem_a hmem_i halt
      have hcreated : x.Created a2 b 512 g owner 0 .data 0 :=
        ⟨0, dd2, fun _ => some (0, 1), shp2, ha⟩
      refine ⟨⟨a2, hb_ai, Or.inl ⟨512, owner, 0, .data, 0, dd2, fun _ => some (0, 1), shp2, ha, rfl⟩, ?_⟩,
        a2, 512, owner, 0, .data, 0, hcreated, hb_ai, ?_, ?_⟩
      · intro l hl1 hl2 hloses
        rcases hloses with ⟨d3, a3, shp3, hl⟩ | ⟨d3, hl⟩ | hl | hl | hl | hl | hl |
          ⟨c0, hs, hl⟩ | ⟨d3, hl⟩
        · exact (hno_grant l 0 d3 ⟨b, g, true⟩ a3 shp3 hl).elim
        · obtain ⟨shp3, hl⟩ := hl
          exact (hno_free l 0 ⟨b, g, true⟩ d3 shp3 hl).elim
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
        · obtain ⟨shp, heq, -, -⟩ := he
          exact (hno_free f c2 hh2 d2 shp heq).elim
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
    · rw [heq] at huses
      cases huses
  · intro f g base gen hf _
    rcases hf with ⟨c, hh, d, he⟩ | ⟨c, hh, he⟩ | ⟨c, hh, he⟩
    · obtain ⟨shp, heq, -, -⟩ := he
      exact (hno_free f c hh d shp heq).elim
    · exact (hno_quarantine f c hh he.1).elim
    · exact (hno_revoke f c hh he.1).elim
  · intro a b2 base sz1 _sz2 gen o1 o2 l1 l2 k1 k2 p1 _p2 h1 h2
    obtain ⟨c1, dur1, ly1, shp1, ha⟩ := h1
    obtain ⟨c2, dur2, ly2, shp2, hb⟩ := h2
    by_cases hab : a = b2
    · exact hab
    · exfalso
      exact hexec0.2.2.1.freshGen a b2 c1 c2 base sz1 _sz2 gen o1 o2 l1 l2 k1 k2 p1 _p2
        dur1 dur2 ly1 ly2 shp1 shp2 hab ha hb
  · intro i l w hh e _ hw
    exact (hno_devWrite w hh e hw.1).elim
  · refine ⟨?_, ?_, ?_⟩
    · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hne _ _ _
      have hctx1 : e1.ctx = 0 := by
        rcases hform i _ hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
          ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
          ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
          ⟨l, heq⟩ | ⟨l', heq⟩
        · cases heq
        · exact congrArg Ev.ctx heq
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
        · exact congrArg Ev.ctx heq
      have hctx2 : e2.ctx = 0 := by
        rcases hform j _ hj with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
          ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
          ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
          ⟨l, heq⟩ | ⟨l', heq⟩
        · cases heq
        · exact congrArg Ev.ctx heq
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
        · exact congrArg Ev.ctx heq
      exact absurd (hctx1.trans hctx2.symm) hne
    · intro i j hh e a d l w hh' e' hi _ _ _ hw
      exact (hno_devWrite w hh' e' hw.1).elim
    · intro i j l w hh' e' hh e a d _ _ _ _ hw
      exact (hno_devWrite w hh' e' hw.1).elim
  · intro i hh e a d hi
    rcases hform i _ hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
      ⟨l, heq⟩ | ⟨l', heq⟩
    · cases heq
    · have h2 := congrArg (fun ev : Ev => match ev with
        | .access _ _ a _ => a | _ => none) heq
      cases h2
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
    · cases heq
  · intro i c m ch r a hi
    rcases hform i _ hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
      ⟨l, heq⟩ | ⟨l', heq⟩
    · cases heq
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
    · cases heq
  · intro i e a c m hi hcite _
    rcases hform i e hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
      ⟨m2, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
      ⟨l, heq⟩ | ⟨l', heq⟩ <;> rw [heq] at hcite <;> cases hcite
  · intro i c m ch r a hi
    rcases hform i _ hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
      ⟨m2, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
      ⟨l, heq⟩ | ⟨l', heq⟩
    · cases heq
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
    · cases heq
  · intro i hh e a d hi n size owner label purpose hcreated
    obtain ⟨c2, dur2, ly2, shp2, hevent⟩ := hcreated
    rcases hform i _ hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n2, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
      ⟨l, heq⟩ | ⟨l', heq⟩
    · cases heq
    · cases heq
    · cases heq
      rcases hform n _ hevent with ⟨b3, gen3, owner3, dd3, heq3, -⟩ | ⟨dd3, heq3⟩ |
        ⟨b3, g3, dd3, heq3⟩ | ⟨b3, g3, rf3, v3, dd3, heq3⟩ | ⟨dd3, _rd, heq3⟩ |
        ⟨cell, w, heq3⟩ | heq3 | ⟨m, heq3, -, -⟩ | heq3 |
        ⟨pc, n3, cell, w, sc, ds, heq3, -⟩ | ⟨cell, w, heq3⟩ | ⟨l, heq3⟩ | ⟨l', heq3⟩
      · have hkind : CellKind.key = .data := congrArg (fun ev : Ev => match ev with
          | .alloc _ _ _ _ _ _ k _ _ _ shp => k | _ => .data) heq3
        cases hkind
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
    · cases heq
      rcases hform n _ hevent with ⟨b3, gen3, owner3, dd3, heq3, -⟩ | ⟨dd3, heq3⟩ |
        ⟨b3, g3, dd3, heq3⟩ | ⟨b3, g3, rf3, v3, dd3, heq3⟩ | ⟨dd3, _rd, heq3⟩ |
        ⟨cell, w, heq3⟩ | heq3 | ⟨m, heq3, -, -⟩ | heq3 |
        ⟨pc, n3, cell, w, sc, ds, heq3, -⟩ | ⟨cell, w, heq3⟩ | ⟨l, heq3⟩ | ⟨l', heq3⟩
      · have hkind : CellKind.key = .data := congrArg (fun ev : Ev => match ev with
          | .alloc _ _ _ _ _ _ k _ _ _ shp => k | _ => .data) heq3
        cases hkind
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
      · simp only [reduceCtorEq] at heq3
    · cases heq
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

end Gabbro.Core.Goal.M1.Inout
