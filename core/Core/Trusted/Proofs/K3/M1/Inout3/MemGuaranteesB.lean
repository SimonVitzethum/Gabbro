module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemRunsBClass
public import Core.Trusted.Proofs.K3.M1.Inout3.MemConsistentB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The B guarantees for `p_mem` (assignment K3-W2b): every execution of machine
  B keeps every guarantee, because every event it contains is classified
  (`b_class_mem`): the allocation of context `0`'s 512-word cell, its sequential
  store and load, its send at label `0`, ticks, touches, answers at label `0`,
  transient runs at body addresses, crashes, noise and write-backs. The allocation
  creating the accessed cell precedes the access with no crash between
  (`thread_mem_upto`), which gives spatial safety, temporal safety, typing,
  stores within label and crash scoping; no ask, grant, share, spawn, switch, lock,
  clause, wrap, comparison, cryptographic step, erasure, free or requirement
  occurs, the declared budget and limits are absent, recovery is everywhere and no
  protocol or reach is declared.
-/

/-- The B guarantees conjunct of `GabbroGoal` for `p_mem`. -/
theorem k3m1_memFam_bGuarantees {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) :
    ∀ h, M.rowsHold txt h → h.faults = false → h.cpuFaults = false →
    ∀ x, M.execsB txt h x → M.BGuarantees txt h x := by
  intro h hrows _ _ x hx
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
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hctxs, -⟩ := hexec
  obtain ⟨hfaults, hcpu⟩ := F.rowsFF h hrows
  have hout : ∀ c, (M.decl txt).outside c = false := F.outsideF
  have hbf : ∀ {i j : Nat}, Hb x i j → i < j := fun {i j} h => hexec0.1.hbForward i j h
  have hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size := hexec0.1.domain
  have hform : ∀ i e, x.event i = some e → BEventFormMem base e :=
    b_class_mem F hrows hx
  have hdur : x.durRegion = none := by
    rw [hdurEq]
    exact F.durableF
  obtain ⟨evs0, hevOf0, hcInfo0⟩ := hctxs 0
  have hcomplete0 : ∀ j ev, x.event j = some ev →
      ((ev.ctx = 0 ∧ ev.ofHw = false) ∨ ev = .crash) →
      (j, ev) ∈ evs0 ∨ j ≤ memHeadIdx x evs0 :=
    fun j ev hj hctx => Or.inl (hevOf0.1 j ev hj hctx)
  have hupto0 := thread_mem_upto (K := x.size) F hcpu rfl hdur hbf hdom
    (fun j ev _ hev => hform j ev hev)
    (hcInfo0.1 (hout 0)).1 (bInv_init_mem F 0) (fun _ => rfl)
    (fun p hp => (hevOf0.2.1 p hp).1) hevOf0.2.2 hcomplete0
    (fun a b g owner d shp ha halt hnc =>
      (mem_hpast_init_absurd hbf hevOf0.1 hevOf0.2.2 a b g owner d shp ha halt hnc).elim)
    (fun b g hcap _ => by
      exfalso
      have h2 : (⟨0, 0, false⟩ : Handle) = ⟨b, g, true⟩ := hcap
      have h3 : false = true := congrArg Handle.write h2
      cases h3)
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
      ∃ a owner d shp, x.event a = some (.alloc 0 b 512 g owner 0 .data 0 d
          (fun _ => some (0, 1)) shp) ∧ a < i ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ i ≤ k := by
    intro i b g hacc
    rcases hacc with ⟨rf, v, d, hi⟩ | ⟨d, hi⟩
    · have hib : i ≤ x.size := ((hdom i).mp (by rw [hi]; rfl)).le
      exact (hupto0 (i, .access ⟨b, g, true⟩ ⟨0, .read, b, .sc, v, rf, 1, 0, 0⟩ none d)
        (hevOf0.1 i _ hi (Or.inl ⟨rfl, rfl⟩)) hib).2 b g (Or.inl ⟨rf, v, d, rfl⟩)
    · have hib : i ≤ x.size := ((hdom i).mp (by rw [hi]; rfl)).le
      exact (hupto0 (i, .access ⟨b, g, true⟩ ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d)
        (hevOf0.1 i _ hi (Or.inl ⟨rfl, rfl⟩)) hib).2 b g (Or.inr ⟨d, rfl⟩)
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_consistent F hexec0 hform halloc_before hbf evs0 hevOf0 hb_of_lt
  · intro i d lim hlim
    rw [hmem d] at hlim
    cases hlim
  · refine ⟨?_, ?_⟩
    · intro i hh e a d hi hwrites lb hcell
      rcases hform i _ hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
        ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
        ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
        ⟨l, heq⟩ | ⟨l', heq⟩
      · cases heq
      · cases heq
      · cases heq
        rcases hcell with ⟨a2, size2, owner, kind2, purpose, _, -, hcreated, -, -⟩ | ⟨-, hlb0⟩
        · obtain ⟨c2, dur2, ly2, shp2, hevent⟩ := hcreated
          rcases hform a2 _ hevent with ⟨b3, gen3, owner3, dd3, heq3, -⟩ | ⟨dd3, heq3⟩ |
            ⟨b3, g3, dd3, heq3⟩ | ⟨b3, g3, rf3, v3, dd3, heq3⟩ | ⟨dd3, _rd, heq3⟩ |
            ⟨cell, w, heq3⟩ | heq3 | ⟨m, heq3, -, -⟩ | heq3 |
            ⟨pc, n, cell, w, sc, ds, heq3, -⟩ | ⟨cell, w, heq3⟩ | ⟨l, heq3⟩ | ⟨l', heq3⟩
          · have h2 : lb = 0 := congrArg (fun ev : Ev => match ev with
              | .alloc _ _ _ _ _ l _ _ _ _ shp => l | _ => 0) heq3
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
          · cases heq3
          · cases heq3
        · rw [hlb0]
          show (0 : Nat) &&& (1 <<< 64) = 0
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
      · cases heq
    · intro i hh e hi _ _ _
      rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
        ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m, heq, -, -⟩ |
        heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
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
    rcases hform i _ hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
      ⟨m2, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
      ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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
        exact ⟨a2, 0, 512, owner, 0, .data, 0, dd2, fun _ => some (0, 1), shp2, ha, halt,
          Nat.le_refl b, rfl, Nat.zero_lt_one,
          by show b - b + 1 ≤ 512; rw [Nat.sub_self]; exact Nat.succ_le_succ (Nat.zero_le 511),
          fun _ hkk => by cases hkk⟩
      · obtain ⟨a2, owner, dd2, shp2, ha, halt, hbound, -⟩ :=
          halloc_before i b g (Or.inl ⟨rf, v, dd, heq ▸ hi⟩)
        cases heq
        exact ⟨a2, 0, 512, owner, 0, .data, 0, dd2, fun _ => some (0, 1), shp2, ha, halt,
          Nat.le_refl b, rfl, Nat.zero_lt_one,
          by show b - b + 1 ≤ 512; rw [Nat.sub_self]; exact Nat.succ_le_succ (Nat.zero_le 511),
          fun _ hkk => by cases hkk⟩
      · cases heq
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
    · intro i c base size gen owner label kind purpose dur ly shp hi b2 n hdur
      rw [hdurEq, hdurable] at hdur
      cases hdur
    · intro i hh e hi _ _ _
      exact (hno_devWrite i hh e hi).elim
    · intro i c base size gen owner label kind purpose dur ly shp hi
      rcases hform i _ hi with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
        ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
        ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
        ⟨l, heq⟩ | ⟨l', heq⟩
      · cases heq
        intro off ty w hoff hlay
        have hw1 : w = 1 := (congrArg Prod.snd (Option.some.inj hlay)).symm
        exact ⟨by omega, by omega⟩
      all_goals cases heq
  · intro ch ts hts
    rw [hproto ch] at hts
    cases hts
  · intro i e hi
    rcases hform i e hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
      ⟨l, heq⟩ | ⟨l', heq⟩ <;>
      first
        | (rw [heq]; exact True.intro)
        | (rw [heq]; intro r hr; rw [hreach 0] at hr; cases hr)
  · intro j c q hj
    rcases hform j _ hj with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
      ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  · refine ⟨fun i c d hi => (hno_spawn i c 0 d hi).elim,
      fun i j c1 c2 c' d1 d2 hi => (hno_spawn i c1 c' d1 hi).elim,
      fun j c c' hs hi => (hno_preempt j c c' hs hi).elim⟩
  · intro i j c c' l r r' hi
    exact (hno_lockAcquire i c l r hi).elim
  · refine ⟨fun i j hh e a d c hh' hi hj _ _ => (hno_erase j c hh' hj).elim, ?_, ?_, ?_,
      fun i j hh e c hh' hi => (hno_devWrite i hh e hi).elim,
      fun i j l w hh' e' c hh _ hj => (hno_erase j c hh hj).elim⟩
    · intro i j e l _ _ _ _ hi hlm
      rcases hform i e hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
        ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
        ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
        ⟨l2, heq⟩ | ⟨l', heq⟩ <;>
        rw [heq] at hlm <;> rcases hlm with hu | hu <;>
        simp only [Ev.ReadsMem, Ev.WritesMem] at hu
    · intro i j e e' l hi _ hwm _
      rcases hform i e hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
        ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
        ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
        ⟨l2, heq⟩ | ⟨l', heq⟩ <;>
        rw [heq] at hwm <;> simp only [Ev.WritesMem] at hwm
    · intro i j e l c hh hi hlm _
      rcases hform i e hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
        ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
        ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
        ⟨l2, heq⟩ | ⟨l', heq⟩ <;>
        rw [heq] at hlm <;> rcases hlm with hu | hu <;>
        simp only [Ev.ReadsMem, Ev.WritesMem] at hu
  · refine ⟨?_, ?_⟩
    · intro i e c hh hi huse hout a size owner label kind purpose hcreated
      rcases huse with hu | ⟨d, a2, shp, rfl⟩ | ⟨d, shp, rfl⟩
      · rcases hform i e hi with ⟨b2, gen2, owner2, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
          ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
          ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
          ⟨l, heq⟩ | ⟨l', heq⟩
        · rw [heq] at hu
          cases hu
        · rw [heq] at hu
          cases hu
        · rw [heq] at hi hu
          obtain ⟨rfl, rfl⟩ := hu
          obtain ⟨a2, owner2, dd2, shp2, ha, halt, hbound, hcrash⟩ :=
            halloc_before i b g (Or.inr ⟨dd, hi⟩)
          have hcreated2 : x.Created a2 b 512 g owner2 0 .data 0 :=
            ⟨0, dd2, fun _ => some (0, 1), shp2, ha⟩
          have haa : a = a2 := by
            by_contra hne
            obtain ⟨c1, dur1, ly1, shp1, ha1⟩ := hcreated
            obtain ⟨c2, dur2, ly2, shp3, ha2⟩ := hcreated2
            exact hexec0.2.2.1.freshGen a a2 c1 c2 b size 512 g owner owner2 label 0 kind
              .data purpose 0 dur1 dur2 ly1 ly2 shp1 shp3 hne ha1 ha2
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
          obtain ⟨a2, owner2, dd2, shp2, ha, halt, hbound, hcrash⟩ :=
            halloc_before i b g (Or.inl ⟨rf, v, dd, hi⟩)
          have hcreated2 : x.Created a2 b 512 g owner2 0 .data 0 :=
            ⟨0, dd2, fun _ => some (0, 1), shp2, ha⟩
          have haa : a = a2 := by
            by_contra hne
            obtain ⟨c1, dur1, ly1, shp1, ha1⟩ := hcreated
            obtain ⟨c2, dur2, ly2, shp3, ha2⟩ := hcreated2
            exact hexec0.2.2.1.freshGen a a2 c1 c2 b size 512 g owner owner2 label 0 kind
              .data purpose 0 dur1 dur2 ly1 ly2 shp1 shp3 hne ha1 ha2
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
        · rw [heq] at hu
          cases hu
      · exact (hno_grant i c d hh a2 shp hi).elim
      · exact (hno_share i c d hh shp hi).elim
    · intro a base size gen owner label kind purpose b2 n hcreated hdur _ _
      rw [hdurable] at hdur
      cases hdur
  · refine ⟨fun i c d hi => (hno_switch i c d hi).elim,
      fun i c c' d hi => (hno_spawn i c c' d hi).elim⟩

/-- The B guarantees conjunct of `GabbroGoal` at `p_mem`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_mem_bGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_mem h → h.faults = false → h.cpuFaults = false →
    ∀ x, M.execsB p_mem h x → M.BGuarantees p_mem h x :=
  k3m1_memFam_bGuarantees (memFacts_p_mem hE)

end Gabbro.Core.Goal.M1.Inout
