module

public import Core.Trusted.Proofs.K3.M1.Inout4.AfterB
public import Core.Trusted.Proofs.K3.PG.ChainB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Progress over machine B at the ask-once family (assignment K3-W2b r4): context
  `0` is enabled at every execution, every execution extends to one in which it
  sends, and on a fair chain after the last crash nine fair events cannot all lie
  before the next send (at most eight ask/tick/touch events precede it), so one of
  them is the send. The `p0` originals are `Proofs/K3/PG/ProgressB.lean` and
  `Proofs/K3/PG/ChainB.lean`.
-/

/-- A chain step adding the send is an advance of context `0`. -/
theorem inout_advances_of_chain_send {xs : Nat → Execution} {outside : Ctx → Bool}
    {v m : Nat}
    (hm : chainEvent xs m = some (Ev.send 0 ⟨0, 0, v⟩ 0 false none)) :
    (xs (m + 1)).AdvancesIn outside 0 (xs m).size := by
  refine ⟨Ev.send 0 ⟨0, 0, v⟩ 0 false none, hm, rfl, rfl, ?_⟩
  intro d hh hcase
  rcases hcase with ⟨a, hg⟩ | hg <;> cases hg

/-- A fair event of context `0` at the ask-once family that is not the send is its
    ask, its tick or its touch. -/
theorem inout_fair_event_tt {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hrows : M.rowsHold txt h)
    {y : Execution} (hyE : M.execsB txt h y) {i : Nat} {e : Ev}
    (hi : y.event i = some e)
    (hnotsend : ¬ ∃ v, e = Ev.send 0 ⟨0, 0, v⟩ 0 false none)
    (hfair : e.acts = true ∨ ∃ cell w, e = .touch 0 cell w) :
    (∃ d rd, e = .tick 0 d rd) ∨ (∃ cell w, e = .touch 0 cell w) ∨ e = .ask 0 0 := by
  have hform := b_class_inout F hrows hyE i e hi
  rcases hform with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨l, rfl⟩
  · exact Or.inr (Or.inr rfl)
  · exact (hnotsend ⟨v, rfl⟩).elim
  · exact Or.inl ⟨dd, _rd, rfl⟩
  · exact Or.inr (Or.inl ⟨cell, w, rfl⟩)
  · rcases hfair with hact | ⟨cell, w, hh⟩
    · have hfalse : (Ev.recv 0 m).acts = false := rfl
      rw [hfalse] at hact
      cases hact
    · cases hh
  · rcases hfair with hact | ⟨cell, w, hh⟩
    · have hfalse : (Ev.crash).acts = false := rfl
      rw [hact] at hfalse
      cases hfalse
    · cases hh
  · rcases hfair with hact | ⟨cell, w, hh⟩
    · have hfalse : (Ev.spec 0 pc n cell w sc ds).acts = false := rfl
      rw [hact] at hfalse
      cases hfalse
    · cases hh
  · rcases hfair with hact | ⟨cell, w, hh⟩
    · have hfalse : (Ev.noise cell w).acts = false := rfl
      rw [hact] at hfalse
      cases hfalse
    · cases hh
  · rcases hfair with hact | ⟨cell, w, hh⟩
    · have hfalse : (Ev.writeBack l).acts = false := rfl
      rw [hact] at hfalse
      cases hfalse
    · cases hh

/-- Context `0` is enabled at every execution of the ask-once family. -/
theorem inout_enabledB {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hrows : M.rowsHold txt h)
    (hcpu : h.cpuFaults = false) (y : Execution) (hyE : M.execsB txt h y) :
    EnabledB (M.execsB txt h) y 0 := by
  have hctxs := hyE.1.2.2.2.2.2.2.2.2.1
  obtain ⟨evs0, hEvOf0, hres0⟩ := hctxs 0
  have hth0 : Thread y (M.code txt) h 0 (TCtl.init (M.code txt) 0) evs0 :=
    (hres0.1 (F.outsideF 0)).1
  obtain ⟨tu, tail, hrel, hth, hforms, -, hhead, hnoc⟩ :=
    inout_thread_transfer_append F hrows hcpu hyE false hth0 (bInv_init_inout F 0)
      (fun p hp => (hEvOf0.2.1 p hp).1)
  have htu : tu = TCtl.init (M.code txt) 0 := ctrlRel_init hrel
  rw [htu] at hth
  obtain ⟨e, rfl, hctx, hact⟩ := hhead rfl
  obtain ⟨hzE, hExt, -, hSize⟩ :=
    inout_execsB_append F hrows hyE hforms hnoc hEvOf0 hth
  refine ⟨Execution.ofList (evList y ++ [e]) (M.initDom txt) none, e, hzE, hExt,
    by rw [hSize]; simp only [List.length_singleton], ?_, hctx, hact⟩
  have hev : (evList y ++ [e])[(evList y).length]? = some e := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero]
  have hlen : (evList y).length = y.size := length_evList hyE.1.1
  rw [← hlen]
  exact hev

/-- The finite part of progress over B at the ask-once family, in the form of the
    first conjunct of `ProgressesB`. -/
theorem inout_progressesB_finite {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hrows : M.rowsHold txt h)
    (hcpu : h.cpuFaults = false) :
    ∀ x, M.execsB txt h x → ∀ c, ((M.decl txt).outside c || deviceCtx txt c) = false →
      x.StartedThisStart c → ∀ y, M.execsB txt h y → x.Extends y →
      (∀ i, x.size ≤ i → y.event i ≠ some .crash) → y.NotEnded c →
      y.WaitingB (M.code txt) h (deviceCtx txt) c ∨
      ∃ z, M.execsB txt h z ∧ y.Extends z ∧
        (∀ i, y.size ≤ i → z.event i ≠ some .crash ∧
          (∀ l v, z.event i ≠ some (.fault l v)) ∧
          ∀ c' pc r v hh, z.event i ≠ some (.glitch c' pc r v hh)) ∧
        ∃ i, y.size ≤ i ∧ z.AdvancesIn
          (fun d => ((M.decl txt).outside d || deviceCtx txt d) && !(deviceCtx txt d))
          c i := by
  intro x hx c _ hstarted y hyE _ _ _
  rcases hstarted with rfl | ⟨i, c0, d, hi, -⟩
  · have hctxs := hyE.1.2.2.2.2.2.2.2.2.1
    obtain ⟨evs0, hEvOf0, hres0⟩ := hctxs 0
    have hth0 : Thread y (M.code txt) h 0 (TCtl.init (M.code txt) 0) evs0 :=
      (hres0.1 (F.outsideF 0)).1
    obtain ⟨tu, tail, hrel, hth, hforms, hsend, -, hnoc⟩ :=
      inout_thread_transfer_append F hrows hcpu hyE true hth0 (bInv_init_inout F 0)
        (fun p hp => (hEvOf0.2.1 p hp).1)
    have htu : tu = TCtl.init (M.code txt) 0 := ctrlRel_init hrel
    rw [htu] at hth
    obtain ⟨k, v, hk, hv⟩ := hsend rfl
    obtain ⟨hzE, hExt, hNoBad, hSize⟩ :=
      inout_execsB_append F hrows hyE hforms hnoc hEvOf0 hth
    have hlen : (evList y).length = y.size := length_evList hyE.1.1
    have hevSend : (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event
        ((evList y).length + k) = some (Ev.send 0 ⟨0, 0, v⟩ 0 false none) := by
      rw [ofList_event, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact hk
    refine Or.inr ⟨Execution.ofList (evList y ++ tail) (M.initDom txt) none, hzE, hExt,
      hNoBad, (evList y).length + k, by rw [hlen]; exact Nat.le_add_right _ _, ?_⟩
    refine ⟨Ev.send 0 ⟨0, 0, v⟩ 0 false none, hevSend, rfl, rfl, fun d hh hcase => ?_⟩
    rcases hcase with ⟨a, hg⟩ | hg <;> cases hg
  · exact (bformInout_not_spawn (b_class_inout F hrows hx i (.spawn c0 c d) hi)
      rfl).elim

/-- The chain part of progress over B at the ask-once family, in the form of the
    second conjunct of `ProgressesB`. -/
theorem inout_progressesB_chain {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hrows : M.rowsHold txt h)
    (hcpu : h.cpuFaults = false) :
    ∀ xs, ChainB (M.execsB txt h) xs → FairChainB (M.execsB txt h) xs →
      (∃ N, ∀ m, N ≤ m → (∀ l v, chainEvent xs m ≠ some (.fault l v)) ∧
        (∀ c pc r v hh, chainEvent xs m ≠ some (.glitch c pc r v hh)) ∧
        chainEvent xs m ≠ some .crash) →
      ∀ n c, ((M.decl txt).outside c || deviceCtx txt c) = false →
        (xs n).StartedThisStart c → (xs n).NotEnded c →
        ∃ m, n ≤ m ∧ ((xs (m + 1)).AdvancesIn
          (fun d => ((M.decl txt).outside d || deviceCtx txt d) && !(deviceCtx txt d))
          c (xs m).size ∨ (xs m).WaitingB (M.code txt) h (deviceCtx txt) c ∨
          ¬ (xs m).NotEnded c ∨ ∃ t, n ≤ t ∧ t ≤ m ∧ chainEvent xs t = some .crash) := by
  intro xs hchain hfair hfin n c _ hstarted _
  rcases hstarted with rfl | ⟨i, c0, d, hi, -⟩
  · obtain ⟨Nfin, hfinall⟩ := hfin
    set a := max n Nfin with haDef
    have ha_n : n ≤ a := le_max_left n Nfin
    have ha_N : Nfin ≤ a := le_max_right n Nfin
    have hEnabledAll : ∀ n', ∃ m, n' ≤ m ∧ EnabledB (M.execsB txt h) (xs m) 0 :=
      fun n' => ⟨n', Nat.le_refl _,
        inout_enabledB F hrows hcpu (xs n') (hchain n').1⟩
    have hFairApp := hfair 0 hEnabledAll
    obtain ⟨t1, e1, ht1, hev1, -, hact1⟩ := hFairApp a
    obtain ⟨t2, e2, ht2, hev2, -, hact2⟩ := hFairApp (t1 + 1)
    obtain ⟨t3, e3, ht3, hev3, -, hact3⟩ := hFairApp (t2 + 1)
    obtain ⟨t4, e4, ht4, hev4, -, hact4⟩ := hFairApp (t3 + 1)
    obtain ⟨t5, e5, ht5, hev5, -, hact5⟩ := hFairApp (t4 + 1)
    obtain ⟨t6, e6, ht6, hev6, -, hact6⟩ := hFairApp (t5 + 1)
    obtain ⟨t7, e7, ht7, hev7, -, hact7⟩ := hFairApp (t6 + 1)
    obtain ⟨t8, e8, ht8, hev8, -, hact8⟩ := hFairApp (t7 + 1)
    obtain ⟨t9, e9, ht9, hev9, -, hact9⟩ := hFairApp (t8 + 1)
    by_cases hSendEx : ∃ m, a ≤ m ∧ ∃ v,
        chainEvent xs m = some (Ev.send 0 ⟨0, 0, v⟩ 0 false none)
    · obtain ⟨m, hm, v, hmEv⟩ := hSendEx
      exact ⟨m, le_trans ha_n hm, Or.inl (inout_advances_of_chain_send hmEv)⟩
    · have hneSend : ∀ m, a ≤ m → ∀ v,
          chainEvent xs m ≠ some (Ev.send 0 ⟨0, 0, v⟩ 0 false none) :=
        fun m hm v hme => hSendEx ⟨m, hm, v, hme⟩
      have ht1a : a ≤ t1 := ht1
      have ht2a : a ≤ t2 := by omega
      have ht3a : a ≤ t3 := by omega
      have ht4a : a ≤ t4 := by omega
      have ht5a : a ≤ t5 := by omega
      have ht6a : a ≤ t6 := by omega
      have ht7a : a ≤ t7 := by omega
      have ht8a : a ≤ t8 := by omega
      have ht9a : a ≤ t9 := by omega
      have hsize : ∀ {m}, a ≤ m → (xs m).size = (xs a).size + (m - a) := by
        intro m hm
        have hsz := chain_size_add_pg hchain a (m - a)
        have heq : a + (m - a) = m := by omega
        rw [heq] at hsz
        exact hsz
      have hs1 := hsize ht1a
      have hs2 := hsize ht2a
      have hs3 := hsize ht3a
      have hs4 := hsize ht4a
      have hs5 := hsize ht5a
      have hs6 := hsize ht6a
      have hs7 := hsize ht7a
      have hs8 := hsize ht8a
      have hs9 := hsize ht9a
      have hnek1 : ¬ ∃ v, e1 = Ev.send 0 ⟨0, 0, v⟩ 0 false none := by
        rintro ⟨v, hv⟩
        exact hneSend t1 ht1a v (by rw [hev1, hv])
      have hnek2 : ¬ ∃ v, e2 = Ev.send 0 ⟨0, 0, v⟩ 0 false none := by
        rintro ⟨v, hv⟩
        exact hneSend t2 ht2a v (by rw [hev2, hv])
      have hnek3 : ¬ ∃ v, e3 = Ev.send 0 ⟨0, 0, v⟩ 0 false none := by
        rintro ⟨v, hv⟩
        exact hneSend t3 ht3a v (by rw [hev3, hv])
      have hnek4 : ¬ ∃ v, e4 = Ev.send 0 ⟨0, 0, v⟩ 0 false none := by
        rintro ⟨v, hv⟩
        exact hneSend t4 ht4a v (by rw [hev4, hv])
      have hnek5 : ¬ ∃ v, e5 = Ev.send 0 ⟨0, 0, v⟩ 0 false none := by
        rintro ⟨v, hv⟩
        exact hneSend t5 ht5a v (by rw [hev5, hv])
      have hnek6 : ¬ ∃ v, e6 = Ev.send 0 ⟨0, 0, v⟩ 0 false none := by
        rintro ⟨v, hv⟩
        exact hneSend t6 ht6a v (by rw [hev6, hv])
      have hnek7 : ¬ ∃ v, e7 = Ev.send 0 ⟨0, 0, v⟩ 0 false none := by
        rintro ⟨v, hv⟩
        exact hneSend t7 ht7a v (by rw [hev7, hv])
      have hnek8 : ¬ ∃ v, e8 = Ev.send 0 ⟨0, 0, v⟩ 0 false none := by
        rintro ⟨v, hv⟩
        exact hneSend t8 ht8a v (by rw [hev8, hv])
      have hnek9 : ¬ ∃ v, e9 = Ev.send 0 ⟨0, 0, v⟩ 0 false none := by
        rintro ⟨v, hv⟩
        exact hneSend t9 ht9a v (by rw [hev9, hv])
      have hform1 := inout_fair_event_tt F hrows hcpu (hchain (t1 + 1)).1 hev1 hnek1
        hact1
      have hform2 := inout_fair_event_tt F hrows hcpu (hchain (t2 + 1)).1 hev2 hnek2
        hact2
      have hform3 := inout_fair_event_tt F hrows hcpu (hchain (t3 + 1)).1 hev3 hnek3
        hact3
      have hform4 := inout_fair_event_tt F hrows hcpu (hchain (t4 + 1)).1 hev4 hnek4
        hact4
      have hform5 := inout_fair_event_tt F hrows hcpu (hchain (t5 + 1)).1 hev5 hnek5
        hact5
      have hform6 := inout_fair_event_tt F hrows hcpu (hchain (t6 + 1)).1 hev6 hnek6
        hact6
      have hform7 := inout_fair_event_tt F hrows hcpu (hchain (t7 + 1)).1 hev7 hnek7
        hact7
      have hform8 := inout_fair_event_tt F hrows hcpu (hchain (t8 + 1)).1 hev8 hnek8
        hact8
      have hform9 := inout_fair_event_tt F hrows hcpu (hchain (t9 + 1)).1 hev9 hnek9
        hact9
      have htt1 : isTTAsk e1 = true := by
        rcases hform1 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl <;> rfl
      have htt2 : isTTAsk e2 = true := by
        rcases hform2 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl <;> rfl
      have htt3 : isTTAsk e3 = true := by
        rcases hform3 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl <;> rfl
      have htt4 : isTTAsk e4 = true := by
        rcases hform4 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl <;> rfl
      have htt5 : isTTAsk e5 = true := by
        rcases hform5 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl <;> rfl
      have htt6 : isTTAsk e6 = true := by
        rcases hform6 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl <;> rfl
      have htt7 : isTTAsk e7 = true := by
        rcases hform7 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl <;> rfl
      have htt8 : isTTAsk e8 = true := by
        rcases hform8 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl <;> rfl
      have htt9 : isTTAsk e9 = true := by
        rcases hform9 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl <;> rfl
      have hctxof1 : e1.ctx = 0 ∧ e1.ofHw = false := by
        rcases hform1 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl <;> exact ⟨rfl, rfl⟩
      have hctxof2 : e2.ctx = 0 ∧ e2.ofHw = false := by
        rcases hform2 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl <;> exact ⟨rfl, rfl⟩
      have hctxof3 : e3.ctx = 0 ∧ e3.ofHw = false := by
        rcases hform3 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl <;> exact ⟨rfl, rfl⟩
      have hctxof4 : e4.ctx = 0 ∧ e4.ofHw = false := by
        rcases hform4 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl <;> exact ⟨rfl, rfl⟩
      have hctxof5 : e5.ctx = 0 ∧ e5.ofHw = false := by
        rcases hform5 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl <;> exact ⟨rfl, rfl⟩
      have hctxof6 : e6.ctx = 0 ∧ e6.ofHw = false := by
        rcases hform6 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl <;> exact ⟨rfl, rfl⟩
      have hctxof7 : e7.ctx = 0 ∧ e7.ofHw = false := by
        rcases hform7 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl <;> exact ⟨rfl, rfl⟩
      have hctxof8 : e8.ctx = 0 ∧ e8.ofHw = false := by
        rcases hform8 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl <;> exact ⟨rfl, rfl⟩
      have hctxof9 : e9.ctx = 0 ∧ e9.ofHw = false := by
        rcases hform9 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl <;> exact ⟨rfl, rfl⟩
      have hyE := (hchain (t9 + 1)).1
      have hctxs := hyE.1.2.2.2.2.2.2.2.2.1
      obtain ⟨evs0, hEvOf0, hres0⟩ := hctxs 0
      have hth0 : Thread (xs (t9 + 1)) (M.code txt) h 0 (TCtl.init (M.code txt) 0)
          evs0 :=
        (hres0.1 (F.outsideF 0)).1
      have hpair0 : evs0.Pairwise (fun p q => p.1 < q.1) :=
        eventsOf_pairwise_lt hyE.1.1 hEvOf0
      obtain ⟨u, eh, hBu, hThU, hchar, hpairEh⟩ :=
        inout_afterCtl_exists F hcpu (fun i m hi => recv_label_inout F hyE i 0 m hi)
          (xs a).size hth0 (bInv_init_inout F 0) hpair0
      have hyEv1 : (xs (t9 + 1)).event (xs t1).size = some e1 := by
        rw [chain_event_in_final_pg hchain (show t1 < t9 + 1 by omega)]
        exact hev1
      have hyEv2 : (xs (t9 + 1)).event (xs t2).size = some e2 := by
        rw [chain_event_in_final_pg hchain (show t2 < t9 + 1 by omega)]
        exact hev2
      have hyEv3 : (xs (t9 + 1)).event (xs t3).size = some e3 := by
        rw [chain_event_in_final_pg hchain (show t3 < t9 + 1 by omega)]
        exact hev3
      have hyEv4 : (xs (t9 + 1)).event (xs t4).size = some e4 := by
        rw [chain_event_in_final_pg hchain (show t4 < t9 + 1 by omega)]
        exact hev4
      have hyEv5 : (xs (t9 + 1)).event (xs t5).size = some e5 := by
        rw [chain_event_in_final_pg hchain (show t5 < t9 + 1 by omega)]
        exact hev5
      have hyEv6 : (xs (t9 + 1)).event (xs t6).size = some e6 := by
        rw [chain_event_in_final_pg hchain (show t6 < t9 + 1 by omega)]
        exact hev6
      have hyEv7 : (xs (t9 + 1)).event (xs t7).size = some e7 := by
        rw [chain_event_in_final_pg hchain (show t7 < t9 + 1 by omega)]
        exact hev7
      have hyEv8 : (xs (t9 + 1)).event (xs t8).size = some e8 := by
        rw [chain_event_in_final_pg hchain (show t8 < t9 + 1 by omega)]
        exact hev8
      have hyEv9 : (xs (t9 + 1)).event (xs t9).size = some e9 := by
        rw [chain_event_in_final_pg hchain (show t9 < t9 + 1 by omega)]
        exact hev9
      have hmemEv : ∀ {tk : Nat} {ek : Ev}, (xs (t9 + 1)).event (xs tk).size = some ek →
          ek.ctx = 0 → ek.ofHw = false → ((xs tk).size, ek) ∈ evs0 :=
        fun hev hctx hof => hEvOf0.1 _ _ hev (Or.inl ⟨hctx, hof⟩)
      have hpGe1 : (xs a).size ≤ ((xs t1).size, e1).1 := by
        show (xs a).size ≤ (xs t1).size
        rw [hs1]
        omega
      have hpGe2 : (xs a).size ≤ ((xs t2).size, e2).1 := by
        show (xs a).size ≤ (xs t2).size
        rw [hs2]
        omega
      have hpGe3 : (xs a).size ≤ ((xs t3).size, e3).1 := by
        show (xs a).size ≤ (xs t3).size
        rw [hs3]
        omega
      have hpGe4 : (xs a).size ≤ ((xs t4).size, e4).1 := by
        show (xs a).size ≤ (xs t4).size
        rw [hs4]
        omega
      have hpGe5 : (xs a).size ≤ ((xs t5).size, e5).1 := by
        show (xs a).size ≤ (xs t5).size
        rw [hs5]
        omega
      have hpGe6 : (xs a).size ≤ ((xs t6).size, e6).1 := by
        show (xs a).size ≤ (xs t6).size
        rw [hs6]
        omega
      have hpGe7 : (xs a).size ≤ ((xs t7).size, e7).1 := by
        show (xs a).size ≤ (xs t7).size
        rw [hs7]
        omega
      have hpGe8 : (xs a).size ≤ ((xs t8).size, e8).1 := by
        show (xs a).size ≤ (xs t8).size
        rw [hs8]
        omega
      have hpGe9 : (xs a).size ≤ ((xs t9).size, e9).1 := by
        show (xs a).size ≤ (xs t9).size
        rw [hs9]
        omega
      have hpk1 : ((xs t1).size, e1) ∈ eh :=
        (hchar _).mpr ⟨hmemEv hyEv1 hctxof1.1 hctxof1.2, hpGe1⟩
      have hpk2 : ((xs t2).size, e2) ∈ eh :=
        (hchar _).mpr ⟨hmemEv hyEv2 hctxof2.1 hctxof2.2, hpGe2⟩
      have hpk3 : ((xs t3).size, e3) ∈ eh :=
        (hchar _).mpr ⟨hmemEv hyEv3 hctxof3.1 hctxof3.2, hpGe3⟩
      have hpk4 : ((xs t4).size, e4) ∈ eh :=
        (hchar _).mpr ⟨hmemEv hyEv4 hctxof4.1 hctxof4.2, hpGe4⟩
      have hpk5 : ((xs t5).size, e5) ∈ eh :=
        (hchar _).mpr ⟨hmemEv hyEv5 hctxof5.1 hctxof5.2, hpGe5⟩
      have hpk6 : ((xs t6).size, e6) ∈ eh :=
        (hchar _).mpr ⟨hmemEv hyEv6 hctxof6.1 hctxof6.2, hpGe6⟩
      have hpk7 : ((xs t7).size, e7) ∈ eh :=
        (hchar _).mpr ⟨hmemEv hyEv7 hctxof7.1 hctxof7.2, hpGe7⟩
      have hpk8 : ((xs t8).size, e8) ∈ eh :=
        (hchar _).mpr ⟨hmemEv hyEv8 hctxof8.1 hctxof8.2, hpGe8⟩
      have hpk9 : ((xs t9).size, e9) ∈ eh :=
        (hchar _).mpr ⟨hmemEv hyEv9 hctxof9.1 hctxof9.2, hpGe9⟩
      have hNoSendEh : ∀ p ∈ eh, ¬ ∃ v, p.2 = Ev.send 0 ⟨0, 0, v⟩ 0 false none := by
        intro p hp hsend
        obtain ⟨hpEv, hpGe⟩ := (hchar p).mp hp
        have hyEvP : (xs (t9 + 1)).event p.1 = some p.2 := (hEvOf0.2.1 p hpEv).1
        have hltSize : p.1 < (xs (t9 + 1)).size := by
          have hWF := hyE.1.1
          exact (hWF.domain p.1).mp (by rw [hyEvP]; exact Option.isSome_some)
        have hmSize : (xs (a + (p.1 - (xs a).size))).size = p.1 := by
          rw [hsize (Nat.le_add_right a (p.1 - (xs a).size))]
          omega
        have hmLt : a + (p.1 - (xs a).size) < t9 + 1 := by
          have hsizeM := hsize (Nat.le_add_right a (p.1 - (xs a).size))
          have hsizeTop := hsize (show a ≤ t9 + 1 by omega)
          omega
        have hEvM := chain_event_in_final_pg hchain hmLt
        rw [hmSize] at hEvM
        obtain ⟨v, hp2⟩ := hsend
        exact hneSend _ (Nat.le_add_right a _) v (by rw [← hEvM, hyEvP, hp2])
      have hNoCrashEh : ∀ p ∈ eh, p.2 ≠ .crash := by
        intro p hp hcr
        obtain ⟨hpEv, hpGe⟩ := (hchar p).mp hp
        have hyEvP : (xs (t9 + 1)).event p.1 = some p.2 := (hEvOf0.2.1 p hpEv).1
        have hltSize : p.1 < (xs (t9 + 1)).size := by
          have hWF := hyE.1.1
          exact (hWF.domain p.1).mp (by rw [hyEvP]; exact Option.isSome_some)
        have hmSize : (xs (a + (p.1 - (xs a).size))).size = p.1 := by
          rw [hsize (Nat.le_add_right a (p.1 - (xs a).size))]
          omega
        have hmLt : a + (p.1 - (xs a).size) < t9 + 1 := by
          have hsizeM := hsize (Nat.le_add_right a (p.1 - (xs a).size))
          have hsizeTop := hsize (show a ≤ t9 + 1 by omega)
          omega
        have hEvM := chain_event_in_final_pg hchain hmLt
        rw [hmSize] at hEvM
        have hmge : Nfin ≤ a + (p.1 - (xs a).size) := by omega
        exact (hfinall _ hmge).2.2 (by rw [← hEvM, hyEvP, hcr])
      have hSpair : [((xs t1).size, e1), ((xs t2).size, e2), ((xs t3).size, e3),
          ((xs t4).size, e4), ((xs t5).size, e5), ((xs t6).size, e6),
          ((xs t7).size, e7), ((xs t8).size, e8), ((xs t9).size, e9)].Pairwise
          (fun p q => p.1 < q.1) := by
        refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_
          (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
          (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
          (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
          List.Pairwise.nil)))))))
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hq
          · show (xs t1).size < (xs t2).size; omega
          · show (xs t1).size < (xs t3).size; omega
          · show (xs t1).size < (xs t4).size; omega
          · show (xs t1).size < (xs t5).size; omega
          · show (xs t1).size < (xs t6).size; omega
          · show (xs t1).size < (xs t7).size; omega
          · show (xs t1).size < (xs t8).size; omega
          · show (xs t1).size < (xs t9).size; omega
          · cases hq
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hq
          · show (xs t2).size < (xs t3).size; omega
          · show (xs t2).size < (xs t4).size; omega
          · show (xs t2).size < (xs t5).size; omega
          · show (xs t2).size < (xs t6).size; omega
          · show (xs t2).size < (xs t7).size; omega
          · show (xs t2).size < (xs t8).size; omega
          · show (xs t2).size < (xs t9).size; omega
          · cases hq
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | hq
          · show (xs t3).size < (xs t4).size; omega
          · show (xs t3).size < (xs t5).size; omega
          · show (xs t3).size < (xs t6).size; omega
          · show (xs t3).size < (xs t7).size; omega
          · show (xs t3).size < (xs t8).size; omega
          · show (xs t3).size < (xs t9).size; omega
          · cases hq
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | hq
          · show (xs t4).size < (xs t5).size; omega
          · show (xs t4).size < (xs t6).size; omega
          · show (xs t4).size < (xs t7).size; omega
          · show (xs t4).size < (xs t8).size; omega
          · show (xs t4).size < (xs t9).size; omega
          · cases hq
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | rfl | rfl | hq
          · show (xs t5).size < (xs t6).size; omega
          · show (xs t5).size < (xs t7).size; omega
          · show (xs t5).size < (xs t8).size; omega
          · show (xs t5).size < (xs t9).size; omega
          · cases hq
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | rfl | hq
          · show (xs t6).size < (xs t7).size; omega
          · show (xs t6).size < (xs t8).size; omega
          · show (xs t6).size < (xs t9).size; omega
          · cases hq
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | hq
          · show (xs t7).size < (xs t8).size; omega
          · show (xs t7).size < (xs t9).size; omega
          · cases hq
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · show (xs t8).size < (xs t9).size; omega
          · cases hq
        · intro q hq
          cases hq
      have hmemS : ∀ p ∈ [((xs t1).size, e1), ((xs t2).size, e2), ((xs t3).size, e3),
          ((xs t4).size, e4), ((xs t5).size, e5), ((xs t6).size, e6),
          ((xs t7).size, e7), ((xs t8).size, e8), ((xs t9).size, e9)], p ∈ eh := by
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hp
        · exact hpk1
        · exact hpk2
        · exact hpk3
        · exact hpk4
        · exact hpk5
        · exact hpk6
        · exact hpk7
        · exact hpk8
        · exact hpk9
        · cases hp
      have httS : ∀ p ∈ [((xs t1).size, e1), ((xs t2).size, e2), ((xs t3).size, e3),
          ((xs t4).size, e4), ((xs t5).size, e5), ((xs t6).size, e6),
          ((xs t7).size, e7), ((xs t8).size, e8), ((xs t9).size, e9)],
          isTTAsk p.2 = true := by
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hp
        · exact htt1
        · exact htt2
        · exact htt3
        · exact htt4
        · exact htt5
        · exact htt6
        · exact htt7
        · exact htt8
        · exact htt9
        · cases hp
      have hge9 := filter_length_ge_of_pairwise_gen (P := isTTAsk) hpairEh hSpair
        hmemS httS
      have hlen9 : ([((xs t1).size, e1), ((xs t2).size, e2), ((xs t3).size, e3),
          ((xs t4).size, e4), ((xs t5).size, e5), ((xs t6).size, e6),
          ((xs t7).size, e7), ((xs t8).size, e8), ((xs t9).size, e9)] :
          List (Nat × Ev)).length = 9 := rfl
      rw [hlen9] at hge9
      have hle := inout_ttCount_add_one_le F hcpu
        (fun i m hi => recv_label_inout F hyE i 0 m hi) hThU hBu hNoSendEh hNoCrashEh
      have hremle := (remInout_bounds hBu).2
      exact False.elim (by omega)
  · exact (bformInout_not_spawn (b_class_inout F hrows (hchain n).1 i (.spawn c0 c d)
      hi) rfl).elim

/-- Progress over machine B at the ask-once family, in the exact form of the
    `ProgressesB` conjunct of the goal statement. -/
theorem inout_progressesB {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hrows : M.rowsHold txt h)
    (hcpu : h.cpuFaults = false) :
    ProgressesB (M.execsB txt h) (M.code txt) h
      (fun c => ((M.decl txt).outside c || deviceCtx txt c)) (deviceCtx txt) :=
  ⟨inout_progressesB_finite F hrows hcpu, inout_progressesB_chain F hrows hcpu⟩

/-- Progress over machine B at the ask-once family, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_inoutFam_progressesB {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) :
    ∀ h, M.rowsHold txt h → h.cpuFaults = false →
      ProgressesB (M.execsB txt h) (M.code txt) h
        (fun c => ((M.decl txt).outside c || deviceCtx txt c)) (deviceCtx txt) :=
  fun h hrows hcpu => inout_progressesB F hrows hcpu

/-- Progress over machine B at `p_inout`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_inout_progressesB {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_inout h → h.cpuFaults = false →
      ProgressesB (M.execsB p_inout h) (M.code p_inout) h
        (fun c => ((M.decl p_inout).outside c || deviceCtx p_inout c))
        (deviceCtx p_inout) :=
  fun h hrows hcpu => inout_progressesB (inoutFacts_p_inout hE) hrows hcpu

end Gabbro.Core.Goal.M1.Inout
