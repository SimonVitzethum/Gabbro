module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.ProgressB
public import Core.Trusted.Proofs.K3.M1.Conc.Session3.AfterB
public import Core.Trusted.Proofs.K3.PG.ChainB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  The chain part of progress over machine B at the session body (assignment
  K3-W5b r2, task 2; the `ChainF1B` pattern of W1e): on a fair chain, context
  `0` is enabled everywhere, so fairness gives its tick, touch, ask and send
  events again and again. After the last crash and the last fault, nine of
  them cannot all be ticks and touches: the remaining-length bound of
  `PhaseB` allows at most eight before a send, so one of the nine is the ask
  or the send, which is an advance of context `0`.
  -/

/-- A fair event of context `0` at a session text is the send, the ask, its
    tick or its touch. -/
theorem sess_fair_event_form {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {hw : Hw} (hc : hw.cpuFaults = false) {y : Execution} (hyE : M.execsB txt hw y)
    {i : Nat} {e : Ev} (hi : y.event i = some e)
    (hfair : e.acts = true ∨ ∃ cell w, e = .touch 0 cell w) :
    (∃ v, e = .send 0 ⟨0, 0, v⟩ 0 false none ∧ v < 2 ^ 64) ∨ e = .ask 0 0 ∨
      (∃ d rd, e = .tick 0 d rd) ∨ (∃ cell w, e = .touch 0 cell w) := by
  have hform := sess_b_class F hc hyE i e hi
  rcases hform with rfl | ⟨v, rfl, hv⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl ⟨v, rfl, hv⟩
  · exact Or.inr (Or.inr (Or.inl ⟨dd, _rd, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨cell, w, rfl⟩))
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
    · have hfalse : (Ev.fault l v).acts = false := rfl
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

/-- The chain part of progress over B at a session text, in the form of the
    second conjunct of `ProgressesB`. -/
theorem sess_progressesB_chain {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {hw : Hw} (hc : hw.cpuFaults = false) :
    ∀ xs, ChainB (M.execsB txt hw) xs → FairChainB (M.execsB txt hw) xs →
      (∃ N, ∀ m, N ≤ m → (∀ l v, chainEvent xs m ≠ some (.fault l v)) ∧
        (∀ c pc r v hh, chainEvent xs m ≠ some (.glitch c pc r v hh)) ∧
        chainEvent xs m ≠ some .crash) →
      ∀ n c, ((M.decl txt).outside c || deviceCtx txt c) = false →
        (xs n).StartedThisStart c → (xs n).NotEnded c →
        ∃ m, n ≤ m ∧ ((xs (m + 1)).AdvancesIn
          (fun d => ((M.decl txt).outside d || deviceCtx txt d) && !(deviceCtx txt d))
          c (xs m).size ∨ (xs m).WaitingB (M.code txt) hw (deviceCtx txt) c ∨
          ¬ (xs m).NotEnded c ∨ ∃ t, n ≤ t ∧ t ≤ m ∧ chainEvent xs t = some .crash) := by
  intro xs hchain hfair hfin n c _ hstarted _
  rcases hstarted with rfl | ⟨i, c0, d, hi, -⟩
  · obtain ⟨Nfin, hfinN⟩ := hfin
    set a := max n Nfin with haDef
    have ha_n : n ≤ a := le_max_left n Nfin
    have haN : Nfin ≤ a := le_max_right n Nfin
    have hEnabledAll : ∀ n', ∃ m, n' ≤ m ∧ EnabledB (M.execsB txt hw) (xs m) 0 :=
      fun n' => ⟨n', Nat.le_refl _, sess_enabledB F hc (xs n') (hchain n').1⟩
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
    by_cases hAdvEx : ∃ m, a ≤ m ∧ ((∃ v, chainEvent xs m =
        some (.send 0 ⟨0, 0, v⟩ 0 false none)) ∨ chainEvent xs m = some (.ask 0 0))
    · obtain ⟨m, hm, hmev⟩ := hAdvEx
      refine ⟨m, le_trans ha_n hm, Or.inl ?_⟩
      rcases hmev with ⟨v, hmEv⟩ | hmEv
      · exact ⟨.send 0 ⟨0, 0, v⟩ 0 false none, hmEv, rfl, rfl, fun d _ hcase => by
          rcases hcase with ⟨a2, hg⟩ | hg <;> cases hg⟩
      · exact ⟨.ask 0 0, hmEv, rfl, rfl, fun d _ hcase => by
          rcases hcase with ⟨a2, hg⟩ | hg <;> cases hg⟩
    · have hneAdv : ∀ m, a ≤ m → ¬((∃ v, chainEvent xs m =
          some (.send 0 ⟨0, 0, v⟩ 0 false none)) ∨ chainEvent xs m = some (.ask 0 0)) :=
        fun m hm hme => hAdvEx ⟨m, hm, hme⟩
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
      have hne1 : (∀ v, e1 ≠ .send 0 ⟨0, 0, v⟩ 0 false none) ∧ e1 ≠ .ask 0 0 :=
        ⟨fun v hv => hneAdv t1 ht1a (Or.inl ⟨v, by rw [hev1, hv]⟩),
          fun hv => hneAdv t1 ht1a (Or.inr (by rw [hev1, hv]))⟩
      have hne2 : (∀ v, e2 ≠ .send 0 ⟨0, 0, v⟩ 0 false none) ∧ e2 ≠ .ask 0 0 :=
        ⟨fun v hv => hneAdv t2 ht2a (Or.inl ⟨v, by rw [hev2, hv]⟩),
          fun hv => hneAdv t2 ht2a (Or.inr (by rw [hev2, hv]))⟩
      have hne3 : (∀ v, e3 ≠ .send 0 ⟨0, 0, v⟩ 0 false none) ∧ e3 ≠ .ask 0 0 :=
        ⟨fun v hv => hneAdv t3 ht3a (Or.inl ⟨v, by rw [hev3, hv]⟩),
          fun hv => hneAdv t3 ht3a (Or.inr (by rw [hev3, hv]))⟩
      have hne4 : (∀ v, e4 ≠ .send 0 ⟨0, 0, v⟩ 0 false none) ∧ e4 ≠ .ask 0 0 :=
        ⟨fun v hv => hneAdv t4 ht4a (Or.inl ⟨v, by rw [hev4, hv]⟩),
          fun hv => hneAdv t4 ht4a (Or.inr (by rw [hev4, hv]))⟩
      have hne5 : (∀ v, e5 ≠ .send 0 ⟨0, 0, v⟩ 0 false none) ∧ e5 ≠ .ask 0 0 :=
        ⟨fun v hv => hneAdv t5 ht5a (Or.inl ⟨v, by rw [hev5, hv]⟩),
          fun hv => hneAdv t5 ht5a (Or.inr (by rw [hev5, hv]))⟩
      have hne6 : (∀ v, e6 ≠ .send 0 ⟨0, 0, v⟩ 0 false none) ∧ e6 ≠ .ask 0 0 :=
        ⟨fun v hv => hneAdv t6 ht6a (Or.inl ⟨v, by rw [hev6, hv]⟩),
          fun hv => hneAdv t6 ht6a (Or.inr (by rw [hev6, hv]))⟩
      have hne7 : (∀ v, e7 ≠ .send 0 ⟨0, 0, v⟩ 0 false none) ∧ e7 ≠ .ask 0 0 :=
        ⟨fun v hv => hneAdv t7 ht7a (Or.inl ⟨v, by rw [hev7, hv]⟩),
          fun hv => hneAdv t7 ht7a (Or.inr (by rw [hev7, hv]))⟩
      have hne8 : (∀ v, e8 ≠ .send 0 ⟨0, 0, v⟩ 0 false none) ∧ e8 ≠ .ask 0 0 :=
        ⟨fun v hv => hneAdv t8 ht8a (Or.inl ⟨v, by rw [hev8, hv]⟩),
          fun hv => hneAdv t8 ht8a (Or.inr (by rw [hev8, hv]))⟩
      have hne9 : (∀ v, e9 ≠ .send 0 ⟨0, 0, v⟩ 0 false none) ∧ e9 ≠ .ask 0 0 :=
        ⟨fun v hv => hneAdv t9 ht9a (Or.inl ⟨v, by rw [hev9, hv]⟩),
          fun hv => hneAdv t9 ht9a (Or.inr (by rw [hev9, hv]))⟩
      have hform1 := sess_fair_event_form F hc (hchain (t1 + 1)).1 hev1 hact1
      have hform2 := sess_fair_event_form F hc (hchain (t2 + 1)).1 hev2 hact2
      have hform3 := sess_fair_event_form F hc (hchain (t3 + 1)).1 hev3 hact3
      have hform4 := sess_fair_event_form F hc (hchain (t4 + 1)).1 hev4 hact4
      have hform5 := sess_fair_event_form F hc (hchain (t5 + 1)).1 hev5 hact5
      have hform6 := sess_fair_event_form F hc (hchain (t6 + 1)).1 hev6 hact6
      have hform7 := sess_fair_event_form F hc (hchain (t7 + 1)).1 hev7 hact7
      have hform8 := sess_fair_event_form F hc (hchain (t8 + 1)).1 hev8 hact8
      have hform9 := sess_fair_event_form F hc (hchain (t9 + 1)).1 hev9 hact9
      have htt1 : isTTB e1 = true := by
        rcases hform1 with ⟨v, heq, -⟩ | heq | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩
        · exact (hne1.1 v heq).elim
        · exact (hne1.2 heq).elim
        · rfl
        · rfl
      have htt2 : isTTB e2 = true := by
        rcases hform2 with ⟨v, heq, -⟩ | heq | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩
        · exact (hne2.1 v heq).elim
        · exact (hne2.2 heq).elim
        · rfl
        · rfl
      have htt3 : isTTB e3 = true := by
        rcases hform3 with ⟨v, heq, -⟩ | heq | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩
        · exact (hne3.1 v heq).elim
        · exact (hne3.2 heq).elim
        · rfl
        · rfl
      have htt4 : isTTB e4 = true := by
        rcases hform4 with ⟨v, heq, -⟩ | heq | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩
        · exact (hne4.1 v heq).elim
        · exact (hne4.2 heq).elim
        · rfl
        · rfl
      have htt5 : isTTB e5 = true := by
        rcases hform5 with ⟨v, heq, -⟩ | heq | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩
        · exact (hne5.1 v heq).elim
        · exact (hne5.2 heq).elim
        · rfl
        · rfl
      have htt6 : isTTB e6 = true := by
        rcases hform6 with ⟨v, heq, -⟩ | heq | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩
        · exact (hne6.1 v heq).elim
        · exact (hne6.2 heq).elim
        · rfl
        · rfl
      have htt7 : isTTB e7 = true := by
        rcases hform7 with ⟨v, heq, -⟩ | heq | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩
        · exact (hne7.1 v heq).elim
        · exact (hne7.2 heq).elim
        · rfl
        · rfl
      have htt8 : isTTB e8 = true := by
        rcases hform8 with ⟨v, heq, -⟩ | heq | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩
        · exact (hne8.1 v heq).elim
        · exact (hne8.2 heq).elim
        · rfl
        · rfl
      have htt9 : isTTB e9 = true := by
        rcases hform9 with ⟨v, heq, -⟩ | heq | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩
        · exact (hne9.1 v heq).elim
        · exact (hne9.2 heq).elim
        · rfl
        · rfl
      have hctxof1 : e1.ctx = 0 ∧ e1.ofHw = false := by
        rcases hform1 with ⟨v, heq, -⟩ | heq | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩
        · exact (hne1.1 v heq).elim
        · exact (hne1.2 heq).elim
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      have hctxof2 : e2.ctx = 0 ∧ e2.ofHw = false := by
        rcases hform2 with ⟨v, heq, -⟩ | heq | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩
        · exact (hne2.1 v heq).elim
        · exact (hne2.2 heq).elim
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      have hctxof3 : e3.ctx = 0 ∧ e3.ofHw = false := by
        rcases hform3 with ⟨v, heq, -⟩ | heq | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩
        · exact (hne3.1 v heq).elim
        · exact (hne3.2 heq).elim
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      have hctxof4 : e4.ctx = 0 ∧ e4.ofHw = false := by
        rcases hform4 with ⟨v, heq, -⟩ | heq | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩
        · exact (hne4.1 v heq).elim
        · exact (hne4.2 heq).elim
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      have hctxof5 : e5.ctx = 0 ∧ e5.ofHw = false := by
        rcases hform5 with ⟨v, heq, -⟩ | heq | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩
        · exact (hne5.1 v heq).elim
        · exact (hne5.2 heq).elim
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      have hctxof6 : e6.ctx = 0 ∧ e6.ofHw = false := by
        rcases hform6 with ⟨v, heq, -⟩ | heq | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩
        · exact (hne6.1 v heq).elim
        · exact (hne6.2 heq).elim
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      have hctxof7 : e7.ctx = 0 ∧ e7.ofHw = false := by
        rcases hform7 with ⟨v, heq, -⟩ | heq | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩
        · exact (hne7.1 v heq).elim
        · exact (hne7.2 heq).elim
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      have hctxof8 : e8.ctx = 0 ∧ e8.ofHw = false := by
        rcases hform8 with ⟨v, heq, -⟩ | heq | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩
        · exact (hne8.1 v heq).elim
        · exact (hne8.2 heq).elim
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      have hctxof9 : e9.ctx = 0 ∧ e9.ofHw = false := by
        rcases hform9 with ⟨v, heq, -⟩ | heq | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩
        · exact (hne9.1 v heq).elim
        · exact (hne9.2 heq).elim
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      have hyE := (hchain (t9 + 1)).1
      have hctxs := hyE.1.2.2.2.2.2.2.2.2.1
      obtain ⟨evs0, hEvOf0, hres0⟩ := hctxs 0
      have hth0 : Thread (xs (t9 + 1)) (M.code txt) hw 0 (TCtl.init (M.code txt) 0) evs0 :=
        (hres0.1 (F.outsideF 0)).1
      have hpair0 : evs0.Pairwise (fun p q => p.1 < q.1) :=
        eventsOf_pairwise_lt hyE.1.1 hEvOf0
      have hnow : ∀ j msg, (xs (t9 + 1)).event j = some (.recv 0 msg) →
          msg.label = 0 ∧ msg.payload < 2 ^ 64 := by
        intro j msg hj
        obtain ⟨h1, h2⟩ := hyE.2.2.1 j 0 msg hj
        rw [labelOfText_eq_qlabel, F.qlabelF] at h1
        exact ⟨h1, h2⟩
      obtain ⟨u, eh, hBu, hThU, hchar, hpairEh⟩ :=
        sess_afterCtl_exists F hc (sess_domainAt_zero F hc hyE) hnow (xs a).size hth0
          (sessBInv_init F 0) hpair0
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
      have hNoEvEh : ∀ p ∈ eh, (∀ v, p.2 ≠ .send 0 ⟨0, 0, v⟩ 0 false none) ∧
          p.2 ≠ .crash := by
        intro p hp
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
        refine ⟨fun v hsend => hneAdv _ (Nat.le_add_right a _) (Or.inl ⟨v, ?_⟩),
          fun hcrash => (hfinN _ (le_trans haN (Nat.le_add_right a _))).2.2 ?_⟩
        · rw [← hEvM, hyEvP, hsend]
        · rw [← hEvM, hyEvP, hcrash]
      have hSpair : [((xs t1).size, e1), ((xs t2).size, e2), ((xs t3).size, e3),
          ((xs t4).size, e4), ((xs t5).size, e5), ((xs t6).size, e6),
          ((xs t7).size, e7), ((xs t8).size, e8), ((xs t9).size, e9)].Pairwise
          (fun p q => p.1 < q.1) := by
        refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_
          (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
          (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
          (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
          (List.Pairwise.cons ?_ List.Pairwise.nil))))))))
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
          isTTB p.2 = true := by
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
      have hge9 := filter_length_ge_of_pairwise hpairEh hSpair hmemS httS
      have hlen9 : ([((xs t1).size, e1), ((xs t2).size, e2), ((xs t3).size, e3),
          ((xs t4).size, e4), ((xs t5).size, e5), ((xs t6).size, e6),
          ((xs t7).size, e7), ((xs t8).size, e8), ((xs t9).size, e9)] :
          List (Nat × Ev)).length = 9 := rfl
      rw [hlen9] at hge9
      have hle := sess_ttCount_add_one_le F hc hnow hThU hBu hNoEvEh
      have hremle := (sessRemB_bounds hBu).2
      exact False.elim (by omega)
  · have hform := sess_b_class F hc (hchain n).1 i (.spawn c0 c d) hi
    rcases hform with hcase | ⟨v, hcase, -⟩ | ⟨d2, rd, hcase⟩ | ⟨cell, w, hcase⟩ |
      ⟨m, hcase, -, -⟩ | hcase | ⟨pc, n2, cell, w, sc, ds, hcase, -⟩ |
      ⟨l, v2, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ <;> cases hcase

/-- Progress over machine B at a session text, in the exact form of
    `ProgressesB`. -/
theorem sessFam_progressesB {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {hw : Hw} (hc : hw.cpuFaults = false) :
    ProgressesB (M.execsB txt hw) (M.code txt) hw
      (fun c => (M.decl txt).outside c || deviceCtx txt c) (deviceCtx txt) :=
  ⟨sess_progressesB_finite F hc, sess_progressesB_chain F hc⟩

/-- The progress leg over B at `p_sessA`. -/
theorem k3m1_sessA_progressesB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (_hr : M.rowsHold p_sessA h) (hc : h.cpuFaults = false) :
    ProgressesB (M.execsB p_sessA h) (M.code p_sessA) h
      (fun c => (M.decl p_sessA).outside c || deviceCtx p_sessA c) (deviceCtx p_sessA) :=
  sessFam_progressesB (sessFacts_p_sessA hE) hc

/-- The progress leg over B at `p_sessB`. -/
theorem k3m1_sessB_progressesB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (_hr : M.rowsHold p_sessB h) (hc : h.cpuFaults = false) :
    ProgressesB (M.execsB p_sessB h) (M.code p_sessB) h
      (fun c => (M.decl p_sessB).outside c || deviceCtx p_sessB c) (deviceCtx p_sessB) :=
  sessFam_progressesB (sessFacts_p_sessB hE) hc

end Gabbro.Core.Goal.M1.Session
