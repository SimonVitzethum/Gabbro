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

/-- A fair chain event at or after `a` that is neither the send nor the ask
    (when no advance exists from `a` on). -/
theorem sess_event_ne_of_chain {xs : Nat → Execution} {a tk : Nat} {ek : Ev}
    (hneAdv : ∀ m, a ≤ m → ¬((∃ v, chainEvent xs m =
        some (.send 0 ⟨0, 0, v⟩ 0 false none)) ∨ chainEvent xs m = some (.ask 0 0)))
    (htka : a ≤ tk) (hevk : chainEvent xs tk = some ek) :
    (∀ v, ek ≠ .send 0 ⟨0, 0, v⟩ 0 false none) ∧ ek ≠ .ask 0 0 :=
  ⟨fun v hv => hneAdv tk htka (Or.inl ⟨v, by rw [hevk, hv]⟩),
    fun hv => hneAdv tk htka (Or.inr (by rw [hevk, hv]))⟩

/-- A fair event that is neither the send nor the ask is a tick or a touch of
    context `0`. -/
theorem sess_tt_ctx_of_fair {ek : Ev}
    (hne : (∀ v, ek ≠ .send 0 ⟨0, 0, v⟩ 0 false none) ∧ ek ≠ .ask 0 0)
    (hform : (∃ v, ek = .send 0 ⟨0, 0, v⟩ 0 false none ∧ v < 2 ^ 64) ∨ ek = .ask 0 0 ∨
      (∃ d rd, ek = .tick 0 d rd) ∨ (∃ cell w, ek = .touch 0 cell w)) :
    isTTB ek = true ∧ ek.ctx = 0 ∧ ek.ofHw = false := by
  rcases hform with ⟨v, heq, -⟩ | heq | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩
  · exact (hne.1 v heq).elim
  · exact (hne.2 heq).elim
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- The chain part of progress over B at a session text, in the form of the
    second conjunct of `ProgressesB`. -/
theorem sess_progressesB_chain {M : CodeModel} {txt : String} {base : Nat} (F : SessFacts M txt base)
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
          rcases hcase with ⟨a2, shp, hg⟩ | ⟨shp, hg⟩ <;> cases hg⟩
      · exact ⟨.ask 0 0, hmEv, rfl, rfl, fun d _ hcase => by
          rcases hcase with ⟨a2, shp, hg⟩ | ⟨shp, hg⟩ <;> cases hg⟩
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
      have hlt12 : t1 < t2 := Nat.lt_of_succ_le ht2
      have hlt23 : t2 < t3 := Nat.lt_of_succ_le ht3
      have hlt34 : t3 < t4 := Nat.lt_of_succ_le ht4
      have hlt45 : t4 < t5 := Nat.lt_of_succ_le ht5
      have hlt56 : t5 < t6 := Nat.lt_of_succ_le ht6
      have hlt67 : t6 < t7 := Nat.lt_of_succ_le ht7
      have hlt78 : t7 < t8 := Nat.lt_of_succ_le ht8
      have hlt89 : t8 < t9 := Nat.lt_of_succ_le ht9
      have hlt19 : t1 < t9 := Nat.lt_of_succ_le (le_trans ht2 (le_trans (Nat.le_of_succ_le ht3)
        (le_trans (Nat.le_of_succ_le ht4) (le_trans (Nat.le_of_succ_le ht5)
        (le_trans (Nat.le_of_succ_le ht6) (le_trans (Nat.le_of_succ_le ht7)
        (le_trans (Nat.le_of_succ_le ht8) (Nat.le_of_succ_le ht9))))))))
      have ha9 : a ≤ t9 + 1 := Nat.le_succ_of_le (le_trans ht1a hlt19.le)
      have hlt1 : t1 < t9 + 1 := Nat.lt_succ_of_le hlt19.le
      have hlt2 : t2 < t9 + 1 := Nat.lt_succ_of_le (le_trans (Nat.le_of_succ_le ht3)
        (le_trans (Nat.le_of_succ_le ht4) (le_trans (Nat.le_of_succ_le ht5)
        (le_trans (Nat.le_of_succ_le ht6) (le_trans (Nat.le_of_succ_le ht7)
        (le_trans (Nat.le_of_succ_le ht8) (Nat.le_of_succ_le ht9)))))))
      have hlt3 : t3 < t9 + 1 := Nat.lt_succ_of_le (le_trans (Nat.le_of_succ_le ht4)
        (le_trans (Nat.le_of_succ_le ht5) (le_trans (Nat.le_of_succ_le ht6)
        (le_trans (Nat.le_of_succ_le ht7) (le_trans (Nat.le_of_succ_le ht8)
        (Nat.le_of_succ_le ht9))))))
      have hlt4 : t4 < t9 + 1 := Nat.lt_succ_of_le (le_trans (Nat.le_of_succ_le ht5)
        (le_trans (Nat.le_of_succ_le ht6) (le_trans (Nat.le_of_succ_le ht7)
        (le_trans (Nat.le_of_succ_le ht8) (Nat.le_of_succ_le ht9)))))
      have hlt5 : t5 < t9 + 1 := Nat.lt_succ_of_le (le_trans (Nat.le_of_succ_le ht6)
        (le_trans (Nat.le_of_succ_le ht7) (le_trans (Nat.le_of_succ_le ht8)
        (Nat.le_of_succ_le ht9))))
      have hlt6 : t6 < t9 + 1 := Nat.lt_succ_of_le (le_trans (Nat.le_of_succ_le ht7)
        (le_trans (Nat.le_of_succ_le ht8) (Nat.le_of_succ_le ht9)))
      have hlt7 : t7 < t9 + 1 := Nat.lt_succ_of_le (le_trans (Nat.le_of_succ_le ht8)
        (Nat.le_of_succ_le ht9))
      have hlt8 : t8 < t9 + 1 := Nat.lt_succ_of_le (Nat.le_of_succ_le ht9)
      have hlt9 : t9 < t9 + 1 := Nat.lt_succ_self t9
      have hsize : ∀ {m}, a ≤ m → (xs m).size = (xs a).size + (m - a) := by
        intro m hm
        have hsz := chain_size_add_pg hchain a (m - a)
        have heq : a + (m - a) = m := by omega
        rw [heq] at hsz
        exact hsz
      have hsub : ∀ {i j : Nat}, a ≤ i → i < j → i - a < j - a := by
        intro i j hi hij
        omega
      have hszlt : ∀ {i j : Nat}, a ≤ i → i < j → (xs i).size < (xs j).size := by
        intro i j hi hij
        rw [hsize hi, hsize (le_trans hi hij.le)]
        exact Nat.add_lt_add_left (hsub hi hij) _
      have hszle : ∀ {i j : Nat}, a ≤ i → i ≤ j → (xs i).size ≤ (xs j).size := by
        intro i j hi hij
        rw [hsize hi, hsize (le_trans hi hij)]
        exact Nat.add_le_add_left (Nat.sub_le_sub_right hij a) _
      have hs1 := hsize ht1a
      have hs2 := hsize ht2a
      have hs3 := hsize ht3a
      have hs4 := hsize ht4a
      have hs5 := hsize ht5a
      have hs6 := hsize ht6a
      have hs7 := hsize ht7a
      have hs8 := hsize ht8a
      have hs9 := hsize ht9a
      have hne1 := sess_event_ne_of_chain hneAdv ht1a hev1
      have hne2 := sess_event_ne_of_chain hneAdv ht2a hev2
      have hne3 := sess_event_ne_of_chain hneAdv ht3a hev3
      have hne4 := sess_event_ne_of_chain hneAdv ht4a hev4
      have hne5 := sess_event_ne_of_chain hneAdv ht5a hev5
      have hne6 := sess_event_ne_of_chain hneAdv ht6a hev6
      have hne7 := sess_event_ne_of_chain hneAdv ht7a hev7
      have hne8 := sess_event_ne_of_chain hneAdv ht8a hev8
      have hne9 := sess_event_ne_of_chain hneAdv ht9a hev9
      have hform1 := sess_fair_event_form F hc (hchain (t1 + 1)).1 hev1 hact1
      have hform2 := sess_fair_event_form F hc (hchain (t2 + 1)).1 hev2 hact2
      have hform3 := sess_fair_event_form F hc (hchain (t3 + 1)).1 hev3 hact3
      have hform4 := sess_fair_event_form F hc (hchain (t4 + 1)).1 hev4 hact4
      have hform5 := sess_fair_event_form F hc (hchain (t5 + 1)).1 hev5 hact5
      have hform6 := sess_fair_event_form F hc (hchain (t6 + 1)).1 hev6 hact6
      have hform7 := sess_fair_event_form F hc (hchain (t7 + 1)).1 hev7 hact7
      have hform8 := sess_fair_event_form F hc (hchain (t8 + 1)).1 hev8 hact8
      have hform9 := sess_fair_event_form F hc (hchain (t9 + 1)).1 hev9 hact9
      obtain ⟨htt1, hctxof1⟩ := sess_tt_ctx_of_fair hne1 hform1
      obtain ⟨htt2, hctxof2⟩ := sess_tt_ctx_of_fair hne2 hform2
      obtain ⟨htt3, hctxof3⟩ := sess_tt_ctx_of_fair hne3 hform3
      obtain ⟨htt4, hctxof4⟩ := sess_tt_ctx_of_fair hne4 hform4
      obtain ⟨htt5, hctxof5⟩ := sess_tt_ctx_of_fair hne5 hform5
      obtain ⟨htt6, hctxof6⟩ := sess_tt_ctx_of_fair hne6 hform6
      obtain ⟨htt7, hctxof7⟩ := sess_tt_ctx_of_fair hne7 hform7
      obtain ⟨htt8, hctxof8⟩ := sess_tt_ctx_of_fair hne8 hform8
      obtain ⟨htt9, hctxof9⟩ := sess_tt_ctx_of_fair hne9 hform9
      have hyE := (hchain (t9 + 1)).1
      have hctxs := hyE.1.2.2.2.2.2.2.2.2.2.2.1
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
        rw [chain_event_in_final_pg hchain hlt1]
        exact hev1
      have hyEv2 : (xs (t9 + 1)).event (xs t2).size = some e2 := by
        rw [chain_event_in_final_pg hchain hlt2]
        exact hev2
      have hyEv3 : (xs (t9 + 1)).event (xs t3).size = some e3 := by
        rw [chain_event_in_final_pg hchain hlt3]
        exact hev3
      have hyEv4 : (xs (t9 + 1)).event (xs t4).size = some e4 := by
        rw [chain_event_in_final_pg hchain hlt4]
        exact hev4
      have hyEv5 : (xs (t9 + 1)).event (xs t5).size = some e5 := by
        rw [chain_event_in_final_pg hchain hlt5]
        exact hev5
      have hyEv6 : (xs (t9 + 1)).event (xs t6).size = some e6 := by
        rw [chain_event_in_final_pg hchain hlt6]
        exact hev6
      have hyEv7 : (xs (t9 + 1)).event (xs t7).size = some e7 := by
        rw [chain_event_in_final_pg hchain hlt7]
        exact hev7
      have hyEv8 : (xs (t9 + 1)).event (xs t8).size = some e8 := by
        rw [chain_event_in_final_pg hchain hlt8]
        exact hev8
      have hyEv9 : (xs (t9 + 1)).event (xs t9).size = some e9 := by
        rw [chain_event_in_final_pg hchain hlt9]
        exact hev9
      have hmemEv : ∀ {tk : Nat} {ek : Ev}, (xs (t9 + 1)).event (xs tk).size = some ek →
          ek.ctx = 0 → ek.ofHw = false → ((xs tk).size, ek) ∈ evs0 :=
        fun hev hctx hof => hEvOf0.1 _ _ hev (Or.inl ⟨hctx, hof⟩)
      have hpGe1 : (xs a).size ≤ ((xs t1).size, e1).1 := by
        show (xs a).size ≤ (xs t1).size
        rw [hs1]
        exact Nat.le_add_right _ _
      have hpGe2 : (xs a).size ≤ ((xs t2).size, e2).1 := by
        show (xs a).size ≤ (xs t2).size
        rw [hs2]
        exact Nat.le_add_right _ _
      have hpGe3 : (xs a).size ≤ ((xs t3).size, e3).1 := by
        show (xs a).size ≤ (xs t3).size
        rw [hs3]
        exact Nat.le_add_right _ _
      have hpGe4 : (xs a).size ≤ ((xs t4).size, e4).1 := by
        show (xs a).size ≤ (xs t4).size
        rw [hs4]
        exact Nat.le_add_right _ _
      have hpGe5 : (xs a).size ≤ ((xs t5).size, e5).1 := by
        show (xs a).size ≤ (xs t5).size
        rw [hs5]
        exact Nat.le_add_right _ _
      have hpGe6 : (xs a).size ≤ ((xs t6).size, e6).1 := by
        show (xs a).size ≤ (xs t6).size
        rw [hs6]
        exact Nat.le_add_right _ _
      have hpGe7 : (xs a).size ≤ ((xs t7).size, e7).1 := by
        show (xs a).size ≤ (xs t7).size
        rw [hs7]
        exact Nat.le_add_right _ _
      have hpGe8 : (xs a).size ≤ ((xs t8).size, e8).1 := by
        show (xs a).size ≤ (xs t8).size
        rw [hs8]
        exact Nat.le_add_right _ _
      have hpGe9 : (xs a).size ≤ ((xs t9).size, e9).1 := by
        show (xs a).size ≤ (xs t9).size
        rw [hs9]
        exact Nat.le_add_right _ _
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
          by_contra hcon
          push_neg at hcon
          exact (not_le_of_gt hltSize) (le_trans (hszle ha9 hcon) hmSize.le)
        have hEvM := chain_event_in_final_pg hchain hmLt
        rw [hmSize] at hEvM
        refine ⟨fun v hsend => hneAdv (a + (p.1 - (xs a).size)) (Nat.le_add_right a _) (Or.inl ⟨v, ?_⟩),
          fun hcrash => (hfinN (a + (p.1 - (xs a).size)) (le_trans haN (Nat.le_add_right a _))).2.2 ?_⟩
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
          · exact hszlt ht1a (Nat.lt_of_succ_le ht2)
          · exact hszlt ht1a (lt_trans hlt12 (hlt23))
          · exact hszlt ht1a (lt_trans hlt12 (lt_trans hlt23 (hlt34)))
          · exact hszlt ht1a (lt_trans hlt12 (lt_trans hlt23 (lt_trans hlt34 (hlt45))))
          · exact hszlt ht1a (lt_trans hlt12 (lt_trans hlt23 (lt_trans hlt34 (lt_trans hlt45 (hlt56)))))
          · exact hszlt ht1a
              (lt_trans hlt12 (lt_trans hlt23 (lt_trans hlt34 (lt_trans hlt45 (lt_trans hlt56 (hlt67))))))
          · exact hszlt ht1a
              (lt_trans hlt12 (lt_trans hlt23 (lt_trans hlt34
                (lt_trans hlt45 (lt_trans hlt56 (lt_trans hlt67 (hlt78)))))))
          · exact hszlt ht1a
              (lt_trans hlt12 (lt_trans hlt23 (lt_trans hlt34
                (lt_trans hlt45 (lt_trans hlt56 (lt_trans hlt67 (lt_trans hlt78 (hlt89))))))))
          · cases hq
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hq
          · exact hszlt ht2a (Nat.lt_of_succ_le ht3)
          · exact hszlt ht2a (lt_trans hlt23 (hlt34))
          · exact hszlt ht2a (lt_trans hlt23 (lt_trans hlt34 (hlt45)))
          · exact hszlt ht2a (lt_trans hlt23 (lt_trans hlt34 (lt_trans hlt45 (hlt56))))
          · exact hszlt ht2a (lt_trans hlt23 (lt_trans hlt34 (lt_trans hlt45 (lt_trans hlt56 (hlt67)))))
          · exact hszlt ht2a
              (lt_trans hlt23 (lt_trans hlt34 (lt_trans hlt45 (lt_trans hlt56 (lt_trans hlt67 (hlt78))))))
          · exact hszlt ht2a
              (lt_trans hlt23 (lt_trans hlt34 (lt_trans hlt45
                (lt_trans hlt56 (lt_trans hlt67 (lt_trans hlt78 (hlt89)))))))
          · cases hq
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | hq
          · exact hszlt ht3a (Nat.lt_of_succ_le ht4)
          · exact hszlt ht3a (lt_trans hlt34 (hlt45))
          · exact hszlt ht3a (lt_trans hlt34 (lt_trans hlt45 (hlt56)))
          · exact hszlt ht3a (lt_trans hlt34 (lt_trans hlt45 (lt_trans hlt56 (hlt67))))
          · exact hszlt ht3a (lt_trans hlt34 (lt_trans hlt45 (lt_trans hlt56 (lt_trans hlt67 (hlt78)))))
          · exact hszlt ht3a
              (lt_trans hlt34 (lt_trans hlt45 (lt_trans hlt56 (lt_trans hlt67 (lt_trans hlt78 (hlt89))))))
          · cases hq
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | hq
          · exact hszlt ht4a (Nat.lt_of_succ_le ht5)
          · exact hszlt ht4a (lt_trans hlt45 (hlt56))
          · exact hszlt ht4a (lt_trans hlt45 (lt_trans hlt56 (hlt67)))
          · exact hszlt ht4a (lt_trans hlt45 (lt_trans hlt56 (lt_trans hlt67 (hlt78))))
          · exact hszlt ht4a (lt_trans hlt45 (lt_trans hlt56 (lt_trans hlt67 (lt_trans hlt78 (hlt89)))))
          · cases hq
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | rfl | rfl | hq
          · exact hszlt ht5a (Nat.lt_of_succ_le ht6)
          · exact hszlt ht5a (lt_trans hlt56 (hlt67))
          · exact hszlt ht5a (lt_trans hlt56 (lt_trans hlt67 (hlt78)))
          · exact hszlt ht5a (lt_trans hlt56 (lt_trans hlt67 (lt_trans hlt78 (hlt89))))
          · cases hq
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | rfl | hq
          · exact hszlt ht6a (Nat.lt_of_succ_le ht7)
          · exact hszlt ht6a (lt_trans hlt67 (hlt78))
          · exact hszlt ht6a (lt_trans hlt67 (lt_trans hlt78 (hlt89)))
          · cases hq
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | hq
          · exact hszlt ht7a (Nat.lt_of_succ_le ht8)
          · exact hszlt ht7a (lt_trans hlt78 (hlt89))
          · cases hq
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact hszlt ht8a (Nat.lt_of_succ_le ht9)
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
      exact (Nat.not_succ_le_self _ (le_trans (le_trans hle hremle) hge9)).elim
  · have hform := sess_b_class F hc (hchain n).1 i (.spawn c0 c d) hi
    rcases hform with hcase | ⟨v, hcase, -⟩ | ⟨d2, rd, hcase⟩ | ⟨cell, w, hcase⟩ |
      ⟨m, hcase, -, -⟩ | hcase | ⟨pc, n2, cell, w, sc, ds, hcase, -⟩ |
      ⟨l, v2, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;> cases hcase

end Gabbro.Core.Goal.M1.Session
