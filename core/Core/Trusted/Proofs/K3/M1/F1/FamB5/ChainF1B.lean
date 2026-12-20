module

public import Core.Trusted.Proofs.K3.M1.F1.FamB5.ProgressF1B
public import Core.Trusted.Proofs.K3.M1.F1.FamB5.AfterF1B
public import Core.Trusted.Proofs.K3.M1.F1.FamB5.PhaseF1B
public import Core.Trusted.Proofs.K3.PG.ChainB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB4

/-!
  The chain part of progress over machine B at a family program (assignment K3-W1e):
  on a fair chain, context `0` is enabled everywhere, so fairness gives its tick,
  touch and send events again and again. After the last crash and the last fault,
  five of them cannot all be ticks and touches: the remaining-length bound of
  `PhaseF1B` allows at most four before a send, so one of the five is the send,
  which is an advance of context `0`. The `p0` original is
  `Proofs/K3/PG/ChainB.lean`.
  -/

/-- A chain step adding the send is an advance of context `0`. -/
theorem f1_advances_of_chain_send {xs : Nat → Execution} {outside : Ctx → Bool}
    {lbl ch m : Nat}
    (hm : chainEvent xs m = some (f1SendEv lbl ch)) :
    (xs (m + 1)).AdvancesIn outside 0 (xs m).size := by
  refine ⟨f1SendEv lbl ch, hm, rfl, rfl, ?_⟩
  intro d hh hcase
  rcases hcase with ⟨a, shp, hg⟩ | ⟨shp, hg⟩ <;> simp only [f1SendEv, reduceCtorEq] at hg

/-- A fair event of context `0` at a family program that is not the send is its tick
    or its touch. -/
theorem f1_fair_event_tt {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {y : Execution} (hyE : M.execsB p h y) {i : Nat} {e : Ev}
    (hi : y.event i = some e) (hnotsend : e ≠ f1SendEv lbl ch)
    (hfair : e.acts = true ∨ ∃ cell w, e = .touch 0 cell w) :
    (∃ d rd, e = .tick 0 d rd) ∨ (∃ cell w, e = .touch 0 cell w) := by
  have hform := f1_b_class hInstr hentry hout hlabel hcpu hyE i e hi
  rcases hform with rfl | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · exact (hnotsend rfl).elim
  · exact Or.inl ⟨dd, _rd, rfl⟩
  · exact Or.inr ⟨cell, w, rfl⟩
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
  · rcases hfair with hact | ⟨cell, w, hh⟩
    · have hfalse : (Ev.drainDev l).acts = false := rfl
      rw [hact] at hfalse
      cases hfalse
    · cases hh

/-- The chain part of progress over B at a family program, in the form of the second
    conjunct of `ProgressesB`. -/
theorem f1_progressesB_chain {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) (hdom0 : (M.initDom p) 0 = 0)
    (hdurable : durableOfText p = none) {h : Hw} (hcpu : h.cpuFaults = false) :
    ∀ xs, ChainB (M.execsB p h) xs → FairChainB (M.execsB p h) xs →
      (∃ N, ∀ m, N ≤ m → (∀ l v, chainEvent xs m ≠ some (.fault l v)) ∧
        (∀ c pc r v hh, chainEvent xs m ≠ some (.glitch c pc r v hh)) ∧
        chainEvent xs m ≠ some .crash) →
      ∀ n c, ((M.decl p).outside c || deviceCtx p c) = false →
        (xs n).StartedThisStart c → (xs n).NotEnded c →
        ∃ m, n ≤ m ∧ ((xs (m + 1)).AdvancesIn
          (fun d => ((M.decl p).outside d || deviceCtx p d) && !(deviceCtx p d))
          c (xs m).size ∨ (xs m).WaitingB (M.code p) h (deviceCtx p) c ∨
          ¬ (xs m).NotEnded c ∨ ∃ t, n ≤ t ∧ t ≤ m ∧ chainEvent xs t = some .crash) := by
  intro xs hchain hfair hfin n c _ hstarted _
  rcases hstarted with rfl | ⟨i, c0, d, hi, -⟩
  · obtain ⟨Nfin, -⟩ := hfin
    set a := max n Nfin with haDef
    have ha_n : n ≤ a := le_max_left n Nfin
    have hEnabledAll : ∀ n', ∃ m, n' ≤ m ∧ EnabledB (M.execsB p h) (xs m) 0 :=
      fun n' => ⟨n', Nat.le_refl _,
        f1_enabledB hInstrF hInstr hentry hout hlabel hdom0 hdurable hcpu (xs n') (hchain n').1⟩
    have hFairApp := hfair.1 0 hEnabledAll
    obtain ⟨t1, e1, ht1, hev1, -, hact1⟩ := hFairApp a
    obtain ⟨t2, e2, ht2, hev2, -, hact2⟩ := hFairApp (t1 + 1)
    obtain ⟨t3, e3, ht3, hev3, -, hact3⟩ := hFairApp (t2 + 1)
    obtain ⟨t4, e4, ht4, hev4, -, hact4⟩ := hFairApp (t3 + 1)
    obtain ⟨t5, e5, ht5, hev5, -, hact5⟩ := hFairApp (t4 + 1)
    by_cases hSendEx : ∃ m, a ≤ m ∧ chainEvent xs m = some (f1SendEv lbl ch)
    · obtain ⟨m, hm, hmEv⟩ := hSendEx
      exact ⟨m, le_trans ha_n hm, Or.inl (f1_advances_of_chain_send hmEv)⟩
    · have hneSend : ∀ m, a ≤ m → chainEvent xs m ≠ some (f1SendEv lbl ch) :=
        fun m hm hme => hSendEx ⟨m, hm, hme⟩
      have ht1a : a ≤ t1 := ht1
      have ht2a : a ≤ t2 := by omega
      have ht3a : a ≤ t3 := by omega
      have ht4a : a ≤ t4 := by omega
      have ht5a : a ≤ t5 := by omega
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
      have hne1 : e1 ≠ f1SendEv lbl ch := fun heq => hneSend t1 ht1a (by rw [hev1, heq])
      have hne2 : e2 ≠ f1SendEv lbl ch := fun heq => hneSend t2 ht2a (by rw [hev2, heq])
      have hne3 : e3 ≠ f1SendEv lbl ch := fun heq => hneSend t3 ht3a (by rw [hev3, heq])
      have hne4 : e4 ≠ f1SendEv lbl ch := fun heq => hneSend t4 ht4a (by rw [hev4, heq])
      have hne5 : e5 ≠ f1SendEv lbl ch := fun heq => hneSend t5 ht5a (by rw [hev5, heq])
      have hform1 := f1_fair_event_tt hInstr hentry hout hlabel hcpu (hchain (t1 + 1)).1 hev1 hne1 hact1
      have hform2 := f1_fair_event_tt hInstr hentry hout hlabel hcpu (hchain (t2 + 1)).1 hev2 hne2 hact2
      have hform3 := f1_fair_event_tt hInstr hentry hout hlabel hcpu (hchain (t3 + 1)).1 hev3 hne3 hact3
      have hform4 := f1_fair_event_tt hInstr hentry hout hlabel hcpu (hchain (t4 + 1)).1 hev4 hne4 hact4
      have hform5 := f1_fair_event_tt hInstr hentry hout hlabel hcpu (hchain (t5 + 1)).1 hev5 hne5 hact5
      have htt1 : isTTB e1 = true := by
        rcases hform1 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ <;> rfl
      have htt2 : isTTB e2 = true := by
        rcases hform2 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ <;> rfl
      have htt3 : isTTB e3 = true := by
        rcases hform3 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ <;> rfl
      have htt4 : isTTB e4 = true := by
        rcases hform4 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ <;> rfl
      have htt5 : isTTB e5 = true := by
        rcases hform5 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ <;> rfl
      have hctxof1 : e1.ctx = 0 ∧ e1.ofHw = false := by
        rcases hform1 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact ⟨rfl, rfl⟩
      have hctxof2 : e2.ctx = 0 ∧ e2.ofHw = false := by
        rcases hform2 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact ⟨rfl, rfl⟩
      have hctxof3 : e3.ctx = 0 ∧ e3.ofHw = false := by
        rcases hform3 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact ⟨rfl, rfl⟩
      have hctxof4 : e4.ctx = 0 ∧ e4.ofHw = false := by
        rcases hform4 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact ⟨rfl, rfl⟩
      have hctxof5 : e5.ctx = 0 ∧ e5.ofHw = false := by
        rcases hform5 with ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact ⟨rfl, rfl⟩
      have hyE := (hchain (t5 + 1)).1
      have hctxs := hyE.1.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨evs0, hEvOf0, hres0⟩ := hctxs 0
      have hth0 : Thread (xs (t5 + 1)) (M.code p) h 0 (TCtl.init (M.code p) 0) evs0 :=
        (hres0.1 (hout 0)).1
      have hpair0 : evs0.Pairwise (fun p q => p.1 < q.1) :=
        eventsOf_pairwise_lt hyE.1.1 hEvOf0
      obtain ⟨u, eh, hBu, hThU, hchar, hpairEh⟩ :=
        f1_afterCtl_exists hInstr hentry hcpu
          (f1_domainAt_zero hInstr hentry hout hlabel hdom0 hcpu hyE) (xs a).size hth0
          (f1BInv_init hentry 0) hpair0
      have hyEv1 : (xs (t5 + 1)).event (xs t1).size = some e1 := by
        rw [chain_event_in_final_pg hchain (show t1 < t5 + 1 by omega)]
        exact hev1
      have hyEv2 : (xs (t5 + 1)).event (xs t2).size = some e2 := by
        rw [chain_event_in_final_pg hchain (show t2 < t5 + 1 by omega)]
        exact hev2
      have hyEv3 : (xs (t5 + 1)).event (xs t3).size = some e3 := by
        rw [chain_event_in_final_pg hchain (show t3 < t5 + 1 by omega)]
        exact hev3
      have hyEv4 : (xs (t5 + 1)).event (xs t4).size = some e4 := by
        rw [chain_event_in_final_pg hchain (show t4 < t5 + 1 by omega)]
        exact hev4
      have hyEv5 : (xs (t5 + 1)).event (xs t5).size = some e5 := by
        rw [chain_event_in_final_pg hchain (show t5 < t5 + 1 by omega)]
        exact hev5
      have hmemEv : ∀ {tk : Nat} {ek : Ev}, (xs (t5 + 1)).event (xs tk).size = some ek →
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
      have hNoSendEh : ∀ p ∈ eh, p.2 ≠ f1SendEv lbl ch := by
        intro p hp hsend
        obtain ⟨hpEv, hpGe⟩ := (hchar p).mp hp
        have hyEvP : (xs (t5 + 1)).event p.1 = some p.2 := (hEvOf0.2.1 p hpEv).1
        have hltSize : p.1 < (xs (t5 + 1)).size := by
          have hWF := hyE.1.1
          exact (hWF.domain p.1).mp (by rw [hyEvP]; exact Option.isSome_some)
        have hmSize : (xs (a + (p.1 - (xs a).size))).size = p.1 := by
          rw [hsize (Nat.le_add_right a (p.1 - (xs a).size))]
          omega
        have hmLt : a + (p.1 - (xs a).size) < t5 + 1 := by
          have hsizeM := hsize (Nat.le_add_right a (p.1 - (xs a).size))
          have hsizeTop := hsize (show a ≤ t5 + 1 by omega)
          omega
        have hEvM := chain_event_in_final_pg hchain hmLt
        rw [hmSize] at hEvM
        exact hneSend _ (Nat.le_add_right a _) (by rw [← hEvM, hyEvP, hsend])
      have hSpair : [((xs t1).size, e1), ((xs t2).size, e2), ((xs t3).size, e3),
          ((xs t4).size, e4), ((xs t5).size, e5)].Pairwise (fun p q => p.1 < q.1) := by
        refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_
          (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
          (List.Pairwise.cons ?_ List.Pairwise.nil))))
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | rfl | rfl | hq
          · show (xs t1).size < (xs t2).size; omega
          · show (xs t1).size < (xs t3).size; omega
          · show (xs t1).size < (xs t4).size; omega
          · show (xs t1).size < (xs t5).size; omega
          · cases hq
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | rfl | hq
          · show (xs t2).size < (xs t3).size; omega
          · show (xs t2).size < (xs t4).size; omega
          · show (xs t2).size < (xs t5).size; omega
          · cases hq
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | hq
          · show (xs t3).size < (xs t4).size; omega
          · show (xs t3).size < (xs t5).size; omega
          · cases hq
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · show (xs t4).size < (xs t5).size; omega
          · cases hq
        · intro q hq
          cases hq
      have hmemS : ∀ p ∈ [((xs t1).size, e1), ((xs t2).size, e2), ((xs t3).size, e3),
          ((xs t4).size, e4), ((xs t5).size, e5)], p ∈ eh := by
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | hp
        · exact hpk1
        · exact hpk2
        · exact hpk3
        · exact hpk4
        · exact hpk5
        · cases hp
      have httS : ∀ p ∈ [((xs t1).size, e1), ((xs t2).size, e2), ((xs t3).size, e3),
          ((xs t4).size, e4), ((xs t5).size, e5)], isTTB p.2 = true := by
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | hp
        · exact htt1
        · exact htt2
        · exact htt3
        · exact htt4
        · exact htt5
        · cases hp
      have hge5 := filter_length_ge_of_pairwise hpairEh hSpair hmemS httS
      have hlen5 : ([((xs t1).size, e1), ((xs t2).size, e2), ((xs t3).size, e3),
          ((xs t4).size, e4), ((xs t5).size, e5)] : List (Nat × Ev)).length = 5 := rfl
      rw [hlen5] at hge5
      have hle := f1_ttCount_add_one_le hInstr hentry hcpu
        (f1_domainAt_zero hInstr hentry hout hlabel hdom0 hcpu hyE) hThU hBu hNoSendEh
      have hremle := (f1RemB_bounds hBu).2
      exact False.elim (by omega)
  · exact (f1B_not_spawn (f1_b_class hInstr hentry hout hlabel hcpu (hchain n).1 i (.spawn c0 c d) hi) rfl).elim

/-- Progress over machine B at a family program, in the exact form of the
    `ProgressesB` conjunct of the goal statement: the finite part and the chain part. -/
theorem f1_progressesB {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) (hdom0 : (M.initDom p) 0 = 0)
    (hdurable : durableOfText p = none) {h : Hw} (hcpu : h.cpuFaults = false) :
    ProgressesB (M.execsB p h) (M.code p) h
      (fun c => ((M.decl p).outside c || deviceCtx p c)) (deviceCtx p) :=
  ⟨f1_progressesB_finite hInstrF hInstr hentry hout hlabel hdom0 hdurable hcpu,
    f1_progressesB_chain hInstrF hInstr hentry hout hlabel hdom0 hdurable hcpu⟩

end Gabbro.Core.Goal.M1.FamB5
