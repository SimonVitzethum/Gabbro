module

public import Core.Trusted.Proofs.K3.M1.F1.FamB5.TransferF1B
public import Core.Trusted.Proofs.K3.M1.F1.FamB4.PortableMainB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB4

/-!
  Assembly of the appended execution at a family program (assignment K3-W1e): an
  execution built by appending built events to the event list of an execution of a
  family program is again an execution of it, it extends the original, and its
  appended events contain no crash, fault or register fault. Happens-before on the
  prefix is preserved from the original, whose accesses, spawns, ends and forced
  exits the classification excludes. The `p0` original is
  `Proofs/K3/PG/AssemblyB.lean`; here a fault of the prefix (only `p_fault` has them)
  is carried over from the original execution.
  -/

/-- The indexed events of a list are pairwise increasing. -/
theorem f1_idxList_pairwise_lt {n : Nat} {l : List Ev} :
    (idxList n l).Pairwise (fun p q => p.1 < q.1) := by
  induction l generalizing n with
  | nil => exact List.Pairwise.nil
  | cons e l ih =>
    refine List.Pairwise.cons (fun p hp => ?_) ih
    obtain ⟨k, hik, -⟩ := mem_idxList.mp hp
    omega

/-- Happens-before on a prefix is preserved under appending. -/
theorem f1_hb_append {y : Execution} (hWF : y.WellFormed)
    {head lbl ch : Nat} {qlab : Nat → Nat}
    (hcls : ∀ i e, y.event i = some e → f1BEventForm head lbl ch qlab e)
    (hHoffY : y.handoff = canonicalHandoff y.event) (dom : Ctx → Nat) (tail : List Ev) :
    ∀ {i j : Nat}, i < y.size → j < y.size → Hb y i j →
      Hb (Execution.ofList (evList y ++ tail) dom none) i j := by
  intro i j hi hj hHb
  induction hHb with
  | po hpo =>
    exact Hb.po ((po_append_iff hWF tail hi hj).mpr hpo)
  | sw hsw =>
    rcases hsw with ⟨hh1, e1, a1, d1, hh2, e2, a2, d2, hiEv, -, -, -, -, -, -, -⟩ |
      hh | ⟨c, c', d, e, -, hsp, -, -, -⟩ | ⟨c, c', hEnd, -, -⟩ | ⟨-, hpre⟩ |
      ⟨hh, e, a, d, c, h2, hiEv, -, -, -, -, -, -, -⟩ | ⟨hh, e, c, h2, hiEv, -, -, -, -, -, -, -⟩ |
      ⟨hh, cg, ddg, ag, shpg, cg', h2, hiEv, -, -, -, -, -, -, -⟩ |
      ⟨hh, csh, ddsh, shpsh, csh', h2, hiEv, -, -, -, -, -, -⟩ |
      ⟨hh, e, l, hw, hjEv⟩
    · exact (f1B_not_access (hcls _ _ hiEv) rfl).elim
    · rw [hHoffY] at hh
      exact Hb.sw (Or.inr (Or.inl ((canonical_append_iff hWF tail hi hj).mpr hh)))
    · exact (f1B_not_spawn (hcls _ _ hsp) rfl).elim
    · exact (f1B_not_endCtx (hcls _ _ hEnd) rfl).elim
    · rcases hpre with ⟨c, c', hs, e, hpreJ, -⟩ | ⟨c, c', hs, c'', hpreI, -⟩
      · exact (f1B_not_preempt (hcls _ _ hpreJ) rfl).elim
      · exact (f1B_not_preempt (hcls _ _ hpreI) rfl).elim
    · exact (f1B_not_access (hcls _ _ hiEv) rfl).elim
    · exact (f1B_not_devWrite (hcls _ _ hiEv) rfl).elim
    · exact (f1B_not_grant (hcls _ _ hiEv) rfl).elim
    · exact (f1B_not_share (hcls _ _ hiEv) rfl).elim
    · apply Hb.sw
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      refine ⟨hh, e, l, ⟨(ofList_append_event hWF tail hi).trans hw.1, hw.2.1, hw.2.2.1,
        hw.2.2.2.1, ?_, ?_, ?_⟩, (ofList_append_event hWF tail hj).trans hjEv⟩
      · intro w' h' e' hw1 hw2 hev hw3
        exact hw.2.2.2.2.1 w' h' e' hw1 hw2
          ((ofList_append_event hWF tail (by omega)).symm.trans hev) hw3
      · intro k hk1 hk2 hkcr
        exact hw.2.2.2.2.2.1 k hk1 hk2
          ((ofList_append_event hWF tail (by omega)).symm.trans hkcr)
      · intro k hk1 hk2 hkcr
        exact hw.2.2.2.2.2.2 k hk1 hk2
          ((ofList_append_event hWF tail (by omega)).symm.trans hkcr)
  | trans h1 h2 ih1 ih2 =>
    refine Hb.trans (ih1 hi ?_) (ih2 ?_ hj)
    · have hbc := hWF.hbForward _ _ h2
      omega
    · have hbc := hWF.hbForward _ _ h2
      omega

/-- The assembled appended execution. -/
theorem f1_execsB_append {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) (hdurable : durableOfText p = none)
    {h : Hw} (hcpu : h.cpuFaults = false) {y : Execution}
    (hyE : M.execsB p h y) {tail : List Ev}
    (htail : ∀ e ∈ tail, f1YEvForm lbl ch qlab e) (htailnc : ∀ e ∈ tail, e ≠ .crash)
    {evs0 : List (Nat × Ev)} (hEvOf0 : y.EventsOf 0 evs0)
    (hth : Thread (Execution.ofList (evList y ++ tail) (M.initDom p) none) (M.code p) h 0
      (TCtl.init (M.code p) 0) (evs0 ++ idxList (evList y).length tail)) :
    M.execsB p h (Execution.ofList (evList y ++ tail) (M.initDom p) none) ∧
    y.Extends (Execution.ofList (evList y ++ tail) (M.initDom p) none) ∧
    (∀ i, y.size ≤ i →
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i ≠ some .crash ∧
      (∀ l v, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i ≠
        some (.fault l v)) ∧
      ∀ c' pc r v hh, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i ≠
        some (.glitch c' pc r v hh)) ∧
    (Execution.ofList (evList y ++ tail) (M.initDom p) none).size =
      y.size + tail.length := by
  have hcls : ∀ i e, y.event i = some e → f1BEventForm head lbl ch qlab e :=
    f1_b_class hInstr hentry hout hlabel hcpu hyE
  have hformsZ : ∀ e ∈ evList y ++ tail, f1BEventForm head lbl ch qlab e :=
    fun e he => (List.mem_append.mp he).elim
      (f1Bform_evList hInstr hentry hout hlabel hcpu hyE e)
      (fun hh => f1Y_to_f1B (htail e hh))
  obtain ⟨hExec, hDurY, hRecvY, -, hFaultValY, -⟩ := hyE
  obtain ⟨hWF, hDom0, -, hFaultY, hCrashY, -, hNoiseY, hWbY, hDrainY, hDevY, -, hHoffY⟩ := hExec
  set dom0 : Ctx → Nat := M.initDom p with hdom0def
  have hlen : (evList y).length = y.size := length_evList hWF
  have hsizeZ : (Execution.ofList (evList y ++ tail) (M.initDom p) none).size =
      y.size + tail.length := by
    rw [ofList_size, List.length_append, length_evList hWF]
  have hevZ : ∀ k, k < y.size →
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).event k = y.event k :=
    fun k hk => ofList_append_event hWF tail hk
  have hltOfMem : ∀ p ∈ evs0, p.1 < y.size := by
    intro p hp
    have hevp := (hEvOf0.2.1 p hp).1
    exact (hWF.domain p.1).mp (by rw [hevp]; exact Option.isSome_some)
  have hEvOfZ : (Execution.ofList (evList y ++ tail) (M.initDom p) none).EventsOf 0
      (evs0 ++ idxList (evList y).length tail) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i e hi hdisj
      by_cases hi2 : i < y.size
      · have hiy : y.event i = some e := by
          rw [← hevZ i hi2]
          exact hi
        exact List.mem_append_left _ (hEvOf0.1 i e hiy hdisj)
      · have hi' : (evList y ++ tail)[i]? = some e := hi
        have hk : tail[i - (evList y).length]? = some e := by
          rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
          exact hi'
        exact List.mem_append_right _ (mem_idxList.mpr ⟨i - (evList y).length, by omega, hk⟩)
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨hev, hcond⟩ := hEvOf0.2.1 p hp
        refine ⟨?_, hcond⟩
        rw [hevZ p.1 (hltOfMem p hp)]
        exact hev
      · obtain ⟨k, hik, hk⟩ := mem_idxList.mp hp
        have hform : f1YEvForm lbl ch qlab p.2 := htail p.2 (List.mem_of_getElem? hk)
        refine ⟨?_, ?_⟩
        · show (Execution.ofList (evList y ++ tail) dom0 none).event p.1 = some p.2
          rw [hik, ofList_event, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
          exact hk
        · rcases hform with h1 | ⟨dd, _rd, h1⟩ | ⟨cell, w, h1⟩ | ⟨m, h1, -, -⟩ | h1
          · rw [h1]
            exact Or.inl ⟨rfl, rfl⟩
          · rw [h1]
            exact Or.inl ⟨rfl, rfl⟩
          · rw [h1]
            exact Or.inl ⟨rfl, rfl⟩
          · rw [h1]
            exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr h1
    · refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · exact hEvOf0.2.2.imp_of_mem (fun {p} {q} hp hq hHb =>
          f1_hb_append hWF hcls hHoffY dom0 tail (hltOfMem p hp) (hltOfMem q hq) hHb)
      · exact f1_idxList_pairwise_lt.imp_of_mem (fun {p} {q} hp hq hlt => by
          obtain ⟨k, hik, hk⟩ := mem_idxList.mp hp
          obtain ⟨k', hik', hk'⟩ := mem_idxList.mp hq
          have hevp : (evList y ++ tail)[p.1]? = some p.2 := by
            rw [hik, List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left]
            exact hk
          have hevq : (evList y ++ tail)[q.1]? = some q.2 := by
            rw [hik', List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left]
            exact hk'
          have hformp : f1YEvForm lbl ch qlab p.2 := htail p.2 (List.mem_of_getElem? hk)
          have hformq : f1YEvForm lbl ch qlab q.2 := htail q.2 (List.mem_of_getElem? hk')
          by_cases hcrp : p.2 = .crash
          · rw [hcrp] at hevp
            exact hb_crash_left_pg hlt hevp ⟨q.2, hevq⟩
          by_cases hcrq : q.2 = .crash
          · rw [hcrq] at hevq
            exact hb_crash_right_pg hlt ⟨p.2, hevp⟩ hevq
          · obtain ⟨hctxp, hofp⟩ := f1_ctx0_of_yform_ne hformp hcrp
            obtain ⟨hctxq, hofq⟩ := f1_ctx0_of_yform_ne hformq hcrq
            exact Hb.po ⟨hlt, p.2, q.2, hevp, hevq, by rw [hctxp, hctxq], hofp, hofq⟩)
      · intro p hp q hq
        obtain ⟨k', hik', hk'⟩ := mem_idxList.mp hq
        have hlt : p.1 < q.1 := by
          have hp1 := hltOfMem p hp
          omega
        have hevp : (evList y ++ tail)[p.1]? = some p.2 := by
          have hev := (hEvOf0.2.1 p hp).1
          have h2 : (Execution.ofList (evList y ++ tail) dom0 none).event p.1 =
              some p.2 := by
            rw [hevZ p.1 (hltOfMem p hp)]
            exact hev
          exact h2
        have hevq : (evList y ++ tail)[q.1]? = some q.2 := by
          rw [hik', List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
          exact hk'
        have hformq : f1YEvForm lbl ch qlab q.2 := htail q.2 (List.mem_of_getElem? hk')
        by_cases hcrp : p.2 = .crash
        · rw [hcrp] at hevp
          exact hb_crash_left_pg hlt hevp ⟨q.2, hevq⟩
        by_cases hcrq : q.2 = .crash
        · rw [hcrq] at hevq
          exact hb_crash_right_pg hlt ⟨p.2, hevp⟩ hevq
        · obtain ⟨hctxq, hofq⟩ := f1_ctx0_of_yform_ne hformq hcrq
          have hcondp := (hEvOf0.2.1 p hp).2
          rcases hcondp with ⟨hctxp, hofp⟩ | hcrp2
          · exact Hb.po ⟨hlt, p.2, q.2, hevp, hevq, by rw [hctxp, hctxq], hofp, hofq⟩
          · exact (hcrp hcrp2).elim
  have hpre : ∀ (c : Ctx) (j : Nat) (c₀ : Ctx) (hs : List Handle) (l : List (Nat × Ev)),
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).event j =
        some (.preempt c₀ c hs) → ∀ p ∈ l, j < p.1 →
      (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ ∃ k, j < k ∧ k < p.1 ∧
        (Execution.ofList (evList y ++ tail) dom0 none).event k = some .crash := by
    intro c j c₀ hs l hj
    exact (f1B_not_preempt (hformsZ _ (List.mem_of_getElem? hj)) rfl).elim
  have hpre2 : ∀ (c : Ctx) (j : Nat) (c₀ : Ctx) (hs : List Handle) (l : List (Nat × Ev)),
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).event j =
        some (.preempt c₀ c hs) → ∀ p ∈ l, p.1 < j →
      ( ∀ q ∈ l, p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv c m) →
      (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch c cell w) ∨
        (∃ pc n cell w sc ds, p.2 = .spec c pc n cell w sc ds) ∨
        ∃ pc r v hh, p.2 = .glitch c pc r v hh :=
    fun c j c₀ hs l hj => (f1B_not_preempt (hformsZ _ (List.mem_of_getElem? hj)) rfl).elim
  have hCrashZ : ∀ i, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
        some .crash → h.crashes = true := by
    intro i hi
    have hi' : (evList y ++ tail)[i]? = some .crash := hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some .crash := by
        rw [← hevZ i hi2]
        exact hi
      exact hCrashY i hiy
    · have hk : tail[i - (evList y).length]? = some .crash := by
        rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
        exact hi'
      exact (htailnc .crash (List.mem_of_getElem? hk) rfl).elim
  have hFaultZ : ∀ i l v, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
        some (.fault l v) → h.faults = true := by
    intro i l v hi
    have hi' : (evList y ++ tail)[i]? = some (.fault l v) := hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.fault l v) := by
        rw [← hevZ i hi2]
        exact hi
      exact hFaultY i l v hiy
    · have hk : tail[i - (evList y).length]? = some (.fault l v) := by
        rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
        exact hi'
      exact (f1Y_not_fault (htail _ (List.mem_of_getElem? hk)) rfl).elim
  have hFaultValZ : ∀ i l v, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
        some (.fault l v) → v < 2 ^ 64 := by
    intro i l v hi
    have hi' : (evList y ++ tail)[i]? = some (.fault l v) := hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.fault l v) := by
        rw [← hevZ i hi2]
        exact hi
      exact hFaultValY i l v hiy
    · have hk : tail[i - (evList y).length]? = some (.fault l v) := by
        rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
        exact hi'
      exact (f1Y_not_fault (htail _ (List.mem_of_getElem? hk)) rfl).elim
  have hNoiseZ : ∀ i cell w,
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
        some (.noise cell w) → h.outsideTouches cell = true := by
    intro i cell w hi
    have hi' : (evList y ++ tail)[i]? = some (.noise cell w) := hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.noise cell w) := by
        rw [← hevZ i hi2]
        exact hi
      exact hNoiseY i cell w hiy
    · have hk : tail[i - (evList y).length]? = some (.noise cell w) := by
        rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
        exact hi'
      have hform := htail _ (List.mem_of_getElem? hk)
      rcases hform with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell', w', hcase⟩ | ⟨m, hcase, -, -⟩ |
        hcase <;>
        simp only [f1SendEv, reduceCtorEq] at hcase
  have hWbZ : ∀ i l, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
        some (.writeBack l) → h.crashes = true := by
    intro i l hi
    have hi' : (evList y ++ tail)[i]? = some (.writeBack l) := hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.writeBack l) := by
        rw [← hevZ i hi2]
        exact hi
      exact hWbY i l hiy
    · have hk : tail[i - (evList y).length]? = some (.writeBack l) := by
        rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
        exact hi'
      have hform := htail _ (List.mem_of_getElem? hk)
      rcases hform with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
        hcase <;>
        simp only [f1SendEv, reduceCtorEq] at hcase
  have hDrainZ : ∀ i l, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
      some (.drainDev l) → h.dmaCoherent = false := by
    intro i l hi
    have hi' : (evList y ++ tail)[i]? = some (.drainDev l) := hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.drainDev l) := by
        rw [← hevZ i hi2]
        exact hi
      exact hDrainY i l hiy
    · have hk : tail[i - (evList y).length]? = some (.drainDev l) := by
        rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
        exact hi'
      have hform := htail _ (List.mem_of_getElem? hk)
      rcases hform with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
        hcase <;>
        simp only [f1SendEv, reduceCtorEq] at hcase
  have hDevZ : ∀ i hh e, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
      some (.devWrite hh e) → h.dmaCoherent = false := by
    intro i hh e hi
    have hi' : (evList y ++ tail)[i]? = some (.devWrite hh e) := hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.devWrite hh e) := by
        rw [← hevZ i hi2]
        exact hi
      exact hDevY i hh e hiy
    · have hk : tail[i - (evList y).length]? = some (.devWrite hh e) := by
        rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
        exact hi'
      have hform := htail _ (List.mem_of_getElem? hk)
      rcases hform with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
        hcase <;>
        simp only [f1SendEv, reduceCtorEq] at hcase
  have hDurZ : (Execution.ofList (evList y ++ tail) (M.initDom p) none).durRegion =
      durableOfText p := hdurable.symm
  have hRecvZ : ∀ i c m,
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
        some (.recv c m) → m.label = labelOfText p m.qid ∧ m.payload < 2 ^ 64 := by
    intro i c m hi
    have hi' : (evList y ++ tail)[i]? = some (.recv c m) := hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.recv c m) := by
        rw [← hevZ i hi2]
        exact hi
      exact hRecvY i c m hiy
    · have hk : tail[i - (evList y).length]? = some (.recv c m) := by
        rw [List.getElem?_append_right (by omega : (evList y).length ≤ i)] at hi'
        exact hi'
      have hform := htail _ (List.mem_of_getElem? hk)
      rcases hform with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m', hcase, hlab, hpay⟩ |
        hcase
      · simp only [f1SendEv, reduceCtorEq] at hcase
      · simp only [reduceCtorEq] at hcase
      · simp only [reduceCtorEq] at hcase
      · simp only [Ev.recv.injEq] at hcase
        obtain ⟨rfl, rfl⟩ := hcase
        exact ⟨hlab.trans (hlabel m.qid).symm, hpay⟩
      · simp only [reduceCtorEq] at hcase
  have hExtendsZ : y.Extends (Execution.ofList (evList y ++ tail) (M.initDom p) none) := by
    refine ⟨?_, hDom0.symm, fun i hi => hevZ i hi, fun i j hi hj => ?_⟩
    · rw [hsizeZ]
      exact Nat.le_add_right _ _
    · refine ⟨po_append_iff hWF tail hi hj, ?_⟩
      show canonicalHandoff
          (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i j ↔
        y.handoff i j
      rw [hHoffY]
      exact canonical_append_iff hWF tail hi hj
  have hNoBadZ : ∀ i, y.size ≤ i →
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i ≠ some .crash ∧
      (∀ l v, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i ≠
        some (.fault l v)) ∧
      ∀ c' pc r v hh, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i ≠
        some (.glitch c' pc r v hh) := by
    intro i hi
    have htailmem : ∀ {e : Ev},
        (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i = some e →
        e ∈ tail := by
      intro e hev
      have hlt : i < (evList y ++ tail).length := by
        have hz := ofList_wellFormed_any (evs := evList y ++ tail)
          (dom := M.initDom p) (dur := none)
        have hdi := (hz.domain i).mp (by rw [hev]; exact Option.isSome_some)
        rwa [ofList_size] at hdi
      have hk : tail[i - (evList y).length]? = some e := by
        have h2 : (evList y ++ tail)[i]? = some e := hev
        rwa [List.getElem?_append_right (by rw [hlen]; exact hi)] at h2
      exact List.mem_of_getElem? hk
    refine ⟨fun hc => (htailnc _ (htailmem hc) rfl).elim, fun l v hc => ?_,
      fun c' pc r v hh hc => ?_⟩
    · exact f1Y_not_fault (htail _ (htailmem hc)) rfl
    · have hform := htail _ (htailmem hc)
      rcases hform with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
        hcase <;> simp only [f1SendEv, reduceCtorEq] at hcase
  refine ⟨⟨⟨ofList_wellFormed_any, rfl, f1B_forms_runtime hformsZ,
      hFaultZ, hCrashZ, fun _ => f1B_forms_mca hformsZ, hNoiseZ, hWbZ, hDrainZ, hDevZ, ?_, rfl⟩, hDurZ, hRecvZ,
      fun i hh e a d hi _ => (f1B_not_access (hformsZ _ (List.mem_of_getElem? hi)) rfl).elim,
      hFaultValZ,
      fun i c base size gen owner label kind purpose du ly shp hi =>
        (f1B_not_alloc (hformsZ _ (List.mem_of_getElem? hi)) rfl).elim⟩, hExtendsZ,
    hNoBadZ, hsizeZ⟩
  intro c
  by_cases hc0 : c = 0
  · subst hc0
    exact ⟨evs0 ++ idxList (evList y).length tail, hEvOfZ,
      fun _ => ⟨hth, fun hne => absurd rfl hne,
        fun j c₀ hs hj => hpre 0 j c₀ hs (evs0 ++ idxList (evList y).length tail) hj,
        fun j c₀ hs hj => hpre2 0 j c₀ hs (evs0 ++ idxList (evList y).length tail) hj⟩,
      fun ht => absurd ht (by rw [hout 0]; exact Bool.false_ne_true)⟩
  · refine ⟨crashPairs 0 (evList y ++ tail), f1B_eventsOf_ne hc0 hformsZ,
      fun _ => ⟨f1B_thread_crashPairs (pre := ([] : List Ev)) (evs := evList y ++ tail)
          hformsZ (TCtl.init (M.code p) c) c, ?_,
        fun j c₀ hs hj => hpre c j c₀ hs (crashPairs 0 (evList y ++ tail)) hj,
        fun j c₀ hs hj => hpre2 c j c₀ hs (crashPairs 0 (evList y ++ tail)) hj⟩,
      fun ht => absurd ht (by rw [hout c]; exact Bool.false_ne_true)⟩
    intro _ p hp hne
    obtain ⟨-, hpBeq⟩ := List.mem_filter.mp hp
    exact (hne (match_crash_eq_true_pg.mp hpBeq)).elim

end Gabbro.Core.Goal.M1.FamB5
