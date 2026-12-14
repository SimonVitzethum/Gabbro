module

public import Core.Trusted.Proofs.K3.M1.FamB2.DetSegB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB2

open Gabbro.Core.Ref
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Axiomatic

/-- A thread of a family program from an invariant control traces a patterned course
    in every start: by induction on the thread derivation, the send, the two ticks and
    the answers are the only course events, the touch and the transient run carry
    none, and a crash restarts the cycle from the initial control. -/
theorem patternFrom_thread {x : Execution} {C : Code} {hw : Hw} {head lbl ch : Nat}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, C.entry c = head) (hc : hw.cpuFaults = false) (hwf : x.WellFormed) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x C hw 0 t evs →
      evs.Pairwise (fun p q => Hb x p.1 q.1) →
      ∀ p, PhaseInv head lbl ch p t → ∀ n,
        PatternFrom head lbl ch (if n = 0 then p else 0) (courseSeg evs n) := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ p _ n
    exact PatternFrom.nil _
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro hpair p hp n
    obtain ⟨hinv, hphase⟩ := hp
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := hinv
    rcases howed with ⟨hown0, hpc⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩
    · obtain (⟨hpc0, rins⟩ | ⟨hpc1, rins⟩) := hInstr t.pc ins hins
      · rw [rins] at hs
        cases hs
      · subst rins
        have hctl' : (t.atJoin C.joinAt).ctl = [] := by
          simp only [TCtl.atJoin, hctl, List.filter_nil]
        cases hs with
        | jump k =>
          have hp2 : f1Phase head t = 2 := by
            simp only [f1Phase, hown0]
            rw [if_neg (by omega : ¬ t.pc = head)]
          have hpEq : p = 2 := hphase.symm.trans hp2
          subst hpEq
          refine ih hpair 2 ⟨⟨hreg, hlab, hrel, hcap, hcapLab, hmsg,
            hmsgLab, hctl', Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, rfl⟩)))⟩, ?_⟩ n
          simp only [f1Phase]
          rfl
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @emit t t' ins i e evs dm w hown hins hem hdm _ ih =>
    intro hpair p hp n
    obtain ⟨hinv, hphase⟩ := hp
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := hinv
    rcases howed with ⟨hown0, hpc⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩
    · obtain (⟨hpc0, rins⟩ | ⟨hpc1, rins⟩) := hInstr t.pc ins hins
      · subst rins
        have hctl' : (t.atJoin C.joinAt).ctl = [] := by
          simp only [TCtl.atJoin, hctl, List.filter_nil]
        have hreg0 : (t.atJoin C.joinAt).reg 0 = 0 := hreg 0
        have hlab0 : (t.atJoin C.joinAt).lab 0 = 0 := hlab 0
        have hrel0 : (t.atJoin C.joinAt).rel 0 = false := hrel 0
        have hctlLab : (t.atJoin C.joinAt).ctlLab = 0 := by
          simp only [TCtl.ctlLab, hctl', List.foldl_nil]
        have hpc1 : (t.atJoin C.joinAt).pc + 1 = head + 1 := by
          show t.pc + 1 = head + 1
          rw [hpc0]
        cases hem with
        | send q0 p0 lb ch0 rel auth ai hA =>
          have hai : ai = none := hA
          have hp0 : f1Phase head t = 0 := by
            simp only [f1Phase, hown0, hpc0, ↓reduceIte]
          have hpEq : p = 0 := hphase.symm.trans hp0
          subst hpEq
          have hcnt : crashCountBefore evs i = 0 := by
            have hlt : ∀ q ∈ evs, i < q.1 := by
              intro q hq
              exact hwf.hbForward i q.1 ((List.pairwise_cons.mp hpair).1 q hq)
            simp only [crashCountBefore, List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro q hq hqpred
            have h2 := (decide_eq_true_eq.mp hqpred).2
            have h3 := hlt q hq
            omega
          have hce : courseEv (.send 0 ⟨(t.atJoin C.joinAt).reg 0,
              joinLabel (joinLabel (joinLabel lbl ((t.atJoin C.joinAt).lab 0))
                (if false && ((t.atJoin C.joinAt).rel 0) then 0 else ((t.atJoin C.joinAt).lab 0)))
                (t.atJoin C.joinAt).ctlLab, (t.atJoin C.joinAt).reg 0⟩ ch
              (false && ((t.atJoin C.joinAt).rel 0)) ai) = some (blankSend lbl ch) := by
            rw [hai]
            simp only [courseEv_send, hreg0, hlab0, hrel0, hctlLab, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, joinLabel, Nat.or_zero, blankSend]
          rw [hai] at hce ⊢
          cases n with
          | zero =>
            have hseg : courseSeg ((i, .send 0 ⟨(t.atJoin C.joinAt).reg 0, joinLabel (joinLabel (joinLabel lbl ((t.atJoin C.joinAt).lab 0)) (if false && ((t.atJoin C.joinAt).rel 0) then 0 else ((t.atJoin C.joinAt).lab 0))) (t.atJoin C.joinAt).ctlLab, (t.atJoin C.joinAt).reg 0⟩ ch (false && ((t.atJoin C.joinAt).rel 0)) none) :: evs) 0 = blankSend lbl ch :: courseSeg evs 0 := by
              simp only [courseSeg, segPairs_cons_notcrash (a := (i, .send 0 ⟨(t.atJoin C.joinAt).reg 0, joinLabel (joinLabel (joinLabel lbl ((t.atJoin C.joinAt).lab 0)) (if false && ((t.atJoin C.joinAt).rel 0) then 0 else ((t.atJoin C.joinAt).lab 0))) (t.atJoin C.joinAt).ctlLab, (t.atJoin C.joinAt).reg 0⟩ ch (false && ((t.atJoin C.joinAt).rel 0)) none)) (by
                simp only [Ev.ctorIdx]; omega), hcnt, ↓reduceIte]
              simp only [List.filterMap_cons, hce, Option.toList_some]
            rw [hseg]
            show PatternFrom head lbl ch 0 (blankSend lbl ch :: courseSeg evs 0)
            refine PatternFrom.blank 0 _ (ih (List.Pairwise.of_cons hpair) 1 ⟨⟨hreg, hlab, hrel,
              hcap, hcapLab, hmsg, hmsgLab, hctl',
              Or.inr (Or.inl ⟨_, rfl, rfl, rfl, hpc1⟩)⟩, ?_⟩ 0)
            simp only [f1Phase, TCtl.next]
            simp only [show ¬ ((t.atJoin C.joinAt).pc + 1) = head by omega, ↓reduceIte]
            rfl
          | succ n =>
            have hseg : courseSeg ((i, .send 0 ⟨(t.atJoin C.joinAt).reg 0, joinLabel (joinLabel (joinLabel lbl ((t.atJoin C.joinAt).lab 0)) (if false && ((t.atJoin C.joinAt).rel 0) then 0 else ((t.atJoin C.joinAt).lab 0))) (t.atJoin C.joinAt).ctlLab, (t.atJoin C.joinAt).reg 0⟩ ch (false && ((t.atJoin C.joinAt).rel 0)) none) :: evs) (n + 1) = courseSeg evs (n + 1) := by
              simp only [courseSeg, segPairs_cons_notcrash (a := (i, .send 0 ⟨(t.atJoin C.joinAt).reg 0, joinLabel (joinLabel (joinLabel lbl ((t.atJoin C.joinAt).lab 0)) (if false && ((t.atJoin C.joinAt).rel 0) then 0 else ((t.atJoin C.joinAt).lab 0))) (t.atJoin C.joinAt).ctlLab, (t.atJoin C.joinAt).reg 0⟩ ch (false && ((t.atJoin C.joinAt).rel 0)) none)) (by
                simp only [Ev.ctorIdx]; omega), hcnt, ↓reduceIte]
              rw [if_neg (by omega : ¬ (0 : Nat) = n + 1)]
            rw [hseg]
            have h1 := ih (List.Pairwise.of_cons hpair) 1 ⟨⟨hreg, hlab, hrel, hcap, hcapLab,
              hmsg, hmsgLab, hctl', Or.inr (Or.inl ⟨_, rfl, rfl, rfl, hpc1⟩)⟩, ?_⟩ (n + 1)
            · simp only [show ¬ (n + 1 = 0) by omega, ↓reduceIte] at h1 ⊢
              exact h1
            · simp only [f1Phase, TCtl.next]
              simp only [show ¬ ((t.atJoin C.joinAt).pc + 1) = head by omega, ↓reduceIte]
              rfl
      · rw [rins] at hem
        cases hem
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @tick t pd i evs hown htk hu _ ih =>
    intro hpair p hp n
    obtain ⟨hinv, hphase⟩ := hp
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := hinv
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, hins, htkd, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
      ⟨qd, h0, hins, htkd4, hpc⟩ | ⟨qd, h0, -, htk0, -⟩
    · rw [h0] at hown
      cases hown
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hp1 : f1Phase head t = 1 := by
        simp only [f1Phase, h0, hpc, htkd]
        rw [if_neg (by omega : ¬ (head + 1) = head)]
        rfl
      have hpEq : p = 1 := hphase.symm.trans hp1
      subst hpEq
      have hsucc : PhaseInv head lbl ch 2 { t with owed := some { qd with ticked := true } } := by
        refine ⟨⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))⟩, ?_⟩
        show (if t.pc = head then (if true then 0 else 2) else (if true then 2 else 1)) = 2
        rw [if_neg (by omega : ¬ t.pc = head)]
        rfl
      have hcnt : crashCountBefore evs i = 0 := by
        have hlt : ∀ q ∈ evs, i < q.1 := by
          intro q hq
          exact hwf.hbForward i q.1 ((List.pairwise_cons.mp hpair).1 q hq)
        simp only [crashCountBefore, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro q hq hqpred
        have h2 := (decide_eq_true_eq.mp hqpred).2
        have h3 := hlt q hq
        omega
      cases n with
      | zero =>
        have hseg : courseSeg ((i, .tick 0 (hw.dur qd.ins qd.w qd.view) qd.ins.readsArrival) :: evs) 0 =
            blankTickS lbl ch :: courseSeg evs 0 := by
          simp only [courseSeg, segPairs_cons_notcrash (a := (i, .tick 0 (hw.dur qd.ins qd.w qd.view)
            qd.ins.readsArrival)) (by simp only [Ev.ctorIdx]; omega), hcnt, ↓reduceIte]
          simp only [List.filterMap_cons, courseEv_tick, hins, blankTickS, Option.toList_some]
        rw [hseg]
        exact PatternFrom.blank 1 _ (ih (List.Pairwise.of_cons hpair) 2 hsucc 0)
      | succ n =>
        have hseg : courseSeg ((i, .tick 0 (hw.dur qd.ins qd.w qd.view) qd.ins.readsArrival) :: evs)
            (n + 1) = courseSeg evs (n + 1) := by
          simp only [courseSeg, segPairs_cons_notcrash (a := (i, .tick 0 (hw.dur qd.ins qd.w qd.view)
            qd.ins.readsArrival)) (by simp only [Ev.ctorIdx]; omega), hcnt, ↓reduceIte]
          rw [if_neg (by omega : ¬ (0 : Nat) = n + 1)]
        rw [hseg]
        have h1 := ih (List.Pairwise.of_cons hpair) 2 hsucc (n + 1)
        simp only [show ¬ (n + 1 = 0) by omega, ↓reduceIte] at h1 ⊢
        exact h1
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hp2 : f1Phase head t = 2 := by
        simp only [f1Phase, h0, hpc, htkd4, ↓reduceIte]
        rfl
      have hpEq : p = 2 := hphase.symm.trans hp2
      subst hpEq
      have hsucc : PhaseInv head lbl ch 0 { t with owed := some { qd with ticked := true } } := by
        refine ⟨⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, hins, rfl, hpc⟩)))⟩, ?_⟩
        show (if t.pc = head then (if true then 0 else 2) else (if true then 2 else 1)) = 0
        rw [if_pos hpc]
        rfl
      have hcnt : crashCountBefore evs i = 0 := by
        have hlt : ∀ q ∈ evs, i < q.1 := by
          intro q hq
          exact hwf.hbForward i q.1 ((List.pairwise_cons.mp hpair).1 q hq)
        simp only [crashCountBefore, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro q hq hqpred
        have h2 := (decide_eq_true_eq.mp hqpred).2
        have h3 := hlt q hq
        omega
      cases n with
      | zero =>
        have hseg : courseSeg ((i, .tick 0 (hw.dur qd.ins qd.w qd.view) qd.ins.readsArrival) :: evs) 0 =
            blankTickJ head :: courseSeg evs 0 := by
          simp only [courseSeg, segPairs_cons_notcrash (a := (i, .tick 0 (hw.dur qd.ins qd.w qd.view)
            qd.ins.readsArrival)) (by simp only [Ev.ctorIdx]; omega), hcnt, ↓reduceIte]
          simp only [List.filterMap_cons, courseEv_tick, hins, blankTickJ, Option.toList_some]
        rw [hseg]
        exact PatternFrom.blank 2 _ (ih (List.Pairwise.of_cons hpair) 0 hsucc 0)
      | succ n =>
        have hseg : courseSeg ((i, .tick 0 (hw.dur qd.ins qd.w qd.view) qd.ins.readsArrival) :: evs)
            (n + 1) = courseSeg evs (n + 1) := by
          simp only [courseSeg, segPairs_cons_notcrash (a := (i, .tick 0 (hw.dur qd.ins qd.w qd.view)
            qd.ins.readsArrival)) (by simp only [Ev.ctorIdx]; omega), hcnt, ↓reduceIte]
          rw [if_neg (by omega : ¬ (0 : Nat) = n + 1)]
        rw [hseg]
        have h1 := ih (List.Pairwise.of_cons hpair) 0 hsucc (n + 1)
        simp only [show ¬ (n + 1 = 0) by omega, ↓reduceIte] at h1 ⊢
        exact h1
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
  | @touch t pd i evs hown htk _ ih =>
    intro hpair p hp n
    obtain ⟨hinv, hphase⟩ := hp
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := hinv
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, htkd3, hpc⟩ |
      ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, htkd5, hpc⟩
    · rw [h0] at hown
      cases hown
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hp2 : f1Phase head t = 2 := by
        simp only [f1Phase, h0, hpc, htkd3]
        rw [if_neg (by omega : ¬ (head + 1) = head)]
        rfl
      have hpEq : p = 2 := hphase.symm.trans hp2
      subst hpEq
      have hsucc : PhaseInv head lbl ch 2 { t with owed := none } := by
        refine ⟨⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨rfl, Or.inr hpc⟩⟩, ?_⟩
        show (if t.pc = head then 0 else 2) = 2
        rw [if_neg (by omega : ¬ t.pc = head)]
      have hseg : ∀ k, courseSeg ((i, .touch 0 qd.cell (hw.touch (x.uarchAt i qd.cell) qd.ins
          qd.touch)) :: evs) k = courseSeg evs k := by
        intro k
        cases k with
        | zero =>
          simp only [courseSeg, segPairs_cons_notcrash (a := (i, .touch 0 qd.cell
            (hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch))) (by simp only [Ev.ctorIdx]; omega)]
          rw [if_pos]
          · simp only [List.filterMap_cons, courseEv_touch, Option.toList_none, List.nil_append]
          · have hlt : ∀ q ∈ evs, i < q.1 := by
              intro q hq
              exact hwf.hbForward i q.1 ((List.pairwise_cons.mp hpair).1 q hq)
            simp only [crashCountBefore, List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro q hq hqpred
            have h2 := (decide_eq_true_eq.mp hqpred).2
            have h3 := hlt q hq
            omega
        | succ k =>
          simp only [courseSeg, segPairs_cons_notcrash (a := (i, .touch 0 qd.cell
            (hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch))) (by simp only [Ev.ctorIdx]; omega)]
          rw [if_neg]
          have hlt : ∀ q ∈ evs, i < q.1 := by
            intro q hq
            exact hwf.hbForward i q.1 ((List.pairwise_cons.mp hpair).1 q hq)
          have hcnt0 : crashCountBefore evs i = 0 := by
            simp only [crashCountBefore, List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro q hq hqpred
            have h2 := (decide_eq_true_eq.mp hqpred).2
            have h3 := hlt q hq
            omega
          rw [hcnt0]
          omega
      rw [hseg n]
      exact ih (List.Pairwise.of_cons hpair) 2 hsucc n
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hp0 : f1Phase head t = 0 := by
        simp only [f1Phase, h0, hpc, htkd5, ↓reduceIte]
      have hpEq : p = 0 := hphase.symm.trans hp0
      subst hpEq
      have hsucc : PhaseInv head lbl ch 0 { t with owed := none } := by
        refine ⟨⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨rfl, Or.inl hpc⟩⟩, ?_⟩
        show (if t.pc = head then 0 else 2) = 0
        rw [if_pos hpc]
      have hseg : ∀ k, courseSeg ((i, .touch 0 qd.cell (hw.touch (x.uarchAt i qd.cell) qd.ins
          qd.touch)) :: evs) k = courseSeg evs k := by
        intro k
        cases k with
        | zero =>
          simp only [courseSeg, segPairs_cons_notcrash (a := (i, .touch 0 qd.cell
            (hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch))) (by simp only [Ev.ctorIdx]; omega)]
          rw [if_pos]
          · simp only [List.filterMap_cons, courseEv_touch, Option.toList_none, List.nil_append]
          · have hlt : ∀ q ∈ evs, i < q.1 := by
              intro q hq
              exact hwf.hbForward i q.1 ((List.pairwise_cons.mp hpair).1 q hq)
            simp only [crashCountBefore, List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro q hq hqpred
            have h2 := (decide_eq_true_eq.mp hqpred).2
            have h3 := hlt q hq
            omega
        | succ k =>
          simp only [courseSeg, segPairs_cons_notcrash (a := (i, .touch 0 qd.cell
            (hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch))) (by simp only [Ev.ctorIdx]; omega)]
          rw [if_neg]
          have hlt : ∀ q ∈ evs, i < q.1 := by
            intro q hq
            exact hwf.hbForward i q.1 ((List.pairwise_cons.mp hpair).1 q hq)
          have hcnt0 : crashCountBefore evs i = 0 := by
            simp only [crashCountBefore, List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro q hq hqpred
            have h2 := (decide_eq_true_eq.mp hqpred).2
            have h3 := hlt q hq
            omega
          rw [hcnt0]
          omega
      rw [hseg n]
      exact ih (List.Pairwise.of_cons hpair) 0 hsucc n
  | @spec t i pc n0 w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro hpair p hp n
    have hseg : ∀ k, courseSeg ((i, .spec 0 pc n0 (hw.timingCell dm) w sc ds) :: evs) k =
        courseSeg evs k := by
      intro k
      cases k with
      | zero =>
        simp only [courseSeg, segPairs_cons_notcrash (a := (i, .spec 0 pc n0 (hw.timingCell dm) w
          sc ds)) (by simp only [Ev.ctorIdx]; omega)]
        rw [if_pos]
        · simp only [List.filterMap_cons, courseEv_spec, Option.toList_none, List.nil_append]
        · obtain ⟨hinv, -⟩ := hp
          obtain ⟨-, -, -, -, -, -, -, -, howed⟩ := hinv
          rcases howed with ⟨-, hpc⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
            ⟨qd, h0, -, -, -⟩
          · have hlt : ∀ q ∈ evs, i < q.1 := by
              intro q hq
              exact hwf.hbForward i q.1 ((List.pairwise_cons.mp hpair).1 q hq)
            simp only [crashCountBefore, List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro q hq hqpred
            have h2 := (decide_eq_true_eq.mp hqpred).2
            have h3 := hlt q hq
            omega
          · rw [h0] at hown; cases hown
          · rw [h0] at hown; cases hown
          · rw [h0] at hown; cases hown
          · rw [h0] at hown; cases hown
      | succ k =>
        simp only [courseSeg, segPairs_cons_notcrash (a := (i, .spec 0 pc n0 (hw.timingCell dm) w
          sc ds)) (by simp only [Ev.ctorIdx]; omega)]
        rw [if_neg]
        have hlt : ∀ q ∈ evs, i < q.1 := by
          intro q hq
          exact hwf.hbForward i q.1 ((List.pairwise_cons.mp hpair).1 q hq)
        have hcnt0 : crashCountBefore evs i = 0 := by
          simp only [crashCountBefore, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro q hq hqpred
          have h2 := (decide_eq_true_eq.mp hqpred).2
          have h3 := hlt q hq
          omega
        rw [hcnt0]
        omega
    rw [hseg n]
    exact ih (List.Pairwise.of_cons hpair) p hp n
  | @stop t i evs dm hown hins hdom htail =>
    intro _ _ _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc .stop hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro _ _ _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc .stop hins <;> cases heq
  | @answer t i m evs _ ih =>
    intro hpair p hp n
    have hcnt : crashCountBefore evs i = 0 := by
      have hlt : ∀ q ∈ evs, i < q.1 := by
        intro q hq
        exact hwf.hbForward i q.1 ((List.pairwise_cons.mp hpair).1 q hq)
      simp only [crashCountBefore, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq hqpred
      have h2 := (decide_eq_true_eq.mp hqpred).2
      have h3 := hlt q hq
      omega
    cases n with
    | zero =>
      have hseg : courseSeg ((i, .recv 0 m) :: evs) 0 = .recv 0 m :: courseSeg evs 0 := by
        simp only [courseSeg, segPairs_cons_notcrash (a := (i, .recv 0 m)) (by
          simp only [Ev.ctorIdx]; omega), hcnt, ↓reduceIte]
        simp only [List.filterMap_cons, courseEv_recv, Option.toList_some]
      rw [hseg]
      exact PatternFrom.recv _ _ _ _ (ih (List.Pairwise.of_cons hpair) p hp 0)
    | succ n =>
      have hseg : courseSeg ((i, .recv 0 m) :: evs) (n + 1) = courseSeg evs (n + 1) := by
        simp only [courseSeg, segPairs_cons_notcrash (a := (i, .recv 0 m)) (by
          simp only [Ev.ctorIdx]; omega), hcnt, ↓reduceIte]
        rw [if_neg (by omega : ¬ (0 : Nat) = n + 1)]
      rw [hseg]
      have h1 := ih (List.Pairwise.of_cons hpair) p hp (n + 1)
      simp only [show ¬ (n + 1 = 0) by omega, ↓reduceIte] at h1 ⊢
      exact h1
  | @crash t i evs _ ih =>
    intro hpair p hp n
    have hplt : ∀ q ∈ evs, i < q.1 := by
      intro q hq
      exact hwf.hbForward i q.1 ((List.pairwise_cons.mp hpair).1 q hq)
    have hinit : PhaseInv head lbl ch 0 (TCtl.init C 0) := by
      refine ⟨f1BInv_init hentry 0, ?_⟩
      simp only [f1Phase, TCtl.init, hentry]
    cases n with
    | zero =>
      have hseg : courseSeg ((i, Ev.crash) :: evs) 0 = [] := by
        simp only [courseSeg, segPairs_cons_crash (a := (i, Ev.crash)) rfl hplt]
        exact (segPairs_cons_crash (a := (i, Ev.crash)) rfl hplt).2
      rw [hseg]
      exact PatternFrom.nil _
    | succ n =>
      have hseg : courseSeg ((i, Ev.crash) :: evs) (n + 1) = courseSeg evs n := by
        simp only [courseSeg, (segPairs_cons_crash (a := (i, Ev.crash)) rfl hplt).1]
      rw [hseg]
      have h1 := ih (List.Pairwise.of_cons hpair) 0 hinit n
      simp only [show ¬ (n + 1 = 0) by omega, ↓reduceIte]
      by_cases hn : n = 0 <;> simp only [hn, ↓reduceIte] at h1 ⊢ <;> exact h1
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ _ _ _
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1.FamB2
