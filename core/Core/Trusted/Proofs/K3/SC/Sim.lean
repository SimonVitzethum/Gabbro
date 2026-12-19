module

public import Core.Trusted.Proofs.K3.SC.Steps
public import Core.Trusted.Proofs.K3.B.RunsB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The filtered surviving thread of no steps is empty. -/
theorem aScEvs_nil {c : Ctx} : aScEvs [] c = [] := rfl

/-!
  The SC leg for `p0` (assignment K3-SC): every execution of `p0` in machine B is replayed in
  machine A. The replay follows the thread derivation of context `0`: a send or a jump of B is
  an acting step of A (its tick and touch ride along in the act, and the tick does not read, so
  the filtered threads agree), an answer of B is an environment receive of A after the act it
  may have interrupted, a crash of B is an environment crash of A, and the tick, touch and
  transient run of B need no step of A. Every other context of B does nothing but crash, and
  those are the same crashes.
-/

/-- The replay over machine A of a thread of `p0` in machine B: from an invariant state of A
    standing at the same address as the B control, the events of the thread are replayed by
    steps of A whose emitted steps are allowed and whose filtered surviving thread, with
    non-reading ticks dropped, is the filtered surviving thread of the B events. -/
theorem sim_thread_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {x : Execution} :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M0.code p0) h 0 t evs → BInv t →
      (∀ p ∈ evs, (∀ m, p.2 = .recv 0 m → m.label = 0 ∧ m.payload < 2 ^ 64) ∧
        (p.2 = .crash → h.crashes = true)) →
      ∀ {u : CSys}, P0Inv u → (u.ctl 0).pc = t.pc →
        ∃ esA u', ReachesBy (M0.step p0 h) u esA u' ∧ P0Inv u' ∧
          (∀ st ∈ emitted CEv.emit esA, AllowedStep st) ∧
          ∀ c, aScEvs (emitted CEv.emit esA) c = bScEvs evs c := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ _ u hu _
    refine ⟨[], u, ReachesBy.refl u, hu, ?_, ?_⟩
    · intro st hst
      simp only [emitted, List.flatMap_nil, List.not_mem_nil] at hst
    · intro c
      simp only [aScEvs, bScEvs, emitted, List.flatMap_nil, List.filterMap_nil,
        List.filter_nil]
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro ht hgood u hu hpcCorr
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨-, -⟩ | ⟨pp, h0, -, -, -⟩ | ⟨pp, h0, -, -, -⟩ | ⟨pp, h0, -, -, -⟩ |
      ⟨pp, h0, -, -, -⟩
    · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩) := p0_code_instr_cases t.pc ins hins
      · rw [rins] at hs
        cases hs
      · rw [rins] at hs
        have hctl' : (t.atJoin (M0.code p0).joinAt).ctl = [] := by
          simp only [TCtl.atJoin, hctl, List.filter_nil]
        cases hs with
        | jump k =>
          have hpc1u : (u.ctl 0).pc = 4 := hpcCorr.trans hpc
          obtain ⟨d, cell, wA, u1, hstep, hinv1, hpc0u1⟩ :=
            jump_step_p0 hf hc hu hpc1u
          obtain ⟨esTail, u', hrTail, hinv', hallowTail, hcorrTail⟩ :=
            ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl',
              Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rins, rfl, rfl⟩)))⟩
              hgood hinv1 (by rw [hpc0u1])
          have hev : @P0EvForm u (some (.act 0 none false d cell wA false)) :=
            Or.inr (Or.inl ⟨d, cell, wA, rfl, hpc1u⟩)
          refine ⟨some (.act 0 none false d cell wA false) :: esTail, u',
            ReachesBy.cons _ hstep hrTail, hinv', ?_, ?_⟩
          · intro st hst
            simp only [emitted, List.flatMap_cons, List.mem_append] at hst
            rcases hst with hh | hh
            · exact allowed_emit hev st hh
            · exact hallowTail st hh
          · intro cc
            have hhead : aScEvs (CEv.emit
                (some (.act 0 none false d cell wA false))) cc = [] := by
              simp only [CEv.emit, Option.toList_none, List.nil_append, aScEvs_cons,
                stepEv_tick, stepEv_touch, scFilteredEv_tick_false,
                scFilteredEv_nil_of_timing (c := cc) (e := .touch 0 cell wA) rfl,
                aScEvs_nil, List.append_nil]
            have hseg : emitted CEv.emit
                (some (.act 0 none false d cell wA false) :: esTail) =
                CEv.emit (some (.act 0 none false d cell wA false)) ++
                  emitted CEv.emit esTail := by
              simp only [emitted, List.flatMap_cons]
            rw [hseg, aScEvs_append, hhead, List.nil_append]
            exact hcorrTail cc
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @emit t t' ins i e evs dm w hown hins hem hdm _ ih =>
    intro ht hgood u hu hpcCorr
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨-, -⟩ | ⟨pp, h0, -, -, -⟩ | ⟨pp, h0, -, -, -⟩ | ⟨pp, h0, -, -, -⟩ |
      ⟨pp, h0, -, -, -⟩
    · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩) := p0_code_instr_cases t.pc ins hins
      · rw [rins] at hem
        have hctl' : (t.atJoin (M0.code p0).joinAt).ctl = [] := by
          simp only [TCtl.atJoin, hctl, List.filter_nil]
        have hreg0 : (t.atJoin (M0.code p0).joinAt).reg 0 = 0 := hreg 0
        have hlab0 : (t.atJoin (M0.code p0).joinAt).lab 0 = 0 := hlab 0
        have hrel0 : (t.atJoin (M0.code p0).joinAt).rel 0 = false := hrel 0
        have hctlLab : (t.atJoin (M0.code p0).joinAt).ctlLab = 0 := by
          simp only [TCtl.ctlLab, hctl', List.foldl_nil]
        have hpc1 : (t.atJoin (M0.code p0).joinAt).pc + 1 = 4 := by
          show t.pc + 1 = 4
          rw [hpc]
        cases hem with
        | send q0 ppay lb ch rel auth ai hA =>
          have hai : ai = none := hA
          have hgoodTail : ∀ p ∈ evs, (∀ m, p.2 = .recv 0 m →
                m.label = 0 ∧ m.payload < 2 ^ 64) ∧ (p.2 = .crash → h.crashes = true) :=
            fun p hp => hgood p (List.mem_cons_of_mem _ hp)
          have hpc0u : (u.ctl 0).pc = 4 := hpcCorr.trans hpc
          obtain ⟨d, cell, wA, u1, hstep, hinv1, hpc1u1⟩ :=
            send_step_p0 hf hc hu hpc0u
          obtain ⟨esTail, u', hrTail, hinv', hallowTail, hcorrTail⟩ :=
            ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl',
              Or.inr (Or.inl ⟨_, rfl, rins, rfl, hpc1⟩)⟩
              hgoodTail hinv1 (by rw [hpc1u1]; exact hpc1.symm)
          have hev : @P0EvForm u
              (some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell wA false)) :=
            Or.inl ⟨d, cell, wA, rfl, hpc0u⟩
          refine ⟨some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell wA false) ::
              esTail, u', ReachesBy.cons _ hstep hrTail, hinv', ?_, ?_⟩
          · intro st hst
            simp only [emitted, List.flatMap_cons, List.mem_append] at hst
            rcases hst with hh | hh
            · exact allowed_emit hev st hh
            · exact hallowTail st hh
          · intro cc
            have hheadA : aScEvs (CEv.emit (some (.act 0
                (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell wA false))) cc =
                if cc = 0 then [.send 0 ⟨0, 0, 0⟩ 0 false none] else [] := by
              simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
                aScEvs_cons, stepEv_send, stepEv_tick, stepEv_touch, scFilteredEv_send,
                scFilteredEv_tick_false,
                scFilteredEv_nil_of_timing (c := cc) (e := .touch 0 cell wA) rfl,
                aScEvs_nil, List.append_nil]
            have hseg : emitted CEv.emit (some (.act 0
                (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell wA false) :: esTail) =
                CEv.emit (some (.act 0
                  (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell wA false)) ++
                  emitted CEv.emit esTail := by
              simp only [emitted, List.flatMap_cons]
            rw [hseg, aScEvs_append, hheadA, hcorrTail cc, bScEvs_cons]
            simp only [hreg0, hlab0, hrel0, hctlLab, hai, Bool.false_and, ↓reduceIte,
              Bool.false_eq_true, ite_false, joinLabel, Nat.or_zero, Nat.zero_or]
            rw [scFilteredEv_send]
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
  | @tick t p i evs hown htk hu _ ih =>
    intro ht hgood uA huA hpcCorr
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    have hgoodTail : ∀ q ∈ evs, (∀ m, q.2 = .recv 0 m →
          m.label = 0 ∧ m.payload < 2 ^ 64) ∧ (q.2 = .crash → h.crashes = true) :=
      fun q hq => hgood q (List.mem_cons_of_mem _ hq)
    rcases howed with ⟨h0, -⟩ | ⟨pp, h0, hins, -, hpc⟩ | ⟨pp, h0, -, htk0, -⟩ |
      ⟨pp, h0, hins, -, hpc⟩ | ⟨pp, h0, -, htk0, -⟩
    · rw [h0] at hown
      cases hown
    · have hpp : pp = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : BInv { t with owed := some { pp with ticked := true } } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))⟩
      obtain ⟨esTail, u', hrTail, hinv', hallowTail, hcorrTail⟩ :=
        ih hsucc hgoodTail huA hpcCorr
      refine ⟨esTail, u', hrTail, hinv', hallowTail, ?_⟩
      intro cc
      have hrd : pp.ins.readsArrival = false := by
        rw [hins]
        rfl
      have hheadB : scFilteredEv cc (.tick 0 (h.dur pp.ins pp.w pp.view) pp.ins.readsArrival) = [] := by
        rw [hrd]
        exact scFilteredEv_tick_false
      rw [hcorrTail cc, bScEvs_cons, hheadB, List.nil_append]
    · have hpp : pp = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : pp = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : BInv { t with owed := some { pp with ticked := true } } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, hins, rfl, hpc⟩)))⟩
      obtain ⟨esTail, u', hrTail, hinv', hallowTail, hcorrTail⟩ :=
        ih hsucc hgoodTail huA hpcCorr
      refine ⟨esTail, u', hrTail, hinv', hallowTail, ?_⟩
      intro cc
      have hrd : pp.ins.readsArrival = false := by
        rw [hins]
        rfl
      have hheadB : scFilteredEv cc (.tick 0 (h.dur pp.ins pp.w pp.view) pp.ins.readsArrival) = [] := by
        rw [hrd]
        exact scFilteredEv_tick_false
      rw [hcorrTail cc, bScEvs_cons, hheadB, List.nil_append]
    · have hpp : pp = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
  | @touch t p i evs hown htk _ ih =>
    intro ht hgood u hu hpcCorr
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    have hgoodTail : ∀ q ∈ evs, (∀ m, q.2 = .recv 0 m →
          m.label = 0 ∧ m.payload < 2 ^ 64) ∧ (q.2 = .crash → h.crashes = true) :=
      fun q hq => hgood q (List.mem_cons_of_mem _ hq)
    rcases howed with ⟨h0, -⟩ | ⟨pp, h0, -, htk0, -⟩ | ⟨pp, h0, -, -, hpc⟩ |
      ⟨pp, h0, -, htk0, -⟩ | ⟨pp, h0, -, -, hpc⟩
    · rw [h0] at hown
      cases hown
    · have hpp : pp = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : pp = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : BInv { t with owed := none } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨rfl, Or.inr hpc⟩⟩
      obtain ⟨esTail, u', hrTail, hinv', hallowTail, hcorrTail⟩ :=
        ih hsucc hgoodTail hu hpcCorr
      refine ⟨esTail, u', hrTail, hinv', hallowTail, ?_⟩
      intro cc
      rw [hcorrTail cc, bScEvs_cons,
        scFilteredEv_nil_of_timing (c := cc) (e := .touch 0 pp.cell
          (h.touch (x.uarchAt i pp.cell) pp.ins pp.touch)) rfl, List.nil_append]
    · have hpp : pp = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : pp = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : BInv { t with owed := none } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨rfl, Or.inl hpc⟩⟩
      obtain ⟨esTail, u', hrTail, hinv', hallowTail, hcorrTail⟩ :=
        ih hsucc hgoodTail hu hpcCorr
      refine ⟨esTail, u', hrTail, hinv', hallowTail, ?_⟩
      intro cc
      rw [hcorrTail cc, bScEvs_cons,
        scFilteredEv_nil_of_timing (c := cc) (e := .touch 0 pp.cell
          (h.touch (x.uarchAt i pp.cell) pp.ins pp.touch)) rfl, List.nil_append]
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro ht hgood u hu hpcCorr
    have ht0 : BInv t := ht
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    have hgoodTail : ∀ q ∈ evs, (∀ m, q.2 = .recv 0 m →
          m.label = 0 ∧ m.payload < 2 ^ 64) ∧ (q.2 = .crash → h.crashes = true) :=
      fun q hq => hgood q (List.mem_cons_of_mem _ hq)
    rcases howed with ⟨-, hpc⟩ | ⟨pp, h0, -, -, -⟩ | ⟨pp, h0, -, -, -⟩ | ⟨pp, h0, -, -, -⟩ |
      ⟨pp, h0, -, -, -⟩
    · obtain ⟨esTail, u', hrTail, hinv', hallowTail, hcorrTail⟩ :=
        ih ht0 hgoodTail hu hpcCorr
      refine ⟨esTail, u', hrTail, hinv', hallowTail, ?_⟩
      intro cc
      rw [hcorrTail cc, bScEvs_cons,
        scFilteredEv_nil_of_timing (c := cc) (e := .spec 0 pc n (h.timingCell dm) w sc ds) rfl,
        List.nil_append]
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @stop t i evs dm hown hins hdom htail =>
    intro _ _ _ _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := p0_code_instr_cases t.pc .stop hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro _ _ _ _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := p0_code_instr_cases t.pc .stop hins <;> cases heq
  | @answer t i m evs _ ih =>
    intro ht hgood u hu hpcCorr
    obtain ⟨hlab, hpay⟩ := (hgood (i, .recv 0 m) List.mem_cons_self).1 m rfl
    obtain ⟨mq, ml, mp⟩ := m
    have hgoodTail : ∀ q ∈ evs, (∀ mm, q.2 = .recv 0 mm →
          mm.label = 0 ∧ mm.payload < 2 ^ 64) ∧ (q.2 = .crash → h.crashes = true) :=
      fun q hq => hgood q (List.mem_cons_of_mem _ hq)
    obtain ⟨u1, hstep, hinv1, hpc1⟩ :=
      recv_step_p0 hf hc hu (m := ⟨mq, ml, mp⟩) hlab hpay
    obtain ⟨esTail, u', hrTail, hinv', hallowTail, hcorrTail⟩ :=
      ih ht hgoodTail hinv1 (hpc1.trans hpcCorr)
    have hev : @P0EvForm u (some (.env (.recv 0 (⟨mq, ml, mp⟩ : Msg)))) :=
      Or.inr (Or.inr (Or.inl ⟨⟨mq, ml, mp⟩, rfl, hlab, hpay⟩))
    refine ⟨some (.env (.recv 0 (⟨mq, ml, mp⟩ : Msg))) :: esTail, u',
      ReachesBy.cons _ hstep hrTail, hinv', ?_, ?_⟩
    · intro st hst
      simp only [emitted, List.flatMap_cons, List.mem_append] at hst
      rcases hst with hh | hh
      · exact allowed_emit hev st hh
      · exact hallowTail st hh
    · intro cc
      have hstepEv : stepEv (.recv 0 (⟨mq, ml, mp⟩ : Msg)) =
          .recv 0 (⟨mq, ml, mp⟩ : Message) := rfl
      have hheadA : aScEvs (CEv.emit (some (.env (.recv 0 (⟨mq, ml, mp⟩ : Msg))))) cc =
          if cc = 0 then [.recv 0 (⟨mq, ml, mp⟩ : Message)] else [] := by
        simp only [CEv.emit, aScEvs_cons, hstepEv, scFilteredEv_recv, aScEvs_nil,
          List.append_nil]
      have hheadB : scFilteredEv cc (.recv 0 (⟨mq, ml, mp⟩ : Message)) =
          if cc = 0 then [.recv 0 (⟨mq, ml, mp⟩ : Message)] else [] :=
        scFilteredEv_recv
      have hseg : emitted CEv.emit
          (some (.env (.recv 0 (⟨mq, ml, mp⟩ : Msg))) :: esTail) =
          CEv.emit (some (.env (.recv 0 (⟨mq, ml, mp⟩ : Msg)))) ++
            emitted CEv.emit esTail := by
        simp only [emitted, List.flatMap_cons]
      rw [hseg, aScEvs_append, hheadA, hcorrTail cc, bScEvs_cons, hheadB]
  | @crash t i evs _ ih =>
    intro _ hgood u hu _
    have hcr : h.crashes = true := (hgood (i, .crash) List.mem_cons_self).2 rfl
    have hgoodTail : ∀ q ∈ evs, (∀ m, q.2 = .recv 0 m →
          m.label = 0 ∧ m.payload < 2 ^ 64) ∧ (q.2 = .crash → h.crashes = true) :=
      fun q hq => hgood q (List.mem_cons_of_mem _ hq)
    obtain ⟨u1, hstep, hinv1, hpc0⟩ := crash_step_p0 hf hc hcr hu
    have hpcCorrSucc : (u1.ctl 0).pc = (TCtl.init (M0.code p0) 0).pc := by
      rw [hpc0]
      simp only [TCtl.init, p0_code_entry]
    obtain ⟨esTail, u', hrTail, hinv', hallowTail, hcorrTail⟩ :=
      ih (bInv_init 0) hgoodTail hinv1 hpcCorrSucc
    have hev : @P0EvForm u (some (.env .crash)) :=
      Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    refine ⟨some (.env .crash) :: esTail, u',
      ReachesBy.cons _ hstep hrTail, hinv', ?_, ?_⟩
    · intro st hst
      simp only [emitted, List.flatMap_cons, List.mem_append] at hst
      rcases hst with hh | hh
      · exact allowed_emit hev st hh
      · exact hallowTail st hh
    · intro cc
      have hheadA : aScEvs (CEv.emit (some (.env .crash))) cc = [.crash] := by
        simp only [CEv.emit, aScEvs_cons, stepEv_crash, scFilteredEv_crash, aScEvs_nil,
          List.append_nil]
      have hseg : emitted CEv.emit (some (.env .crash) :: esTail) =
          CEv.emit (some (.env .crash)) ++ emitted CEv.emit esTail := by
        simp only [emitted, List.flatMap_cons]
      rw [hseg, aScEvs_append, hheadA, hcorrTail cc, bScEvs_cons, scFilteredEv_crash]
  | @glitch t i r v hgl evs hg hown _ ih =>
    intro _ _ _ _ _
    rw [hc] at hg
    cases hg

/-- The SC conjunct of `GabbroGoal` for `M0` at `p0`: every execution of `p0` in machine B
    under hardware satisfying its rows is replayed in machine A with the same threads, the
    non-reading ticks dropped. -/
theorem k3_sc : ∀ h : Hw, M0.rowsHold p0 h →
    Code.ScOnly (M0.code p0) → Code.ClockFree (M0.code p0) →
    ∀ x, M0.execsB p0 h x → (x.NoOutsideWrites (M0.decl p0).outside ∨ h.mca = true) →
      ∃ y, M0.execsA p0 h y ∧ SameThreadsComm x y := by
  intro h hrows _hsc _hclock x hx _hout
  obtain ⟨hf, hc⟩ := p0_rowsHold_faultfree hrows
  have hform : ∀ i e, x.event i = some e → BEventForm e := b_class hrows hx
  obtain ⟨hexec, -, hrecv, -, -, -⟩ := hx
  obtain ⟨hwf, -, -, -, hcrashExec, -, -, -, -, -, hctxs, -⟩ := hexec
  obtain ⟨evs0, hevOf, hcInfo⟩ := hctxs 0
  have hth0 : Thread x (M0.code p0) h 0 (TCtl.init (M0.code p0) 0) evs0 :=
    (hcInfo.1 (p0_declAt.1 0)).1
  have hgood : ∀ p ∈ evs0, (∀ m, p.2 = .recv 0 m →
        m.label = 0 ∧ m.payload < 2 ^ 64) ∧ (p.2 = .crash → h.crashes = true) := by
    intro p hp
    have hevEq : x.event p.1 = some p.2 := (hevOf.2.1 p hp).1
    refine ⟨?_, ?_⟩
    · intro m hm
      have hev : x.event p.1 = some (.recv 0 m) := by rw [hevEq, hm]
      refine ⟨?_, (hrecv p.1 0 m hev).2⟩
      rw [(hrecv p.1 0 m hev).1]
      exact p0_declAt.2.1 m.qid
    · intro hm
      apply hcrashExec p.1
      rw [hevEq, hm]
  obtain ⟨esA, u', hr, -, hallow, hcorr⟩ :=
    sim_thread_p0 hf hc hth0 (bInv_init 0) hgood p0Inv_init
      (by simp only [CodeModel.init, codeInit, TCtl.init, Ctl.init, p0_code_entry])
  refine ⟨Execution.ofList (AB.readRun (M0.start p0) [] (emitted CEv.emit esA))
    (M0.initDom p0) (durableOfText p0), ⟨esA, u', hr, rfl⟩, ?_⟩
  intro c es es' hxT hyT
  rw [(threadIsC_iff_survListCX hwf).mp hxT, threadIsC_ofList_iff.mp hyT,
    scSurvListX_eq_filterMap hwf hform hevOf c, scSurvEvs_readRun hallow (M0.start p0) c]
  exact (hcorr c).symm

end Gabbro.Core.Goal
