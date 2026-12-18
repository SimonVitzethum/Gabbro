module

public import Core.Trusted.Proofs.K3.M1.F1.FamB4.SCStepsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB

/-!
  The SC leg for a family program (assignment K3-W1e): every execution of a family program in
  machine B is replayed in machine A. The replay follows the thread derivation of context `0`:
  a send or a jump of B is an acting step of A (its tick and touch ride along in the act, and
  the tick does not read, so the filtered threads agree), an answer of B is an environment
  receive of A, a crash of B is an environment crash of A, and the tick, touch and transient
  run of B need no step of A. Every other context of B does nothing but crash, and those are
  the same crashes. This is the `p0` replay (`SC/Sim.lean`) with head address, send label,
  channel and answer labels as parameters.
-/

/-- The filtered surviving thread of no steps is empty. -/
theorem f1_aScEvs_nil {c : Ctx} : aScEvs [] c = [] := rfl

/-- The replay over machine A of a thread of a family program in machine B. -/
theorem f1_sim_thread {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    {x : Execution} :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code p) h 0 t evs →
      f1BInv head lbl ch t →
      (∀ p ∈ evs, (∀ m, p.2 = .recv 0 m →
            m.label = qlab m.qid ∧ m.payload < 2 ^ 64) ∧
          (p.2 = .crash → h.crashes = true)) →
      ∀ {u : CSys}, f1AInv head qlab u → (u.ctl 0).pc = t.pc →
        ∃ esA u', ReachesBy (M.step p h) u esA u' ∧ f1AInv head qlab u' ∧
          (∀ st ∈ emitted CEv.emit esA, f1AllowedStep lbl ch qlab st) ∧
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
    · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩) := hInstr t.pc ins hins
      · rw [rins] at hs
        cases hs
      · rw [rins] at hs
        have hctl' : (t.atJoin (M.code p).joinAt).ctl = [] := by
          simp only [TCtl.atJoin, hctl, List.filter_nil]
        cases hs with
        | jump k =>
          have hpc1u : (u.ctl 0).pc = head + 1 := hpcCorr.trans hpc
          obtain ⟨d, cell, wA, u1, hstep, hinv1, hpc0u1⟩ :=
            f1_jump_step hc hInstrF hInstr hentry hout hqlab hu hpc1u
          obtain ⟨esTail, u', hrTail, hinv', hallowTail, hcorrTail⟩ :=
            ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl',
              Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rins, rfl, rfl⟩)))⟩
              hgood hinv1 (by rw [hpc0u1])
          have hev : @f1EvForm head lbl ch qlab u
              (some (.act 0 none false d cell wA false)) :=
            Or.inr (Or.inl ⟨d, cell, wA, rfl, hpc1u⟩)
          refine ⟨some (.act 0 none false d cell wA false) :: esTail, u',
            ReachesBy.cons _ hstep hrTail, hinv', ?_, ?_⟩
          · intro st hst
            simp only [emitted, List.flatMap_cons, List.mem_append] at hst
            rcases hst with hh | hh
            · exact f1_allowed_emit hev st hh
            · exact hallowTail st hh
          · intro cc
            have hhead : aScEvs (CEv.emit (some (.act 0 none false d cell wA false))) cc = [] := by
              simp only [CEv.emit, Option.toList_none, List.nil_append, aScEvs_cons,
                stepEv_tick, stepEv_touch, scFilteredEv_tick_false,
                scFilteredEv_nil_of_timing (c := cc) (e := .touch 0 cell wA) rfl,
                f1_aScEvs_nil, List.append_nil]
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
    · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩) := hInstr t.pc ins hins
      · rw [rins] at hem
        have hctl' : (t.atJoin (M.code p).joinAt).ctl = [] := by
          simp only [TCtl.atJoin, hctl, List.filter_nil]
        have hreg0 : (t.atJoin (M.code p).joinAt).reg 0 = 0 := hreg 0
        have hlab0 : (t.atJoin (M.code p).joinAt).lab 0 = 0 := hlab 0
        have hrel0 : (t.atJoin (M.code p).joinAt).rel 0 = false := hrel 0
        have hctlLab : (t.atJoin (M.code p).joinAt).ctlLab = 0 := by
          simp only [TCtl.ctlLab, hctl', List.foldl_nil]
        have hpc1 : (t.atJoin (M.code p).joinAt).pc + 1 = head + 1 := by
          show t.pc + 1 = head + 1
          rw [hpc]
        cases hem with
        | send q0 ppay lb ch0 rel auth ai hA =>
          have hai : ai = none := hA
          have hgoodTail : ∀ p ∈ evs, (∀ m, p.2 = .recv 0 m →
                m.label = qlab m.qid ∧ m.payload < 2 ^ 64) ∧ (p.2 = .crash → h.crashes = true) :=
            fun p hp => hgood p (List.mem_cons_of_mem _ hp)
          have hpc0u : (u.ctl 0).pc = head := hpcCorr.trans hpc
          obtain ⟨d, cell, wA, u1, hstep, hinv1, hpc1u1⟩ :=
            f1_send_step hc hInstrF hInstr hentry hout hqlab hu hpc0u
          obtain ⟨esTail, u', hrTail, hinv', hallowTail, hcorrTail⟩ :=
            ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl',
              Or.inr (Or.inl ⟨_, rfl, rins, rfl, hpc1⟩)⟩
              hgoodTail hinv1 (by rw [hpc1u1]; exact hpc1.symm)
          have hev : @f1EvForm head lbl ch qlab u
              (some (.act 0 (some (.send 0 ⟨0, lbl, 0⟩ ch false none)) true d cell wA false)) :=
            Or.inl ⟨d, cell, wA, rfl, hpc0u⟩
          refine ⟨some (.act 0 (some (.send 0 ⟨0, lbl, 0⟩ ch false none)) true d cell wA false) ::
              esTail, u', ReachesBy.cons _ hstep hrTail, hinv', ?_, ?_⟩
          · intro st hst
            simp only [emitted, List.flatMap_cons, List.mem_append] at hst
            rcases hst with hh | hh
            · exact f1_allowed_emit hev st hh
            · exact hallowTail st hh
          · intro cc
            have hheadA : aScEvs (CEv.emit (some (.act 0
                (some (.send 0 ⟨0, lbl, 0⟩ ch false none)) true d cell wA false))) cc =
                if cc = 0 then [.send 0 ⟨0, lbl, 0⟩ ch false none] else [] := by
              simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
                aScEvs_cons, f1_stepEv_send, stepEv_tick, stepEv_touch, f1_scFilteredEv_send,
                scFilteredEv_tick_false,
                scFilteredEv_nil_of_timing (c := cc) (e := .touch 0 cell wA) rfl,
                f1_aScEvs_nil, List.append_nil]
            have hseg : emitted CEv.emit (some (.act 0
                (some (.send 0 ⟨0, lbl, 0⟩ ch false none)) true d cell wA false) ::
                esTail) =
                CEv.emit (some (.act 0
                  (some (.send 0 ⟨0, lbl, 0⟩ ch false none)) true d cell wA false)) ++
                  emitted CEv.emit esTail := by
              simp only [emitted, List.flatMap_cons]
            rw [hseg, aScEvs_append, hheadA, hcorrTail cc, bScEvs_cons]
            simp only [hreg0, hlab0, hrel0, hctlLab, hai, Bool.false_and, ↓reduceIte,
              Bool.false_eq_true, ite_false, joinLabel, Nat.or_zero, Nat.zero_or]
            rw [f1_scFilteredEv_send]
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
          m.label = qlab m.qid ∧ m.payload < 2 ^ 64) ∧ (q.2 = .crash → h.crashes = true) :=
      fun q hq => hgood q (List.mem_cons_of_mem _ hq)
    rcases howed with ⟨h0, -⟩ | ⟨pp, h0, hins, -, hpc⟩ | ⟨pp, h0, -, htk0, -⟩ |
      ⟨pp, h0, hins, -, hpc⟩ | ⟨pp, h0, -, htk0, -⟩
    · rw [h0] at hown
      cases hown
    · have hpp : pp = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : f1BInv head lbl ch { t with owed := some { pp with ticked := true } } :=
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
      have hsucc : f1BInv head lbl ch { t with owed := some { pp with ticked := true } } :=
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
          m.label = qlab m.qid ∧ m.payload < 2 ^ 64) ∧ (q.2 = .crash → h.crashes = true) :=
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
      have hsucc : f1BInv head lbl ch { t with owed := none } :=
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
      have hsucc : f1BInv head lbl ch { t with owed := none } :=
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
    have ht0 : f1BInv head lbl ch t := ht
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    have hgoodTail : ∀ q ∈ evs, (∀ m, q.2 = .recv 0 m →
          m.label = qlab m.qid ∧ m.payload < 2 ^ 64) ∧ (q.2 = .crash → h.crashes = true) :=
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
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc .stop hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro _ _ _ _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc .stop hins <;> cases heq
  | @answer t i m evs _ ih =>
    intro ht hgood u hu hpcCorr
    obtain ⟨hlab, hpay⟩ := (hgood (i, .recv 0 m) List.mem_cons_self).1 m rfl
    obtain ⟨mq, ml, mp⟩ := m
    have hgoodTail : ∀ q ∈ evs, (∀ mm, q.2 = .recv 0 mm →
          mm.label = qlab mm.qid ∧ mm.payload < 2 ^ 64) ∧ (q.2 = .crash → h.crashes = true) :=
      fun q hq => hgood q (List.mem_cons_of_mem _ hq)
    obtain ⟨u1, hstep, hinv1, hpc1⟩ :=
      f1_recv_step hc hInstr hentry hout hqlab hu (m := ⟨mq, ml, mp⟩) hlab hpay
    obtain ⟨esTail, u', hrTail, hinv', hallowTail, hcorrTail⟩ :=
      ih ht hgoodTail hinv1 (hpc1.trans hpcCorr)
    have hev : @f1EvForm head lbl ch qlab u (some (.env (.recv 0 (⟨mq, ml, mp⟩ : Msg)))) :=
      Or.inr (Or.inr (Or.inl ⟨⟨mq, ml, mp⟩, rfl, hlab, hpay⟩))
    refine ⟨some (.env (.recv 0 (⟨mq, ml, mp⟩ : Msg))) :: esTail, u',
      ReachesBy.cons _ hstep hrTail, hinv', ?_, ?_⟩
    · intro st hst
      simp only [emitted, List.flatMap_cons, List.mem_append] at hst
      rcases hst with hh | hh
      · exact f1_allowed_emit hev st hh
      · exact hallowTail st hh
    · intro cc
      have hstepEv : stepEv (.recv 0 (⟨mq, ml, mp⟩ : Msg)) =
          .recv 0 (⟨mq, ml, mp⟩ : Message) := rfl
      have hheadA : aScEvs (CEv.emit (some (.env (.recv 0 (⟨mq, ml, mp⟩ : Msg))))) cc =
          if cc = 0 then [.recv 0 (⟨mq, ml, mp⟩ : Message)] else [] := by
        simp only [CEv.emit, aScEvs_cons, hstepEv, scFilteredEv_recv, f1_aScEvs_nil,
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
          m.label = qlab m.qid ∧ m.payload < 2 ^ 64) ∧ (q.2 = .crash → h.crashes = true) :=
      fun q hq => hgood q (List.mem_cons_of_mem _ hq)
    obtain ⟨u1, hstep, hinv1, hpc0⟩ :=
      f1_crash_step hc hcr hInstr hentry hout hqlab hu
    have hpcCorrSucc : (u1.ctl 0).pc = (TCtl.init (M.code p) 0).pc := by
      rw [hpc0]
      simp only [TCtl.init, hentry]
    obtain ⟨esTail, u', hrTail, hinv', hallowTail, hcorrTail⟩ :=
      ih (f1BInv_init hentry 0) hgoodTail hinv1 hpcCorrSucc
    have hev : @f1EvForm head lbl ch qlab u (some (.env .crash)) :=
      Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    refine ⟨some (.env .crash) :: esTail, u',
      ReachesBy.cons _ hstep hrTail, hinv', ?_, ?_⟩
    · intro st hst
      simp only [emitted, List.flatMap_cons, List.mem_append] at hst
      rcases hst with hh | hh
      · exact f1_allowed_emit hev st hh
      · exact hallowTail st hh
    · intro cc
      have hheadA : aScEvs (CEv.emit (some (.env .crash))) cc = [.crash] := by
        simp only [CEv.emit, aScEvs_cons, stepEv_crash, scFilteredEv_crash, f1_aScEvs_nil,
          List.append_nil]
      have hseg : emitted CEv.emit (some (.env .crash) :: esTail) =
          CEv.emit (some (.env .crash)) ++ emitted CEv.emit esTail := by
        simp only [emitted, List.flatMap_cons]
      rw [hseg, aScEvs_append, hheadA, hcorrTail cc, bScEvs_cons, scFilteredEv_crash]
  | @glitch t i r v hgl evs hg hown _ ih =>
    intro _ _ _ _ _
    rw [hc] at hg
    cases hg

/-- The SC conjunct of `GabbroGoal` at a family program: every execution in machine B under
    hardware whose cpu faults are off is replayed in machine A with the same threads, the
    non-reading ticks dropped. The `ScOnly`/`ClockFree` hypotheses of the goal conjunct are
    not needed for the replay and are not taken here. -/
theorem f1_sc {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    (hlabel : ∀ q, labelOfText p q = qlab q)
    (hdomains : ∀ c, domainsOfText p c = 0) (hdurable : durableOfText p = none)
    {h : Hw} (hcpu : h.cpuFaults = false) :
    ∀ x, M.execsB p h x → (x.NoOutsideWrites (M.decl p).outside ∨ h.mca = true) →
      ∃ y, M.execsA p h y ∧ SameThreadsComm x y := by
  intro x hx _hout
  have hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e :=
    f1_b_class hInstr hentry hout hlabel hcpu hx
  obtain ⟨hexec, -, hrecv, -, -, -⟩ := hx
  obtain ⟨hwf, -, -, -, hcrashExec, -, -, -, -, -, hctxs, -⟩ := hexec
  obtain ⟨evs0, hevOf, hcInfo⟩ := hctxs 0
  have hth0 : Thread x (M.code p) h 0 (TCtl.init (M.code p) 0) evs0 :=
    (hcInfo.1 (hout 0)).1
  have hgood : ∀ p ∈ evs0, (∀ m, p.2 = .recv 0 m →
        m.label = qlab m.qid ∧ m.payload < 2 ^ 64) ∧ (p.2 = .crash → h.crashes = true) := by
    intro p hp
    have hevEq : x.event p.1 = some p.2 := (hevOf.2.1 p hp).1
    refine ⟨?_, ?_⟩
    · intro m hm
      have hev : x.event p.1 = some (.recv 0 m) := by rw [hevEq, hm]
      refine ⟨?_, (hrecv p.1 0 m hev).2⟩
      rw [(hrecv p.1 0 m hev).1, hlabel]
    · intro hm
      apply hcrashExec p.1
      rw [hevEq, hm]
  obtain ⟨esA, u', hr, -, hallow, hcorr⟩ :=
    f1_sim_thread hcpu hInstrF hInstr hentry hout hqlab hth0 (f1BInv_init hentry 0) hgood
      (f1AInv_init hentry hdomains hdurable)
      (by simp only [CodeModel.init, codeInit, TCtl.init, Ctl.init, hentry])
  refine ⟨Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit esA))
    (M.initDom p) (durableOfText p), ⟨esA, u', hr, rfl⟩, ?_⟩
  intro c es es' hxT hyT
  rw [(threadIsC_iff_survListCX hwf).mp hxT, threadIsC_ofList_iff.mp hyT,
    f1_scSurvListX_eq_filterMap hwf hform hevOf c, f1_scSurvEvs_readRun hallow (M.start p) c]
  exact (hcorr c).symm

end Gabbro.Core.Goal.M1.FamB4
