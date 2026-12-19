module

public import Core.Trusted.Proofs.K3.M1.Conc.Session.RunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The acting case of the step classification for the session body over machine A
  (assignment K3-W5, the `cstep_inout_act` pattern of W2b at base `1`): from an
  invariant state, an `act` step of context `0` is classified by the five body
  instructions (ask, take, msgPayload, send, jump), the invariant is preserved,
  and the emitted steps are allowed. Proved once over `SessFacts`, for both texts.
-/

/-- Step classification, acting case, for the session body over machine A. -/
theorem cstep_sess_act {M : CodeModel} {txt : String}
    (F : SessFacts M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SessInv u) {i : Instr} {r : Option Step} {l : Ctl}
    (hout : (M.decl txt).outside 0 = false) (hstarted : u.ref.started 0 = true)
    (hended : u.ref.ended 0 = false)
    (hinstr : (M.code txt).instr (u.ctl 0).pc = some i)
    (hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
      (h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i))
      u.wallTimeline i r l) :
    SessInv ⟨Step.apply (applyOpt u.ref r) (.tick 0
        (h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i)) i.readsArrival),
      upd u.ctl 0 l,
      upd u.uarch (h.timingCell (u.ref.dom 0))
        (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) i (touchOf (u.ctl 0) l i)),
      u.timeline ++ [(0, (applyOpt u.ref r).dom 0,
        h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i))]⟩ ∧
    SessEvForm u (some (.act 0 r (visibleTo u.ref r)
      (h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i))
      (h.timingCell (u.ref.dom 0))
      (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) i (touchOf (u.ctl 0) l i))
      i.readsArrival)) ∧
    (∀ st ∈ CEv.emit (some (.act 0 r (visibleTo u.ref r)
      (h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i))
      (h.timingCell (u.ref.dom 0))
      (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) i (touchOf (u.ctl 0) l i))
      i.readsArrival)), AllowedStepSess st) := by
  have hu0 := hu
  obtain ⟨href, hpcInv, hpcOther, hctlInv, hbaseCorr, haftInv, htakenLe, hmsgMem,
    hsendCorr⟩ := hu
  obtain ⟨hregInv, hreg2Inv, hlabInv, hrelInv, hcapInv, hcapLabInv, hmsgLabInv, hctlInv0,
    hmsgInv, hmsg1Inv, htakenInv⟩ := hctlInv
  have hctlInvFull : SessCtlInv (u.ctl 0) := ⟨hregInv, hreg2Inv, hlabInv, hrelInv,
    hcapInv, hcapLabInv, hmsgLabInv, hctlInv0, hmsgInv, hmsg1Inv, htakenInv⟩
  have haj := ctl_atJoin_fields hctlInv0 (M.code txt)
  have hregA : ∀ r, ((u.ctl 0).atJoin (M.code txt)).reg r = (u.ctl 0).reg r := haj.2.1
  have hlabA : ∀ r, ((u.ctl 0).atJoin (M.code txt)).lab r = (u.ctl 0).lab r := haj.2.2.1
  have hrelA : ∀ r, ((u.ctl 0).atJoin (M.code txt)).rel r = (u.ctl 0).rel r :=
    haj.2.2.2.1
  have hmsgA : ∀ r, ((u.ctl 0).atJoin (M.code txt)).msg r = (u.ctl 0).msg r :=
    haj.2.2.2.2.2.1
  have hregA0 : ((u.ctl 0).atJoin (M.code txt)).reg 0 = 0 := by
    rw [hregA 0]
    exact hregInv 0 (fun h => Nat.succ_ne_zero 1 h.symm)
  have hlabA0 : ((u.ctl 0).atJoin (M.code txt)).lab 0 = 0 := by
    rw [hlabA 0]
    exact hlabInv 0
  have hctlLabA : ((u.ctl 0).atJoin (M.code txt)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
  obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) :=
    F.instrCases _ _ hinstr
  · cases hexec
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.dur (.const 0 0) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.const 0 0)), h.timingCell (u.ref.dom 0),
        h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.const 0 0)
          (touchOf (u.ctl 0) ((((u.ctl 0).atJoin (M.code txt)).set 0 0
            (((u.ctl 0).atJoin (M.code txt)).ctlLab)).next) (.const 0 0)), ?_, hpc⟩))))),
      allowed_emit_sess (u := u) ?_⟩
    · exact sessRefInv_tick href _ _ false
    · refine Or.inr (Or.inl ?_)
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = 5
      rw [haj.1, hpc]
    · intro c hcne
      simp only [upd, hcne, ↓reduceIte]
      exact hpcOther c hcne
    · refine ⟨fun r hr => by
        by_cases hr0 : r = 0
        · subst hr0
          show upd ((u.ctl 0).atJoin (M.code txt)).reg 0 (0 % 2 ^ 64) 0 = 0
          rw [updAtSelf]
        · show upd ((u.ctl 0).atJoin (M.code txt)).reg 0 (0 % 2 ^ 64) r = 0
          rw [updAtOther _ _ hr0, hregA r]
          exact hregInv r hr,
        by
          show upd ((u.ctl 0).atJoin (M.code txt)).reg 0 (0 % 2 ^ 64) 2 < 2 ^ 64
          rw [updAtOther _ _ (show ¬ ((2 : Nat) = 0) from by omega), hregA 2]
          exact hreg2Inv,
        fun r => by
          by_cases hr0 : r = 0
          · subst hr0
            show upd ((u.ctl 0).atJoin (M.code txt)).lab 0
                (((u.ctl 0).atJoin (M.code txt)).ctlLab) 0 = 0
            rw [updAtSelf, hctlLabA]
          · show upd ((u.ctl 0).atJoin (M.code txt)).lab 0
                (((u.ctl 0).atJoin (M.code txt)).ctlLab) r = 0
            rw [updAtOther _ _ hr0, hlabA r]
            exact hlabInv r,
        fun r => by
          by_cases hr0 : r = 0
          · subst hr0
            show upd ((u.ctl 0).atJoin (M.code txt)).rel 0 false 0 = false
            rw [updAtSelf]
          · show upd ((u.ctl 0).atJoin (M.code txt)).rel 0 false r = false
            rw [updAtOther _ _ hr0, hrelA r]
            exact hrelInv r,
        fun r => by
          show ((u.ctl 0).atJoin (M.code txt)).cap r = noCap
          rw [haj.2.2.2.2.1 r]; exact hcapInv r,
        fun r => hcapLabInv r, fun r => hmsgLabInv r, haj.2.2.2.2.2.2,
        fun r hr => by
          show ((u.ctl 0).atJoin (M.code txt)).msg r = none
          rw [hmsgA r]; exact hmsgInv r hr,
        fun m hm => hmsg1Inv m (by rw [← hmsgA 1]; exact hm),
        fun r hr => htakenInv r hr⟩
    · intro _
      have hpre := hbaseCorr (Or.inl hpc)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact hpre.1
      · exact hpre.2.1
      · show ((u.ctl 0).atJoin (M.code txt)).msg 1 = none
        rw [hmsgA 1]
        exact hpre.2.2.1
      · show ((u.ctl 0).atJoin (M.code txt)).taken 1 = 0
        exact hpre.2.2.2.1
      · show upd ((u.ctl 0).atJoin (M.code txt)).reg 0 (0 % 2 ^ 64) 2 = 0
        rw [updAtOther _ _ (show ¬ ((2 : Nat) = 0) from by omega), hregA 2]
        exact hpre.2.2.2.2
    · intro hle
      change (6 : Nat) ≤ ((u.ctl 0).atJoin (M.code txt)).pc + 1 at hle
      exact absurd hle (by omega)
    · exact htakenLe
    · exact hmsgMem
    · intro hbad
      rcases hbad with hbad | hbad
      · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = 8 at hbad
        rw [haj.1, hpc] at hbad
        omega
      · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = 9 at hbad
        rw [haj.1, hpc] at hbad
        omega
    · simp only [visibleTo, Instr.readsArrival]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.dur (.const 0 0)
        (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.const 0 0)), h.timingCell (u.ref.dom 0),
        h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.const 0 0)
          (touchOf (u.ctl 0) ((((u.ctl 0).atJoin (M.code txt)).set 0 0
            (((u.ctl 0).atJoin (M.code txt)).ctlLab)).next) (.const 0 0)), ?_, hpc⟩)))))
      simp only [visibleTo, Instr.readsArrival]
  · cases hexec
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      Or.inl ⟨h.dur (.ask 0) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.ask 0)), h.timingCell (u.ref.dom 0),
        h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.ask 0)
          (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code txt)).next) (.ask 0)), ?_, hpc⟩,
      allowed_emit_sess (u := u) ?_⟩
    · rw [hregA0]
      exact sessRefInv_tick (sessRefInv_ask href
        ⟨(hbaseCorr (Or.inr hpc)).2.1, (hbaseCorr (Or.inr hpc)).1⟩) _ _ false
    · refine Or.inr (Or.inr (Or.inl ?_))
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = 6
      rw [haj.1, hpc]
    · intro c hcne
      simp only [upd, hcne, ↓reduceIte]
      exact hpcOther c hcne
    · refine ⟨fun r hr => by
        show ((u.ctl 0).atJoin (M.code txt)).reg r = 0
        rw [hregA r]; exact hregInv r hr,
        by show ((u.ctl 0).atJoin (M.code txt)).reg 2 < 2 ^ 64
           rw [hregA 2]; exact hreg2Inv,
        fun r => by show ((u.ctl 0).atJoin (M.code txt)).lab r = 0
                    rw [hlabA r]; exact hlabInv r,
        fun r => by show ((u.ctl 0).atJoin (M.code txt)).rel r = false
                    rw [hrelA r]; exact hrelInv r,
        fun r => by show ((u.ctl 0).atJoin (M.code txt)).cap r = noCap
                    rw [haj.2.2.2.2.1 r]; exact hcapInv r,
        fun r => hcapLabInv r, fun r => hmsgLabInv r, haj.2.2.2.2.2.2,
        fun r hr => by show ((u.ctl 0).atJoin (M.code txt)).msg r = none
                       rw [hmsgA r]; exact hmsgInv r hr,
        fun m hm => hmsg1Inv m (by rw [← hmsgA 1]; exact hm),
        fun r hr => htakenInv r hr⟩
    · intro hbad
      rcases hbad with hbad | hbad
      · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = 4 at hbad
        rw [haj.1, hpc] at hbad
        omega
      · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = 5 at hbad
        rw [haj.1, hpc] at hbad
        omega
    · intro _
      refine ⟨?_, ?_⟩
      · show u.ref.askedBy ++ [(0, ((u.ctl 0).atJoin (M.code txt)).reg 0)] = [(0, 0)]
        rw [(hbaseCorr (Or.inr hpc)).1, hregA0]
        rfl
      · show u.ref.asked ++ [((u.ctl 0).atJoin (M.code txt)).reg 0] = [0]
        rw [(hbaseCorr (Or.inr hpc)).2.1, hregA0]
        rfl
    · exact htakenLe
    · exact hmsgMem
    · intro hbad
      rcases hbad with hbad | hbad
      · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = 8 at hbad
        rw [haj.1, hpc] at hbad
        omega
      · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = 9 at hbad
        rw [haj.1, hpc] at hbad
        omega
    · simp only [hregA0, visibleTo, Instr.readsArrival]
    · refine Or.inl ⟨h.dur (.ask 0) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.ask 0)), h.timingCell (u.ref.dom 0),
        h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.ask 0)
          (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code txt)).next) (.ask 0)), ?_, hpc⟩
      simp only [hregA0, visibleTo, Instr.readsArrival]
  · cases hexec
    have hnew : ∀ m, newestReceived u.ref 0
        (((u.ctl 0).atJoin (M.code txt)).reg 0) = some m →
        m.qid = 0 ∧ m.label = 0 ∧ m.payload < 2 ^ 64 ∧ (0, m) ∈ u.ref.received := by
      intro m hm
      rw [hregA0] at hm
      obtain ⟨hmem, hqid⟩ := newestReceived_some_mem hm
      obtain ⟨-, hlab, hpay⟩ := href.2.2.2.2.2.2.2.2.2.2.2.1 (0, m) hmem
      exact ⟨hqid, hlab, hpay, hmem⟩
    set d := h.dur (.take 1 0) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.take 1 0)) with hd
    set cell := h.timingCell (u.ref.dom 0) with hcell
    set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.take 1 0)
      (touchOf (u.ctl 0)
        ({ ((u.ctl 0).atJoin (M.code txt)) with
          msg := upd ((u.ctl 0).atJoin (M.code txt)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (M.code txt)).reg 0)),
          msgLab := upd ((u.ctl 0).atJoin (M.code txt)).msgLab 1
            (joinLabel (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
              ((newestReceived u.ref 0 (((u.ctl 0).atJoin (M.code txt)).reg 0)).elim 0
                Msg.label)) ((u.ctl 0).atJoin (M.code txt)).ctlLab),
          taken := upd ((u.ctl 0).atJoin (M.code txt)).taken 1
            u.ref.received.length,
          pc := ((u.ctl 0).atJoin (M.code txt)).pc + 1 }) (.take 1 0)) with hw
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      Or.inr (Or.inl ⟨d, cell, w, ?_, hpc⟩),
      allowed_emit_sess (u := u) ?_⟩
    · exact sessRefInv_tick href _ _ true
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = 7
      rw [haj.1, hpc]
    · intro c hcne
      simp only [upd, hcne, ↓reduceIte]
      exact hpcOther c hcne
    · refine ⟨fun r hr => by
        show ((u.ctl 0).atJoin (M.code txt)).reg r = 0
        rw [hregA r]; exact hregInv r hr,
        by show ((u.ctl 0).atJoin (M.code txt)).reg 2 < 2 ^ 64
           rw [hregA 2]; exact hreg2Inv,
        fun r => by show ((u.ctl 0).atJoin (M.code txt)).lab r = 0
                    rw [hlabA r]; exact hlabInv r,
        fun r => by show ((u.ctl 0).atJoin (M.code txt)).rel r = false
                    rw [hrelA r]; exact hrelInv r,
        fun r => by show ((u.ctl 0).atJoin (M.code txt)).cap r = noCap
                    rw [haj.2.2.2.2.1 r]; exact hcapInv r,
        fun r => hcapLabInv r,
        fun r => by
          by_cases hr1 : r = 1
          · subst hr1
            show upd ((u.ctl 0).atJoin (M.code txt)).msgLab 1
                (joinLabel (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
                  ((newestReceived u.ref 0 (((u.ctl 0).atJoin (M.code txt)).reg 0)).elim 0
                    Msg.label)) ((u.ctl 0).atJoin (M.code txt)).ctlLab) 1 = 0
            rw [updAtSelf, hlabA0, hctlLabA]
            cases hnr : newestReceived u.ref 0 (((u.ctl 0).atJoin (M.code txt)).reg 0) with
            | none => rfl
            | some m =>
              simp only [hnr, joinLabel, Nat.zero_or, Nat.or_zero]
              exact (hnew m hnr).2.1
          · show upd ((u.ctl 0).atJoin (M.code txt)).msgLab 1
                (joinLabel (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
                  ((newestReceived u.ref 0 (((u.ctl 0).atJoin (M.code txt)).reg 0)).elim 0
                    Msg.label)) ((u.ctl 0).atJoin (M.code txt)).ctlLab) r = 0
            rw [updAtOther _ _ hr1]
            exact hmsgLabInv r,
        haj.2.2.2.2.2.2,
        fun r hr => by
          show upd ((u.ctl 0).atJoin (M.code txt)).msg 1
              (newestReceived u.ref 0 (((u.ctl 0).atJoin (M.code txt)).reg 0)) r = none
          rw [updAtOther _ _ hr, hmsgA r]
          exact hmsgInv r hr,
        fun m hm => by
          have hm2 : newestReceived u.ref 0
              (((u.ctl 0).atJoin (M.code txt)).reg 0) = some m :=
            hm
          exact ⟨(hnew m hm2).1, (hnew m hm2).2.1, (hnew m hm2).2.2.1⟩,
        fun r hr => by
          show upd ((u.ctl 0).atJoin (M.code txt)).taken 1 u.ref.received.length r = 0
          rw [updAtOther _ _ hr]
          exact htakenInv r hr⟩
    · intro hbad
      rcases hbad with hbad | hbad
      · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = 4 at hbad
        rw [haj.1, hpc] at hbad
        omega
      · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = 5 at hbad
        rw [haj.1, hpc] at hbad
        omega
    · intro hle
      have hle2 : 6 ≤ ((u.ctl 0).atJoin (M.code txt)).pc + 1 := hle
      rw [haj.1] at hle2
      exact haftInv (by omega)
    · show u.ref.received.length ≤ u.ref.received.length
      exact Nat.le_refl _
    · intro m hm
      have hm2 : newestReceived u.ref 0
          (((u.ctl 0).atJoin (M.code txt)).reg 0) = some m :=
        hm
      exact (hnew m hm2).2.2.2
    · intro hbad
      rcases hbad with hbad | hbad
      · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = 8 at hbad
        rw [haj.1, hpc] at hbad
        omega
      · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = 9 at hbad
        rw [haj.1, hpc] at hbad
        omega
    · simp only [visibleTo, Instr.readsArrival]
    · refine Or.inr (Or.inl ⟨d, cell, w, ?_, hpc⟩)
      simp only [visibleTo, Instr.readsArrival]
  · cases hexec
    have hlab2 : joinLabel (joinLabel
        ((((u.ctl 0).atJoin (M.code txt)).msg 1).elim 0 Msg.label)
        (((u.ctl 0).atJoin (M.code txt)).msgLab 1))
        (((u.ctl 0).atJoin (M.code txt)).ctlLab) = 0 := by
      have hml : ((u.ctl 0).atJoin (M.code txt)).msgLab 1 = 0 := hmsgLabInv 1
      cases hm1 : ((u.ctl 0).atJoin (M.code txt)).msg 1 with
      | none =>
        simp only [hm1, Option.elim_none, hml, hctlLabA, joinLabel, Nat.or_zero]
      | some m =>
        have hmprop := hmsg1Inv m (by rw [← hmsgA 1]; exact hm1)
        simp only [hm1, Option.elim_some, hmprop.2.1, hml, hctlLabA, joinLabel,
          Nat.or_zero]
    set d := h.dur (.msgPayload 2 1) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.msgPayload 2 1)) with hd
    set cell := h.timingCell (u.ref.dom 0) with hcell
    set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.msgPayload 2 1)
      (touchOf (u.ctl 0)
        ((((u.ctl 0).atJoin (M.code txt)).set 2
          ((((u.ctl 0).atJoin (M.code txt)).msg 1).elim 0 Msg.payload)
          (joinLabel (joinLabel
            ((((u.ctl 0).atJoin (M.code txt)).msg 1).elim 0 Msg.label)
            (((u.ctl 0).atJoin (M.code txt)).msgLab 1))
            (((u.ctl 0).atJoin (M.code txt)).ctlLab))).next) (.msgPayload 2 1)) with hw
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      Or.inr (Or.inr (Or.inl ⟨d, cell, w, ?_, hpc⟩)),
      allowed_emit_sess (u := u) ?_⟩
    · exact sessRefInv_tick href _ _ false
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = 8
      rw [haj.1, hpc]
    · intro c hcne
      simp only [upd, hcne, ↓reduceIte]
      exact hpcOther c hcne
    · refine ⟨fun r hr => by
        by_cases hr2 : r = 2
        · subst hr2
          exact absurd rfl hr
        · show upd ((u.ctl 0).atJoin (M.code txt)).reg 2
              ((((u.ctl 0).atJoin (M.code txt)).msg 1).elim 0 Msg.payload % 2 ^ 64) r = 0
          rw [updAtOther _ _ hr2, hregA r]
          exact hregInv r hr,
        Nat.mod_lt _ (pow_pos (show (0 : Nat) < 2 by omega) 64),
        fun r => by
          by_cases hr2 : r = 2
          · subst hr2
            show upd ((u.ctl 0).atJoin (M.code txt)).lab 2
                (joinLabel (joinLabel
                  ((((u.ctl 0).atJoin (M.code txt)).msg 1).elim 0 Msg.label)
                  (((u.ctl 0).atJoin (M.code txt)).msgLab 1))
                  (((u.ctl 0).atJoin (M.code txt)).ctlLab)) 2 = 0
            rw [updAtSelf]
            exact hlab2
          · show upd ((u.ctl 0).atJoin (M.code txt)).lab 2
                (joinLabel (joinLabel
                  ((((u.ctl 0).atJoin (M.code txt)).msg 1).elim 0 Msg.label)
                  (((u.ctl 0).atJoin (M.code txt)).msgLab 1))
                  (((u.ctl 0).atJoin (M.code txt)).ctlLab)) r = 0
            rw [updAtOther _ _ hr2, hlabA r]
            exact hlabInv r,
        fun r => by
          by_cases hr2 : r = 2
          · subst hr2
            show upd ((u.ctl 0).atJoin (M.code txt)).rel 2 false 2 = false
            rw [updAtSelf]
          · show upd ((u.ctl 0).atJoin (M.code txt)).rel 2 false r = false
            rw [updAtOther _ _ hr2, hrelA r]
            exact hrelInv r,
        fun r => by
          show ((u.ctl 0).atJoin (M.code txt)).cap r = noCap
          rw [haj.2.2.2.2.1 r]; exact hcapInv r,
        fun r => hcapLabInv r, fun r => hmsgLabInv r, haj.2.2.2.2.2.2,
        fun r hr => by
          show ((u.ctl 0).atJoin (M.code txt)).msg r = none
          rw [hmsgA r]; exact hmsgInv r hr,
        fun m hm => hmsg1Inv m (by rw [← hmsgA 1]; exact hm),
        fun r hr => htakenInv r hr⟩
    · intro hbad
      rcases hbad with hbad | hbad
      · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = 4 at hbad
        rw [haj.1, hpc] at hbad
        omega
      · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = 5 at hbad
        rw [haj.1, hpc] at hbad
        omega
    · intro hle
      have hle2 : 6 ≤ ((u.ctl 0).atJoin (M.code txt)).pc + 1 := hle
      rw [haj.1] at hle2
      exact haftInv (by omega)
    · exact htakenLe
    · exact hmsgMem
    · intro _
      show (((u.ctl 0).atJoin (M.code txt)).msg 1).elim 0 Msg.payload % 2 ^ 64 =
        (((u.ctl 0).atJoin (M.code txt)).msg 1).elim 0 Msg.payload
      cases hm1 : ((u.ctl 0).atJoin (M.code txt)).msg 1 with
      | none =>
        simp only [hm1, Option.elim_none]
      | some m =>
        have hmprop := hmsg1Inv m (by rw [← hmsgA 1]; exact hm1)
        simp only [hm1, Option.elim_some]
        exact Nat.mod_eq_of_lt hmprop.2.2
    · simp only [visibleTo, Instr.readsArrival]
    · refine Or.inr (Or.inr (Or.inl ⟨d, cell, w, ?_, hpc⟩))
      simp only [visibleTo, Instr.readsArrival]
  · cases hexec
    have hreg2eq : (u.ctl 0).reg 2 = ((u.ctl 0).msg 1).elim 0 Msg.payload :=
      hsendCorr (Or.inl hpc)
    set d := h.dur (.send 0 2 0 0 false none)
      (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.send 0 2 0 0 false none)) with hd
    set cell := h.timingCell (u.ref.dom 0) with hcell
    set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 2 0 0 false none)
      (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code txt)).next)
        (.send 0 2 0 0 false none)) with hw
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨(u.ctl 0).reg 2, d, cell, w, ?_, hpc, hreg2Inv⟩))),
      allowed_emit_sess (u := u) ?_⟩
    · show SessRefInv (Step.apply u.ref (.tick 0 _ false))
      exact sessRefInv_tick href _ _ false
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = 9
      rw [haj.1, hpc]
    · intro c hcne
      simp only [upd, hcne, ↓reduceIte]
      exact hpcOther c hcne
    · refine ⟨fun r hr => by
        show ((u.ctl 0).atJoin (M.code txt)).reg r = 0
        rw [hregA r]; exact hregInv r hr,
        by show ((u.ctl 0).atJoin (M.code txt)).reg 2 < 2 ^ 64
           rw [hregA 2]; exact hreg2Inv,
        fun r => by show ((u.ctl 0).atJoin (M.code txt)).lab r = 0
                    rw [hlabA r]; exact hlabInv r,
        fun r => by show ((u.ctl 0).atJoin (M.code txt)).rel r = false
                    rw [hrelA r]; exact hrelInv r,
        fun r => by show ((u.ctl 0).atJoin (M.code txt)).cap r = noCap
                    rw [haj.2.2.2.2.1 r]; exact hcapInv r,
        fun r => hcapLabInv r, fun r => hmsgLabInv r, haj.2.2.2.2.2.2,
        fun r hr => by show ((u.ctl 0).atJoin (M.code txt)).msg r = none
                       rw [hmsgA r]; exact hmsgInv r hr,
        fun m hm => hmsg1Inv m (by rw [← hmsgA 1]; exact hm),
        fun r hr => htakenInv r hr⟩
    · intro hbad
      rcases hbad with hbad | hbad
      · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = 4 at hbad
        rw [haj.1, hpc] at hbad
        omega
      · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = 5 at hbad
        rw [haj.1, hpc] at hbad
        omega
    · intro hle
      have hle2 : 6 ≤ ((u.ctl 0).atJoin (M.code txt)).pc + 1 := hle
      rw [haj.1] at hle2
      exact haftInv (by omega)
    · exact htakenLe
    · exact hmsgMem
    · intro _
      show ((u.ctl 0).atJoin (M.code txt)).reg 2 =
        (((u.ctl 0).atJoin (M.code txt)).msg 1).elim 0 Msg.payload
      rw [hregA 2, hmsgA 1]
      exact hreg2eq
    · have hlabA2 : ((u.ctl 0).atJoin (M.code txt)).lab 2 = 0 := by
        rw [hlabA 2]; exact hlabInv 2
      have hrelA2 : ((u.ctl 0).atJoin (M.code txt)).rel 2 = false := by
        rw [hrelA 2]; exact hrelInv 2
      simp only [hregA0, hlabA0, hlabA2, hrelA2, hctlLabA, Bool.false_and, Bool.false_eq_true,
        authMsg, ↓reduceIte, joinLabel_zero_zero, hregA 2, visibleTo, Instr.readsArrival]
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨(u.ctl 0).reg 2, d, cell, w, ?_, hpc, hreg2Inv⟩)))
      have hlabA2 : ((u.ctl 0).atJoin (M.code txt)).lab 2 = 0 := by
        rw [hlabA 2]; exact hlabInv 2
      have hrelA2 : ((u.ctl 0).atJoin (M.code txt)).rel 2 = false := by
        rw [hrelA 2]; exact hrelInv 2
      simp only [hregA0, hlabA0, hlabA2, hrelA2, hctlLabA, Bool.false_and, Bool.false_eq_true,
        authMsg, ↓reduceIte, joinLabel_zero_zero, hregA 2, visibleTo, Instr.readsArrival]
  · cases hexec
    set d := h.dur (.jump 6) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.jump 6)) with hd
    set cell := h.timingCell (u.ref.dom 0) with hcell
    set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump 6)
      (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (M.code txt)) with pc := 6 })
        (.jump 6)) with hw
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w, ?_, hpc⟩)))),
      allowed_emit_sess (u := u) ?_⟩
    · exact sessRefInv_tick href _ _ false
    · refine Or.inr (Or.inr (Or.inl ?_))
      rfl
    · intro c hcne
      simp only [upd, hcne, ↓reduceIte]
      exact hpcOther c hcne
    · exact sessCtlInv_atJoin hctlInvFull (M.code txt)
    · intro hbad
      rcases hbad with hbad | hbad
      · change (6 : Nat) = 4 at hbad
        omega
      · change (6 : Nat) = 5 at hbad
        omega
    · intro hle
      exact haftInv (by omega)
    · exact htakenLe
    · exact hmsgMem
    · intro hbad
      rcases hbad with hbad | hbad
      · change (6 : Nat) = 8 at hbad
        omega
      · change (6 : Nat) = 9 at hbad
        omega
    · simp only [visibleTo, Instr.readsArrival]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w, ?_, hpc⟩))))
      simp only [visibleTo, Instr.readsArrival]

end Gabbro.Core.Goal.M1.Session
