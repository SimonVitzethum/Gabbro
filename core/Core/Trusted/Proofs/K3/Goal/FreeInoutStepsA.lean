module

public import Core.Trusted.Proofs.K3.Goal.FreeInoutRunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Step classification for the ask-once family over machine A from a free start: from a
  free-start invariant state, a step is the ask of the free entry register `0`, the take,
  payload read, send or jump of context `0` at its address, an environment receive, crash
  or write-back, a transient run at a body address, or noise.
-/

/-- Setting register `2` (the payload read) leaves register `0` (the asked question)
    unchanged. -/
theorem reg0_set_two {l : Ctl} {v lb q : Nat} (hq : l.reg 0 = q) :
    ((l.set 2 v lb).next).reg 0 = q := by
  show upd l.reg 2 (v % 2 ^ 64) 0 = q
  have h02 : (0 : Reg) ≠ 2 := by decide
  rw [updAtOther _ _ h02]
  exact hq

/-- Step classification, acting case, for the ask-once family from a free start. -/
theorem cstep_inout_act_free {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : InoutInvFree base u) {i : Instr} {r : Option Step} {l : Ctl}
    (hout : (M.decl txt).outside 0 = false) (hstarted : u.ref.started 0 = true)
    (hended : u.ref.ended 0 = false)
    (hinstr : (M.code txt).instr (u.ctl 0).pc = some i)
    (hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
      (h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i))
      u.wallTimeline i r l) :
    InoutInvFree base ⟨Step.apply (applyOpt u.ref r) (.tick 0
        (h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i)) i.readsArrival),
      upd u.ctl 0 l,
      upd u.uarch (h.timingCell (u.ref.dom 0))
        (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) i (touchOf (u.ctl 0) l i)),
      u.timeline ++ [(0, (applyOpt u.ref r).dom 0,
        h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i))]⟩ ∧
    @InoutEvFormFree base u (some (.act 0 r (visibleTo u.ref r)
      (h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i))
      (h.timingCell (u.ref.dom 0))
      (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) i (touchOf (u.ctl 0) l i))
      i.readsArrival)) ∧
    (∀ st ∈ CEv.emit (some (.act 0 r (visibleTo u.ref r)
      (h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i))
      (h.timingCell (u.ref.dom 0))
      (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) i (touchOf (u.ctl 0) l i))
      i.readsArrival)), AllowedStepInoutFree st) := by
  have hu0 := hu
  obtain ⟨href, hpcInv, hpcOther, hctlInv, hbaseCorr, haftInv, htakenLe, hmsgMem,
    hsendCorr⟩ := hu
  obtain ⟨hlabInv, hrelInv, hcapLabInv, hmsgLabInv, hctlInv0, hmsgInv, hmsg1Inv,
    htakenInv⟩ := hctlInv
  have hctlInvFull : InoutCtlInvFree (u.ctl 0) := ⟨hlabInv, hrelInv, hcapLabInv,
    hmsgLabInv, hctlInv0, hmsgInv, hmsg1Inv, htakenInv⟩
  have haj := ctl_atJoin_fields hctlInv0 (M.code txt)
  have hregA : ∀ r, ((u.ctl 0).atJoin (M.code txt)).reg r = (u.ctl 0).reg r := haj.2.1
  have hlabA : ∀ r, ((u.ctl 0).atJoin (M.code txt)).lab r = (u.ctl 0).lab r := haj.2.2.1
  have hrelA : ∀ r, ((u.ctl 0).atJoin (M.code txt)).rel r = (u.ctl 0).rel r :=
    haj.2.2.2.1
  have hmsgA : ∀ r, ((u.ctl 0).atJoin (M.code txt)).msg r = (u.ctl 0).msg r :=
    haj.2.2.2.2.2.1
  have hlabA0 : ((u.ctl 0).atJoin (M.code txt)).lab 0 = 0 := by
    rw [hlabA 0]
    exact hlabInv 0
  have hctlLabA : ((u.ctl 0).atJoin (M.code txt)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
  obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) :=
    F.instrCases _ _ hinstr
  · cases hexec
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      Or.inl ⟨((u.ctl 0).atJoin (M.code txt)).reg 0,
        h.dur (.ask 0) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.ask 0)), h.timingCell (u.ref.dom 0),
        h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.ask 0)
          (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code txt)).next) (.ask 0)), ?_, hpc⟩,
      allowed_emit_inout_free (base := base) (u := u) ?_⟩
    · exact inoutRefInvFree_tick (inoutRefInvFree_ask href
        ⟨(hbaseCorr hpc).2.1, (hbaseCorr hpc).1⟩) _ _ false
    · refine Or.inr (Or.inl ?_)
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 1
      rw [haj.1, hpc]
    · intro c hcne
      simp only [upd, hcne, ↓reduceIte]
      exact hpcOther c hcne
    · refine ⟨fun r => by
        show ((u.ctl 0).atJoin (M.code txt)).lab r = 0
        rw [hlabA r]; exact hlabInv r,
        fun r => by show ((u.ctl 0).atJoin (M.code txt)).rel r = false
                    rw [hrelA r]; exact hrelInv r,
        fun r => hcapLabInv r, fun r => hmsgLabInv r, haj.2.2.2.2.2.2,
        fun r hr => by show ((u.ctl 0).atJoin (M.code txt)).msg r = none
                       rw [hmsgA r]; exact hmsgInv r hr,
        fun m hm => hmsg1Inv m (by rw [← hmsgA 1]; exact hm),
        fun r hr => htakenInv r hr⟩
    · intro hbad
      change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base at hbad
      rw [haj.1, hpc] at hbad
      omega
    · intro _
      refine ⟨((u.ctl 0).atJoin (M.code txt)).reg 0, ?_, ?_, rfl⟩
      · show u.ref.asked ++ [((u.ctl 0).atJoin (M.code txt)).reg 0] =
          [((u.ctl 0).atJoin (M.code txt)).reg 0]
        rw [(hbaseCorr hpc).2.1]
        rfl
      · show u.ref.askedBy ++ [(0, ((u.ctl 0).atJoin (M.code txt)).reg 0)] =
          [(0, ((u.ctl 0).atJoin (M.code txt)).reg 0)]
        rw [(hbaseCorr hpc).1]
        rfl
    · exact htakenLe
    · exact hmsgMem
    · intro hbad
      rcases hbad with hbad | hbad
      · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 3 at hbad
        rw [haj.1, hpc] at hbad
        omega
      · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 4 at hbad
        rw [haj.1, hpc] at hbad
        omega
    · simp only [visibleTo, Instr.readsArrival]
    · refine Or.inl ⟨((u.ctl 0).atJoin (M.code txt)).reg 0,
        h.dur (.ask 0) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.ask 0)), h.timingCell (u.ref.dom 0),
        h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.ask 0)
          (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code txt)).next) (.ask 0)), ?_, hpc⟩
      simp only [visibleTo, Instr.readsArrival]
  · cases hexec
    have hnew : ∀ m, newestReceived u.ref 0
        (((u.ctl 0).atJoin (M.code txt)).reg 0) = some m →
        m.label = 0 ∧ m.payload < 2 ^ 64 ∧ (0, m) ∈ u.ref.received := by
      intro m hm
      obtain ⟨hmem, -⟩ := newestReceived_some_mem hm
      obtain ⟨-, hlab, hpay⟩ := href.2.2.2.2.2.2.2.2.2.2.2.1 (0, m) hmem
      exact ⟨hlab, hpay, hmem⟩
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
      allowed_emit_inout_free (base := base) (u := u) ?_⟩
    · exact inoutRefInvFree_tick href _ _ true
    · refine Or.inr (Or.inr (Or.inl ?_))
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 2
      rw [haj.1, hpc]
    · intro c hcne
      simp only [upd, hcne, ↓reduceIte]
      exact hpcOther c hcne
    · refine ⟨fun r => by
        show ((u.ctl 0).atJoin (M.code txt)).lab r = 0
        rw [hlabA r]; exact hlabInv r,
        fun r => by show ((u.ctl 0).atJoin (M.code txt)).rel r = false
                    rw [hrelA r]; exact hrelInv r,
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
            | some mm => show joinLabel (joinLabel 0 mm.label) 0 = 0
                         rw [(hnew mm hnr).1]; rfl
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
        fun m hm => ⟨(hnew m hm).1, (hnew m hm).2.1⟩,
        fun r hr => by
          show upd ((u.ctl 0).atJoin (M.code txt)).taken 1 u.ref.received.length r = 0
          rw [updAtOther _ _ hr]
          exact htakenInv r hr⟩
    · intro hbad
      change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base at hbad
      rw [haj.1, hpc] at hbad
      omega
    · intro _
      obtain ⟨q, ha, hb, hc⟩ := haftInv (by omega)
      refine ⟨q, ha, hb, ?_⟩
      show ((u.ctl 0).atJoin (M.code txt)).reg 0 = q
      rw [hregA 0]
      exact hc
    · show u.ref.received.length ≤ u.ref.received.length
      exact Nat.le_refl _
    · intro m hm
      exact (hnew m hm).2.2
    · intro hbad
      rcases hbad with hbad | hbad
      · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 3 at hbad
        rw [haj.1, hpc] at hbad
        omega
      · change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 4 at hbad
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
        simp only [hm1, Option.elim_some, hmprop.1, hml, hctlLabA, joinLabel,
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
      allowed_emit_inout_free (base := base) (u := u) ?_⟩
    · exact inoutRefInvFree_tick href _ _ false
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 3
      rw [haj.1, hpc]
    · intro c hcne
      simp only [upd, hcne, ↓reduceIte]
      exact hpcOther c hcne
    · refine ⟨fun r => by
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
        fun r => hcapLabInv r, fun r => hmsgLabInv r, haj.2.2.2.2.2.2,
        fun r hr => by
          show ((u.ctl 0).atJoin (M.code txt)).msg r = none
          rw [hmsgA r]; exact hmsgInv r hr,
        fun m hm => hmsg1Inv m (by rw [← hmsgA 1]; exact hm),
        fun r hr => htakenInv r hr⟩
    · intro hbad
      change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base at hbad
      rw [haj.1, hpc] at hbad
      omega
    · intro _
      obtain ⟨q, ha, hb, hc⟩ := haftInv (by omega)
      refine ⟨q, ha, hb, ?_⟩
      exact reg0_set_two (by rw [hregA 0]; exact hc)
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
        exact Nat.mod_eq_of_lt hmprop.2
    · simp only [visibleTo, Instr.readsArrival]
    · refine Or.inr (Or.inr (Or.inl ⟨d, cell, w, ?_, hpc⟩))
      simp only [visibleTo, Instr.readsArrival]
  · cases hexec
    have hreg2eq : (u.ctl 0).reg 2 = ((u.ctl 0).msg 1).elim 0 Msg.payload :=
      hsendCorr (Or.inl hpc)
    have hv : (u.ctl 0).reg 2 < 2 ^ 64 := by
      rw [hreg2eq]
      cases hm1 : (u.ctl 0).msg 1 with
      | none =>
        simp only [hm1, Option.elim_none]
        exact pow_pos (show (0 : Nat) < 2 by omega) 64
      | some m =>
        simp only [hm1, Option.elim_some]
        exact (hmsg1Inv m hm1).2
    set d := h.dur (.send 0 2 0 0 false none)
      (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.send 0 2 0 0 false none)) with hd
    set cell := h.timingCell (u.ref.dom 0) with hcell
    set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 2 0 0 false none)
      (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code txt)).next)
        (.send 0 2 0 0 false none)) with hw
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨((u.ctl 0).atJoin (M.code txt)).reg 0,
        (u.ctl 0).reg 2, d, cell, w, ?_, hpc, hv⟩))),
      allowed_emit_inout_free (base := base) (u := u) ?_⟩
    · show InoutRefInvFree (Step.apply u.ref (.tick 0 _ false))
      exact inoutRefInvFree_tick href _ _ false
    · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 4
      rw [haj.1, hpc]
    · intro c hcne
      simp only [upd, hcne, ↓reduceIte]
      exact hpcOther c hcne
    · refine ⟨fun r => by
        show ((u.ctl 0).atJoin (M.code txt)).lab r = 0
        rw [hlabA r]; exact hlabInv r,
        fun r => by show ((u.ctl 0).atJoin (M.code txt)).rel r = false
                    rw [hrelA r]; exact hrelInv r,
        fun r => hcapLabInv r, fun r => hmsgLabInv r, haj.2.2.2.2.2.2,
        fun r hr => by show ((u.ctl 0).atJoin (M.code txt)).msg r = none
                       rw [hmsgA r]; exact hmsgInv r hr,
        fun m hm => hmsg1Inv m (by rw [← hmsgA 1]; exact hm),
        fun r hr => htakenInv r hr⟩
    · intro hbad
      change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base at hbad
      rw [haj.1, hpc] at hbad
      omega
    · intro _
      obtain ⟨q, ha, hb, hc⟩ := haftInv (by omega)
      refine ⟨q, ha, hb, ?_⟩
      show ((u.ctl 0).atJoin (M.code txt)).reg 0 = q
      rw [hregA 0]
      exact hc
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
      simp only [hlabA0, hlabA2, hrelA2, hctlLabA, Bool.false_and, Bool.false_eq_true,
        authMsg, ↓reduceIte, joinLabel_zero_zero, hregA 2, visibleTo, Instr.readsArrival]
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨((u.ctl 0).atJoin (M.code txt)).reg 0,
        (u.ctl 0).reg 2, d, cell, w, ?_, hpc, hv⟩)))
      have hlabA2 : ((u.ctl 0).atJoin (M.code txt)).lab 2 = 0 := by
        rw [hlabA 2]; exact hlabInv 2
      have hrelA2 : ((u.ctl 0).atJoin (M.code txt)).rel 2 = false := by
        rw [hrelA 2]; exact hrelInv 2
      simp only [hlabA0, hlabA2, hrelA2, hctlLabA, Bool.false_and, Bool.false_eq_true,
        authMsg, ↓reduceIte, joinLabel_zero_zero, hregA 2, visibleTo, Instr.readsArrival]
  · cases hexec
    set d := h.dur (.jump (base + 1)) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.jump (base + 1))) with hd
    set cell := h.timingCell (u.ref.dom 0) with hcell
    set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump (base + 1))
      (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (M.code txt)) with pc := base + 1 })
        (.jump (base + 1))) with hw
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w, ?_, hpc⟩)))),
      allowed_emit_inout_free (base := base) (u := u) ?_⟩
    · exact inoutRefInvFree_tick href _ _ false
    · refine Or.inr (Or.inl ?_)
      rfl
    · intro c hcne
      simp only [upd, hcne, ↓reduceIte]
      exact hpcOther c hcne
    · exact ctlInvFree_atJoin (base := base) hctlInvFull (M.code txt)
    · intro hbad
      change base + 1 = base at hbad
      omega
    · intro _
      obtain ⟨q, ha, hb, hc⟩ := haftInv (by omega)
      refine ⟨q, ha, hb, ?_⟩
      show ((u.ctl 0).atJoin (M.code txt)).reg 0 = q
      rw [hregA 0]
      exact hc
    · exact htakenLe
    · exact hmsgMem
    · intro hbad
      rcases hbad with hbad | hbad
      · change base + 1 = base + 3 at hbad
        omega
      · change base + 1 = base + 4 at hbad
        omega
    · simp only [visibleTo, Instr.readsArrival]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w, ?_, hpc⟩))))
      simp only [visibleTo, Instr.readsArrival]

end Gabbro.Core.Goal.M1.Inout
