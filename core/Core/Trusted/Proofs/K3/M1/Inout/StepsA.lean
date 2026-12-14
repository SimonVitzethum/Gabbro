module

public import Core.Trusted.Proofs.K3.M1.Inout.RunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Step classification for the ask-once family over machine A (assignment K3-W2): from an
  invariant state, a step is the ask, take, payload read, send or jump of context `0` at
  its address, an environment receive, crash or write-back, a transient run at a body
  address, or noise; the invariant is preserved, with the address moving one body line
  on, the taken answer the newest received answer to question `0`, and register `2`
  holding its payload at the send. The five acting steps are also constructed, for the
  continuation and occurrence uses.
-/

/-- Step classification for the ask-once family over machine A. -/
theorem cstep_inout_class {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : InoutInv base u) {e : Option CEv} {v : CSys}
    (hstep : CStep (M.code txt) (M.decl txt) h u e v) :
    InoutInv base v ∧ @InoutEvForm base u e ∧ (∀ st ∈ CEv.emit e, AllowedStepInout st) := by
  have hu0 := hu
  obtain ⟨href, hpcInv, hpcOther, hctlInv, hbaseCorr, haftInv, htakenLe, hmsgMem,
    hsendCorr⟩ := hu
  obtain ⟨hregInv, hreg2Inv, hlabInv, hrelInv, hcapInv, hcapLabInv, hmsgLabInv, hctlInv0,
    hmsgInv, hmsg1Inv, htakenInv⟩ := hctlInv
  have hctlInvFull : InoutCtlInv (u.ctl 0) := ⟨hregInv, hreg2Inv, hlabInv, hrelInv,
    hcapInv, hcapLabInv, hmsgLabInv, hctlInv0, hmsgInv, hmsg1Inv, htakenInv⟩
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := inout_ctx_eq_zero hu0 hstarted
    subst hc0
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
    obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) :=
      F.instrCases _ _ hinstr
    · cases hexec
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        Or.inl ⟨h.dur (.ask 0) (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.ask 0)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.ask 0)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code txt)).next) (.ask 0)), ?_, hpc⟩,
        allowed_emit_inout (base := base) (u := u) ?_⟩
      · rw [hregA0]
        exact inoutRefInv_tick (inoutRefInv_ask href
          ⟨(hbaseCorr hpc).2.1, (hbaseCorr hpc).1⟩) _ _ false
      · refine Or.inr (Or.inl ?_)
        show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 1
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
        change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base at hbad
        rw [haj.1, hpc] at hbad
        omega
      · intro _
        refine ⟨?_, ?_⟩
        · show u.ref.askedBy ++ [(0, ((u.ctl 0).atJoin (M.code txt)).reg 0)] = [(0, 0)]
          rw [(hbaseCorr hpc).1, hregA0]
          rfl
        · show u.ref.asked ++ [((u.ctl 0).atJoin (M.code txt)).reg 0] = [0]
          rw [(hbaseCorr hpc).2.1, hregA0]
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
        obtain ⟨-, hlab, hpay⟩ := href.2.2.2.2.2.2.2.2.2.2.2 (0, m) hmem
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
              (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
                ((u.ctl 0).atJoin (M.code txt)).ctlLab),
            taken := upd ((u.ctl 0).atJoin (M.code txt)).taken 1
              u.ref.received.length,
            pc := ((u.ctl 0).atJoin (M.code txt)).pc + 1 }) (.take 1 0)) with hw
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        Or.inr (Or.inl ⟨d, cell, w, ?_, hpc⟩),
        allowed_emit_inout (base := base) (u := u) ?_⟩
      · exact inoutRefInv_tick href _ _ true
      · refine Or.inr (Or.inr (Or.inl ?_))
        show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 2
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
                  (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
                    ((u.ctl 0).atJoin (M.code txt)).ctlLab) 1 = 0
              rw [updAtSelf, hlabA0, hctlLabA]
              simp only [joinLabel, Nat.or_zero]
            · show upd ((u.ctl 0).atJoin (M.code txt)).msgLab 1
                  (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
                    ((u.ctl 0).atJoin (M.code txt)).ctlLab) r = 0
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
        change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base at hbad
        rw [haj.1, hpc] at hbad
        omega
      · intro hle
        have hle2 : base + 1 ≤ ((u.ctl 0).atJoin (M.code txt)).pc + 1 := hle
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
        allowed_emit_inout (base := base) (u := u) ?_⟩
      · exact inoutRefInv_tick href _ _ false
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 3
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
        change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base at hbad
        rw [haj.1, hpc] at hbad
        omega
      · intro hle
        have hle2 : base + 1 ≤ ((u.ctl 0).atJoin (M.code txt)).pc + 1 := hle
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
        allowed_emit_inout (base := base) (u := u) ?_⟩
      · show InoutRefInv (Step.apply u.ref (.tick 0 _ false))
        exact inoutRefInv_tick href _ _ false
      · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 4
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
        change ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base at hbad
        rw [haj.1, hpc] at hbad
        omega
      · intro hle
        have hle2 : base + 1 ≤ ((u.ctl 0).atJoin (M.code txt)).pc + 1 := hle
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
      set d := h.dur (.jump (base + 1)) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.jump (base + 1))) with hd
      set cell := h.timingCell (u.ref.dom 0) with hcell
      set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump (base + 1))
        (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (M.code txt)) with pc := base + 1 })
          (.jump (base + 1))) with hw
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w, ?_, hpc⟩)))),
        allowed_emit_inout (base := base) (u := u) ?_⟩
      · exact inoutRefInv_tick href _ _ false
      · refine Or.inr (Or.inl ?_)
        rfl
      · intro c hcne
        simp only [upd, hcne, ↓reduceIte]
        exact hpcOther c hcne
      · exact ctlInv_atJoin ⟨hregInv, hreg2Inv, hlabInv, hrelInv, hcapInv, hcapLabInv,
          hmsgLabInv, hctlInv0, hmsgInv, hmsg1Inv, htakenInv⟩ (M.code txt)
      · intro hbad
        change base + 1 = base at hbad
        omega
      · intro hle
        have hle2 : base + 1 ≤ base + 1 := hle
        exact haftInv (by omega)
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
  | env hfin houtStep =>
    rcases outsideStep_inout_class F hf href houtStep with
      (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩)
    · subst hc0
      have href2 : InoutRefInv (Step.apply u.ref (.recv 0 m)) :=
        inoutRefInv_recv href hl hp
      refine ⟨⟨href2, hpcInv, hpcOther, hctlInvFull, ?_, ?_, ?_, ?_, hsendCorr⟩, ?_,
        allowed_emit_inout (base := base) (u := u) ?_⟩
      · intro hbase
        have hb := hbaseCorr hbase
        exact ⟨by
          show (Step.apply u.ref (.recv 0 m)).askedBy = []
          exact hb.1, by
          show (Step.apply u.ref (.recv 0 m)).asked = []
          exact hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
      · intro hle
        exact haftInv hle
      · have hlen : (Step.apply u.ref (.recv 0 m)).received.length =
            u.ref.received.length + 1 := by
          simp only [Step.apply, List.length_append, List.length_cons, List.length_nil]
        show (u.ctl 0).taken 1 ≤ (Step.apply u.ref (.recv 0 m)).received.length
        omega
      · intro m' hm'
        exact List.mem_append_left _ (hmsgMem m' hm')
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))))
    · have href2 : InoutRefInv (Step.apply u.ref .crash) := inoutRefInv_crash href
      have hctlInit : ∀ c, CtlZeroInv (Ctl.init (M.code txt) c) :=
        fun c => ctlZeroInv_init
      refine ⟨⟨href2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
        allowed_emit_inout (base := base) (u := u) ?_⟩
      · refine Or.inl ?_
        show (Ctl.init (M.code txt) 0).pc = base
        simp only [Ctl.init, F.entryEq 0]
      · intro c _
        refine ⟨?_, hctlInit c⟩
        show (Ctl.init (M.code txt) c).pc = base
        simp only [Ctl.init, F.entryEq c]
      · refine ⟨fun r _ => rfl, pow_pos (show (0 : Nat) < 2 by omega) 64, fun _ => rfl,
          fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun r _ => rfl,
          ?_, fun r _ => rfl⟩
        intro m hm
        change (Ctl.init (M.code txt) 0).msg 1 = some m at hm
        simp only [Ctl.init] at hm
        cases hm
      · intro _
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · intro hle
        change base + 1 ≤ (Ctl.init (M.code txt) 0).pc at hle
        have hpcv : (Ctl.init (M.code txt) 0).pc = base := by
          simp only [Ctl.init, F.entryEq 0]
        omega
      · exact Nat.zero_le _
      · intro m hm
        change (Ctl.init (M.code txt) 0).msg 1 = some m at hm
        simp only [Ctl.init] at hm
        cases hm
      · intro hbad
        have hpcv : (Ctl.init (M.code txt) 0).pc = base := by
          simp only [Ctl.init, F.entryEq 0]
        rcases hbad with hbad | hbad
        · change (Ctl.init (M.code txt) 0).pc = base + 3 at hbad
          omega
        · change (Ctl.init (M.code txt) 0).pc = base + 4 at hbad
          omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · have href2 : InoutRefInv (Step.apply u.ref (.writeBack l)) :=
        inoutRefInv_writeBack href l
      refine ⟨⟨href2, hpcInv, hpcOther, hctlInvFull, hbaseCorr, haftInv, ?_, ?_, hsendCorr⟩,
        ?_, allowed_emit_inout (base := base) (u := u) ?_⟩
      · exact htakenLe
      · exact hmsgMem
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))))
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := inout_ctx_eq_zero hu0 hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    refine ⟨⟨?_, hpcInv, hpcOther, hctlInvFull, hbaseCorr, haftInv, htakenLe, hmsgMem,
      hsendCorr⟩, ?_, allowed_emit_inout (base := base) (u := u) ?_⟩
    · exact inoutRefInv_spec href 0 pcS nS (h.timingCell (u.ref.dom 0)) wS scS dsS
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨pcS, nS, h.timingCell (u.ref.dom 0), wS, scS, dsS, rfl, ?_⟩))))))))
      rw [hpcEq]
      exact hpcInv
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨pcS, nS, h.timingCell (u.ref.dom 0), wS, scS, dsS, rfl, ?_⟩))))))))
      rw [hpcEq]
      exact hpcInv
  | noise hfin htouches =>
    refine ⟨hu0, ?_, allowed_emit_inout (base := base) (u := u) ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, _, rfl⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, _, rfl⟩))))))))
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

end Gabbro.Core.Goal.M1.Inout
