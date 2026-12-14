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

/-- An answer `newestReceived` returns was received, for the question asked. -/
theorem newestReceived_some_mem {s : State} {c : Ctx} {q : Nat} {m : Msg}
    (h : newestReceived s c q = some m) : (c, m) ∈ s.received ∧ m.qid = q := by
  obtain ⟨p, hget, hpm⟩ := Option.map_eq_some.mp h
  have hmem : p ∈ (s.received.filter (fun p => decide (p.1 = c ∧ p.2.qid = q))).getLast? := by
    rw [hget]
    simp only [Option.mem_some]
  obtain ⟨hne, rfl⟩ := List.mem_getLast?_eq_getLast hmem
  have hlast := List.getLast_mem hne
  rw [List.mem_filter] at hlast
  obtain ⟨hrec, hdec⟩ := hlast
  simp only [decide_eq_true_eq] at hdec
  refine ⟨?_, ?_⟩
  · rw [← hpm]
    exact hrec
  · rw [← hpm]
    exact hdec.2

/-- No context has ended in an invariant state with context `0` started, so no run is
    final there. -/
theorem not_codeFinal_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {u : CSys} (hu : InoutInv base u) :
    ¬ CodeFinal (M.decl txt) u := by
  intro hfin
  have hended := hfin 0 (by rw [hu.1.1 0]) (F.outsideF 0)
  rw [hu.1.2.1 0] at hended
  cases hended

/-- Step classification for the ask-once family over machine A. -/
theorem cstep_inout_class {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : InoutInv base u) {e : Option CEv} {v : CSys}
    (hstep : CStep (M.code txt) (M.decl txt) h u e v) :
    InoutInv base v ∧ @InoutEvForm base u e ∧ (∀ st ∈ CEv.emit e, AllowedStepInout st) := by
  obtain ⟨href, hpcInv, hpcOther, hctlInv, hbaseCorr, haftInv, htakenLe, hmsgMem,
    hsendCorr⟩ := hu
  obtain ⟨hregInv, hreg2Inv, hlabInv, hrelInv, hcapInv, hcapLabInv, hmsgLabInv, hctlInv0,
    hmsgInv, hmsg1Inv, htakenInv⟩ := hctlInv
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := inout_ctx_eq_zero ⟨href, hpcInv, hpcOther, hctlInv, hbaseCorr, haftInv,
      htakenLe, hmsgMem, hsendCorr⟩ hstarted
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
      exact hregInv 0 (by omega)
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
        allowed_emit_inout (u := u) ?_⟩
      · rw [hregA0]
        exact inoutRefInv_tick (inoutRefInv_ask href
          ⟨(hbaseCorr hpc).2.1, (hbaseCorr hpc).1⟩) _ _ _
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
      · intro _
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
        rcases hbad with hbad | hbad <;> omega
      · simp only [hregA0, visibleTo, Instr.readsArrival]
      · refine Or.inl ⟨h.dur (.ask 0) (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.ask 0)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.ask 0)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code txt)).next) (.ask 0)), ?_, hpc⟩
        simp only [hregA0, visibleTo, Instr.readsArrival]
    · cases hexec
      have href2 : InoutRefInv (Step.apply u.ref (.tick 0 _ _)) :=
        inoutRefInv_tick href _ _ _
      have hnew : ∀ m, newestReceived u.ref 0
          (((u.ctl 0).atJoin (M.code txt)).reg 0) = some m →
          m.qid = 0 ∧ m.label = 0 ∧ m.payload < 2 ^ 64 ∧ (0, m) ∈ u.ref.received := by
        intro m hm
        rw [hregA0] at hm
        obtain ⟨hmem, hqid⟩ := newestReceived_some_mem hm
        obtain ⟨-, hlab, hpay⟩ := href.2.2.2.2.2.2.2.2.2.2.2 (0, m) hmem
        exact ⟨hqid, hlab, hpay, hmem⟩
      refine ⟨⟨href2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        Or.inr (Or.inl ⟨h.dur (.take 1 0) (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.take 1 0)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.take 1 0)
            (touchOf (u.ctl 0)
              ({ ((u.ctl 0).atJoin (M.code txt)) with
                msg := upd ((u.ctl 0).atJoin (M.code txt)).msg 1
                  (newestReceived u.ref 0 (((u.ctl 0).atJoin (M.code txt)).reg 0)),
                msgLab := upd ((u.ctl 0).atJoin (M.code txt)).msgLab 1
                  (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
                    ((u.ctl 0).atJoin (M.code txt)).ctlLab),
                taken := upd ((u.ctl 0).atJoin (M.code txt)).taken 1
                  u.ref.received.length,
                pc := ((u.ctl 0).atJoin (M.code txt)).pc + 1 }) (.take 1 0)), ?_, hpc⟩,
        allowed_emit_inout (u := u) ?_⟩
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
                (((u.ctl 0).atJoin (M.code txt)).reg 0) = some m := by
              have := hm
              rwa [updAtSelf] at this
            exact ⟨(hnew m hm2).1, (hnew m hm2).2.1, (hnew m hm2).2.2.1⟩,
          fun r hr => by
            show upd ((u.ctl 0).atJoin (M.code txt)).taken 1 u.ref.received.length r = 0
            rw [updAtOther _ _ hr]
            exact htakenInv r hr⟩
      · intro _
        omega
      · intro _
        exact haftInv (by omega)
      · show u.ref.received.length ≤ u.ref.received.length
        exact Nat.le_refl _
      · intro m hm
        have hm2 : newestReceived u.ref 0
            (((u.ctl 0).atJoin (M.code txt)).reg 0) = some m := by
          rwa [updAtSelf] at hm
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
      · refine Or.inr (Or.inl ⟨h.dur (.take 1 0) (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.take 1 0)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.take 1 0)
            (touchOf (u.ctl 0)
              ({ ((u.ctl 0).atJoin (M.code txt)) with
                msg := upd ((u.ctl 0).atJoin (M.code txt)).msg 1
                  (newestReceived u.ref 0 (((u.ctl 0).atJoin (M.code txt)).reg 0)),
                msgLab := upd ((u.ctl 0).atJoin (M.code txt)).msgLab 1
                  (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
                    ((u.ctl 0).atJoin (M.code txt)).ctlLab),
                taken := upd ((u.ctl 0).atJoin (M.code txt)).taken 1
                  u.ref.received.length,
                pc := ((u.ctl 0).atJoin (M.code txt)).pc + 1 }) (.take 1 0)), ?_, hpc⟩,
        allowed_emit_inout (u := u) ?_⟩
        simp only [visibleTo, Instr.readsArrival]
    · cases hexec
      have href2 : InoutRefInv (Step.apply u.ref (.tick 0 _ _)) :=
        inoutRefInv_tick href _ _ _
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
      refine ⟨⟨href2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        Or.inr (Or.inr (Or.inl ⟨h.dur (.msgPayload 2 1)
          (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) (.msgPayload 2 1)),
          h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.msgPayload 2 1)
            (touchOf (u.ctl 0)
              ((((u.ctl 0).atJoin (M.code txt)).set 2
                ((((u.ctl 0).atJoin (M.code txt)).msg 1).elim 0 Msg.payload)
                (joinLabel (joinLabel
                  ((((u.ctl 0).atJoin (M.code txt)).msg 1).elim 0 Msg.label)
                  (((u.ctl 0).atJoin (M.code txt)).msgLab 1))
                  (((u.ctl 0).atJoin (M.code txt)).ctlLab))).next)
              (.msgPayload 2 1)), ?_, hpc⟩,
        allowed_emit_inout (u := u) ?_⟩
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
          fun r => by rw [haj.2.2.2.2.1 r]; exact hcapInv r,
          fun r => hcapLabInv r, fun r => hmsgLabInv r, haj.2.2.2.2.2.2,
          fun r hr => by rw [hmsgA r]; exact hmsgInv r hr,
          fun m hm => hmsg1Inv m (by rw [← hmsgA 1]; exact hm),
          fun r hr => htakenInv r hr⟩
      · intro _
        omega
      · intro _
        exact haftInv (by omega)
      · exact htakenLe
      · exact hmsgMem
      · intro _
        show (((u.ctl 0).atJoin (M.code txt)).msg 1).elim 0 Msg.payload % 2 ^ 64 =
          ((u.ctl 0).atJoin (M.code txt)).msg 1 |>.elim 0 Msg.payload
        cases hm1 : ((u.ctl 0).atJoin (M.code txt)).msg 1 with
        | none =>
          simp only [hm1, Option.elim_none]
        | some m =>
          have hmprop := hmsg1Inv m (by rw [← hmsgA 1]; exact hm1)
          simp only [hm1, Option.elim_some]
          exact Nat.mod_eq_of_lt hmprop.2.2
      · simp only [visibleTo, Instr.readsArrival]
      · refine Or.inr (Or.inr (Or.inl ⟨h.dur (.msgPayload 2 1)
          (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) (.msgPayload 2 1)),
          h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.msgPayload 2 1)
            (touchOf (u.ctl 0)
              ((((u.ctl 0).atJoin (M.code txt)).set 2
                ((((u.ctl 0).atJoin (M.code txt)).msg 1).elim 0 Msg.payload)
                (joinLabel (joinLabel
                  ((((u.ctl 0).atJoin (M.code txt)).msg 1).elim 0 Msg.label)
                  (((u.ctl 0).atJoin (M.code txt)).msgLab 1))
                  (((u.ctl 0).atJoin (M.code txt)).ctlLab))).next)
              (.msgPayload 2 1)), ?_, hpc⟩,
        allowed_emit_inout (u := u) ?_⟩
        simp only [visibleTo, Instr.readsArrival]
    · cases hexec
      have href2 : InoutRefInv (Step.apply (Step.apply u.ref
          (.send 0 ⟨0, 0, (u.ctl 0).reg 2⟩ 0 false none)) (.tick 0 _ _)) := by
        have hsend : Step.apply u.ref (.send 0 ⟨0, 0, (u.ctl 0).reg 2⟩ 0 false none) =
            u.ref := rfl
        rw [hsend]
        exact inoutRefInv_tick href _ _ _
      have hreg2eq : (u.ctl 0).reg 2 = ((u.ctl 0).msg 1).elim 0 Msg.payload :=
        hsendCorr (Or.inl hpc)
      refine ⟨⟨href2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨(u.ctl 0).reg 2,
          h.dur (.send 0 2 0 0 false none) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 2 0 0 false none)),
          h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 2 0 0 false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code txt)).next)
              (.send 0 2 0 0 false none)), ?_, hpc, hreg2Inv⟩)),
        allowed_emit_inout (u := u) ?_⟩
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
      · intro _
        omega
      · intro _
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
        simp only [hregA0, hlabA0, hlabA2, hrelA2, hctlLabA, Bool.false_and, authMsg,
          ↓reduceIte, joinLabel_zero_zero, hregA 2, visibleTo, Instr.readsArrival]
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨(u.ctl 0).reg 2,
          h.dur (.send 0 2 0 0 false none) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 2 0 0 false none)),
          h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 2 0 0 false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code txt)).next)
              (.send 0 2 0 0 false none)), ?_, hpc, hreg2Inv⟩)),
        allowed_emit_inout (u := u) ?_⟩
        have hlabA2 : ((u.ctl 0).atJoin (M.code txt)).lab 2 = 0 := by
          rw [hlabA 2]; exact hlabInv 2
        have hrelA2 : ((u.ctl 0).atJoin (M.code txt)).rel 2 = false := by
          rw [hrelA 2]; exact hrelInv 2
        simp only [hregA0, hlabA0, hlabA2, hrelA2, hctlLabA, Bool.false_and, authMsg,
          ↓reduceIte, joinLabel_zero_zero, hregA 2, visibleTo, Instr.readsArrival]
    · cases hexec
      have href2 : InoutRefInv (Step.apply u.ref (.tick 0 _ _)) :=
        inoutRefInv_tick href _ _ _
      refine ⟨⟨href2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.dur (.jump (base + 1))
          (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.jump (base + 1))), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump (base + 1))
            (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (M.code txt)) with pc := base + 1 })
              (.jump (base + 1))), ?_, hpc⟩))),
        allowed_emit_inout (u := u) ?_⟩
      · refine Or.inr (Or.inl ?_)
        rfl
      · intro c hcne
        simp only [upd, hcne, ↓reduceIte]
        exact hpcOther c hcne
      · exact ctlInv_atJoin hctlInv (M.code txt)
      · intro _
        omega
      · intro _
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
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.dur (.jump (base + 1))
          (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.jump (base + 1))), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump (base + 1))
            (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (M.code txt)) with pc := base + 1 })
              (.jump (base + 1))), ?_, hpc⟩))),
        allowed_emit_inout (u := u) ?_⟩
        simp only [visibleTo, Instr.readsArrival]
  | env hfin houtStep =>
    rcases outsideStep_inout_class F hf href houtStep with
      (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩)
    · subst hc0
      have href2 : InoutRefInv (Step.apply u.ref (.recv 0 m)) :=
        inoutRefInv_recv href hl hp
      refine ⟨⟨href2, hpcInv, hpcOther, hctlInv, ?_, ?_, ?_, ?_, hsendCorr⟩, ?_,
        allowed_emit_inout (u := u) ?_⟩
      · intro hbase
        have hb := hbaseCorr hbase
        exact ⟨by
          show (Step.apply u.ref (.recv 0 m)).askedBy = []
          exact hb.1, by
          show (Step.apply u.ref (.recv 0 m)).asked = []
          exact hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
      · intro _
        exact haftInv (by omega)
      · have hlen : (Step.apply u.ref (.recv 0 m)).received.length =
            u.ref.received.length + 1 := by
          simp only [Step.apply, List.length_append, List.length_cons, List.length_nil]
        omega
      · intro m' hm'
        have hmem : (0, m') ∈ u.ref.received ++ [(0, m)] := hmsgMem m' hm'
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hmem | rfl
        · exact List.mem_append_left _ hmem
        · exact List.mem_append_right _ List.mem_cons_self
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))))
    · have href2 : InoutRefInv (Step.apply u.ref .crash) := inoutRefInv_crash href
      have hctlInit : ∀ c, CtlZeroInv (Ctl.init (M.code txt) c) :=
        fun c => ctlZeroInv_init
      refine ⟨⟨href2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
        allowed_emit_inout (u := u) ?_⟩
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
        rcases hbad with hbad | hbad <;> omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · have href2 : InoutRefInv (Step.apply u.ref (.writeBack l)) :=
        inoutRefInv_writeBack href l
      refine ⟨⟨href2, hpcInv, hpcOther, hctlInv, hbaseCorr, haftInv, ?_, ?_, hsendCorr⟩,
        ?_, allowed_emit_inout (u := u) ?_⟩
      · exact htakenLe
      · exact hmsgMem
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))))
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := inout_ctx_eq_zero ⟨href, hpcInv, hpcOther, hctlInv, hbaseCorr, haftInv,
      htakenLe, hmsgMem, hsendCorr⟩ hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    refine ⟨⟨?_, hpcInv, hpcOther, hctlInv, hbaseCorr, haftInv, htakenLe, hmsgMem,
      hsendCorr⟩, ?_, allowed_emit_inout (u := u) ?_⟩
    · exact inoutRefInv_spec href 0 pcS nS (h.timingCell (u.ref.dom 0)) wS scS dsS
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨pcS, nS, h.timingCell (u.ref.dom 0), wS, scS, dsS, rfl, ?_⟩)))))))
      rw [hpcEq]
      exact hpcInv
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨pcS, nS, h.timingCell (u.ref.dom 0), wS, scS, dsS, rfl, ?_⟩)))))))
      rw [hpcEq]
      exact hpcInv
  | noise hfin htouches =>
    refine ⟨hu, ?_, allowed_emit_inout (u := u) ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, _, rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, _, rfl⟩)))))))

/-- Reachable-state classification for the ask-once family over machine A. -/
theorem a_class_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, InoutInv base s →
    ReachesBy (CStep (M.code txt) (M.decl txt) h) s es u →
    InoutInv base u ∧ (∀ e ∈ es, ∃ s, @InoutEvForm base s e) ∧
    (∀ st ∈ emitted CEv.emit es, AllowedStepInout st) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    refine ⟨hs, ?_, ?_⟩
    · intro e he
      cases he
    · intro st hst
      cases hst
  | cons e hstep _ ih =>
    obtain ⟨hinv, hev, hemit⟩ := cstep_inout_class F hf hc hs hstep
    obtain ⟨ihinv, ihevs, ihsteps⟩ := ih hinv
    refine ⟨ihinv, ?_, ?_⟩
    · intro e' he'
      simp only [List.mem_cons] at he'
      rcases he' with rfl | he'
      · exact ⟨_, hev⟩
      · exact ihevs e' he'
    · intro st hst
      simp only [emitted, List.flatMap_cons, List.mem_append] at hst
      rcases hst with hst | hst
      · exact hemit st hst
      · exact ihsteps st hst

/-- Reachable-state classification at `p_inout` under hardware satisfying its rows,
    for a model elaborating by `elaborateText`. -/
theorem a_class_p_inout {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_inout h) {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_inout h) (M.init p_inout) es u) :
    InoutInv 0 u ∧ (∀ e ∈ es, ∃ s, @InoutEvForm 0 s e) ∧
    (∀ st ∈ emitted CEv.emit es, AllowedStepInout st) := by
  have F := inoutFacts_p_inout hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  exact a_class_inout F hf hc (inoutInv_init F) hr

end Gabbro.Core.Goal.M1.Inout
