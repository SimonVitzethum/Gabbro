module

public import Core.Trusted.Proofs.K3.M1.FamA.ProbNI
public import Core.Trusted.Proofs.K3.M1.FamA.PairHistA

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The choice correspondence for probabilistic noninterference over machine A for the F1
  family (assignment K3-W1a): choices that pick alike from paired states correspond
  probabilistically and their successors are paired.
-/
/-- Two choices from paired states that pick alike at `ℓ` correspond probabilistically,
    and their successors are paired. -/
theorem f1_choice_corrProb {code : Code} {decl : Decl} {K Ls ℓ : Nat}
    (hF : F1Facts code decl K Ls) {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    {u u' : CSys} (hpair : F1Pair (F1ZeroMsg ℓ) decl K u u') {a a' : Choice}
    (ha : CStepOrWait code decl h u a.1 a.2) (ha' : CStepOrWait code decl h u' a'.1 a'.2)
    (hpm : PickMatch ℓ a a') :
    F1ProbEvCorrOpt ℓ a.1 a'.1 ∧ F1Pair (F1ZeroMsg ℓ) decl K a.2 a'.2 := by
  obtain ⟨ea, wa⟩ := a
  obtain ⟨ea', wa'⟩ := a'
  have hpair0 := hpair
  obtain ⟨huInv, hvInv, hpCtl, hpUarch, hpTimeline, hpState⟩ := hpair
  obtain ⟨hpCells, hpWord, hpHeld, hpDom, hpEnded, hpEvents, hpElapsed, hpNonces, hpKeysU,
    hpKeysO, hpLocks, hpAsked, hpMarked, hpDurable, hpDirty, hpPrompted, hpAskedBy,
    hpLockRank, hpSecretW, hpWritten, hpStarted, hpAcqAt, hpAcqDom, hpShared, hpStartDom,
    hpNextT, hpServing, hpTicket, hpBypass, hpSince, hpRevoked, hpCreator, hpSpawner,
    hpForced, hpDurRegion, hpArchElapsed, hpReceived⟩ := hpState
  have hpCtl0 : (u.ctl 0) = (u'.ctl 0) := congrFun hpCtl 0
  have hpDom0 : u.ref.dom 0 = u'.ref.dom 0 := congrFun hpDom 0
  have hpWall : u.wallTimeline = u'.wallTimeline := by
    simp only [CSys.wallTimeline, hpTimeline]
  obtain ⟨-, -, -, -, -, -, -, huAB, huPrompted, -, -⟩ := huInv.1
  obtain ⟨-, -, -, -, -, -, -, hvAB, hvPrompted, -, -⟩ := hvInv.1
  obtain ⟨hact, -, hglitch, hpick⟩ := hpm
  rcases ha with hs | ⟨hea, hwa⟩
  · rcases ha' with hs' | ⟨hea', hwa'⟩
    · have hinvW := (cstep_f1_class hF.cases hF.entry hF.outside hc huInv hs).1
      have hinvW' := (cstep_f1_class hF.cases hF.entry hF.outside hc hvInv hs').1
      obtain ⟨e'', w'', hstep'', hpair'', he''⟩ :=
        f1_step_transform hF hc hf (ψ := F1ZeroMsg ℓ) (φ := F1ZeroMsg ℓ) (f1_zeroMsg_idem ℓ)
          (fun m => f1ZeroMsg_label (ℓ := ℓ) (m := m)) (fun m => f1ZeroMsg_qid (ℓ := ℓ) (m := m))
          (fun m hp => f1ZeroMsg_payload_lt (ℓ := ℓ) (m := m) hp) hpair0 hs
      cases hs with
      | act hf1 ho1 hs1 he1 hi1 hx1 =>
        have hc1 := f1_ctx_eq_zero huInv hs1
        subst hc1
        cases hs' with
        | act hf2 ho2 hs2 he2 hi2 hx2 =>
          have hc2 := f1_ctx_eq_zero hvInv hs2
          subst hc2
          cases hstep'' with
          | act hf3 ho3 hs3 he3 hi3 hx3 =>
            have hc3 := f1_ctx_eq_zero hvInv hs3
            subst hc3
            obtain (⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩) := hF.cases _ _ hi1
            · obtain (⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩) := hF.cases _ _ hi2
              · obtain (⟨hpc3, rfl⟩ | ⟨hpc3, rfl⟩) := hF.cases _ _ hi3
                · cases hx1
                  cases hx2
                  cases hx3
                  refine ⟨?_, ?_⟩
                  · refine Or.inr ⟨?_, ?_⟩
                    · exact he''
                    · intro c m hcontra
                      cases hcontra
                  · exact hpair''
                · have hpcEq : (u'.ctl 0).pc = K := by rw [← hpCtl0]; exact hpc1
                  exact absurd hpc3 (show ¬ (u'.ctl 0).pc = K + 1 by rw [hpcEq]; omega)
              · have hpcEq : (u'.ctl 0).pc = K := by rw [← hpCtl0]; exact hpc1
                exact absurd hpc2 (show ¬ (u'.ctl 0).pc = K + 1 by rw [hpcEq]; omega)
            · obtain (⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩) := hF.cases _ _ hi2
              · have hpcEq : (u.ctl 0).pc = K := by rw [hpCtl0]; exact hpc2
                exact absurd hpc1 (show ¬ (u.ctl 0).pc = K + 1 by rw [hpcEq]; omega)
              · obtain (⟨hpc3, rfl⟩ | ⟨hpc3, rfl⟩) := hF.cases _ _ hi3
                · have hpcEq : (u'.ctl 0).pc = K + 1 := by rw [← hpCtl0]; exact hpc1
                  exact absurd hpc3 (by rw [hpcEq]; omega)
                · cases hx1
                  cases hx2
                  cases hx3
                  refine ⟨?_, ?_⟩
                  · refine Or.inr ⟨?_, ?_⟩
                    · exact he''
                    · intro c m hcontra
                      cases hcontra
                  · exact hpair''
              | env hf3 hout3 => cases he''
              | spec hf3 ho3 hs3 he3 hpc3 hwin3 htrans3 => cases he''
              | noise hf3 ht3 => cases he''
              | glitch hf3 hcpu3 ho3 hs3 he3 =>
                rw [hc] at hcpu3
                cases hcpu3
        | env hf2 hout2 =>
          simp only [actOf, reduceCtorEq] at hact
        | spec hf2 ho2 hs2 he2 hpc2 hwin2 htrans2 =>
          simp only [actOf, reduceCtorEq] at hact
        | noise hf2 ht2 =>
          simp only [actOf, reduceCtorEq] at hact
        | glitch hf2 hcpu2 ho2 hs2 he2 =>
          rw [hc] at hcpu2
          cases hcpu2
      | env hf1 hout1 =>
        cases hs' with
        | act hf2 ho2 hs2 he2 hi2 hx2 =>
          simp only [actOf, reduceCtorEq] at hact
        | env hf2 hout2 =>
          rcases outsideStep_f1_class hF.outside huInv.1 hout1 with
            (⟨c, m, rfl, hc1, hl1, hp1⟩ | rfl | ⟨l, rfl⟩ | ⟨l, vv, rfl, hv1⟩)
          · rcases outsideStep_f1_class hF.outside hvInv.1 hout2 with
              (⟨c', mv, rfl, hc2, hl2, hp2⟩ | rfl | ⟨l', rfl⟩ | ⟨l', vv, rfl, hv2⟩)
            · have hpick2 := hpick rfl rfl
              simp only [pickOf] at hpick2
              split_ifs at hpick2 with hfl1 hfl2
              · simp only [Option.some.injEq, CEv.env.injEq, Step.recv.injEq] at hpick2
                obtain ⟨rfl, rfl, rfl⟩ := hpick2
                refine ⟨Or.inl ⟨c, m, m, rfl, rfl, rfl, rfl, fun _ => rfl, hp2⟩, ?_⟩
                refine ⟨hinvW, hinvW', ?_, hpUarch, hpTimeline, ?_⟩
                · simp only [afterOutside, hpCtl]
                · refine ⟨hpCells, hpWord, hpHeld, hpDom, hpEnded, hpEvents, hpElapsed, hpNonces,
                    hpKeysU, hpKeysO, hpLocks, hpAsked, hpMarked, hpDurable, hpDirty, ?_,
                    hpAskedBy, hpLockRank, hpSecretW, hpWritten, hpStarted, hpAcqAt, hpAcqDom,
                    hpShared, hpStartDom, hpNextT, hpServing, hpTicket, hpBypass, hpSince,
                    hpRevoked, hpCreator, hpSpawner, hpForced, hpDurRegion, hpArchElapsed, ?_⟩
                  · simp only [Step.apply, huAB, hvAB, List.not_mem_nil, ↓reduceIte, huPrompted,
                      hvPrompted]
                  · simp only [Step.apply, List.map_append, List.map_cons, List.map_nil,
                      hpReceived]
              · simp only [Option.some.injEq, CEv.env.injEq, Step.recv.injEq] at hpick2
                obtain ⟨rfl, hmEq⟩ := hpick2
                have hlabel2 : mv.label = m.label := (congrArg Msg.label hmEq).symm
                have hpos : Flows mv.label ℓ := by
                  rw [hlabel2]
                  exact hfl1
                exact absurd hpos hfl2
              · simp only [Option.some.injEq, CEv.env.injEq, Step.recv.injEq] at hpick2
                obtain ⟨rfl, hmEq⟩ := hpick2
                have hlabel2 : mv.label = m.label := (congrArg Msg.label hmEq).symm
                rename_i hfl2
                have hpos : Flows m.label ℓ := by
                  rw [← hlabel2]
                  exact hfl2
                exact absurd hpos hfl1
              · simp only [Option.some.injEq, CEv.env.injEq, Step.recv.injEq] at hpick2
                obtain ⟨rfl, hmEq⟩ := hpick2
                have hqid2 : mv.qid = m.qid := (congrArg Msg.qid hmEq).symm
                have hlabel2 : mv.label = m.label := (congrArg Msg.label hmEq).symm
                refine ⟨Or.inl ⟨c, m, mv, rfl, rfl, hqid2, hlabel2, fun hf => absurd hf hfl1,
                  hp2⟩, ?_⟩
                have hz : F1ZeroMsg ℓ mv = F1ZeroMsg ℓ m := by
                  have hnot1 : ¬ Flows mv.label ℓ := by
                    rw [hlabel2]
                    exact hfl1
                  simp only [F1ZeroMsg, if_neg hfl1, if_neg hnot1]
                  exact hmEq.symm
                refine ⟨hinvW, hinvW', ?_, hpUarch, hpTimeline, ?_⟩
                · simp only [afterOutside, hpCtl]
                · refine ⟨hpCells, hpWord, hpHeld, hpDom, hpEnded, hpEvents, hpElapsed, hpNonces,
                    hpKeysU, hpKeysO, hpLocks, hpAsked, hpMarked, hpDurable, hpDirty, ?_,
                    hpAskedBy, hpLockRank, hpSecretW, hpWritten, hpStarted, hpAcqAt, hpAcqDom,
                    hpShared, hpStartDom, hpNextT, hpServing, hpTicket, hpBypass, hpSince,
                    hpRevoked, hpCreator, hpSpawner, hpForced, hpDurRegion, hpArchElapsed, ?_⟩
                  · simp only [Step.apply, huAB, hvAB, List.not_mem_nil, ↓reduceIte, huPrompted,
                      hvPrompted]
                  · simp only [Step.apply, List.map_append, List.map_cons, List.map_nil,
                      hpReceived, hz]
            · have hpick2 := hpick rfl rfl
              simp only [pickOf] at hpick2
              try split_ifs at hpick2 <;>
                simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hpick2
            · have hpick2 := hpick rfl rfl
              simp only [pickOf] at hpick2
              try split_ifs at hpick2 <;>
                simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hpick2
            · have hftrue : h.faults = true := by
                simp only [OutsideStep] at hout2
                exact hout2.1
              have hcontra : (false : Bool) = true := hf.symm.trans hftrue
              cases hcontra
          · rcases outsideStep_f1_class hF.outside hvInv.1 hout2 with
              (⟨c', mv, rfl, hc2, hl2, hp2⟩ | rfl | ⟨l', rfl⟩ | ⟨l', vv, rfl, hv2⟩)
            · have hpick2 := hpick rfl rfl
              simp only [pickOf] at hpick2
              try split_ifs at hpick2 <;>
                simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hpick2
            · refine ⟨?_, ?_⟩
              · refine Or.inr ⟨?_, ?_⟩
                · rfl
                · intro c m hcontra
                  cases hcontra
              · refine ⟨hinvW, hinvW', rfl, hpUarch, hpTimeline, ?_⟩
                refine ⟨?_, hpDurable, rfl, hpStartDom, rfl, hpEvents, hpElapsed, hpNonces,
                  hpKeysU, hpKeysO, rfl, rfl, rfl, hpDurable, rfl, rfl, rfl, hpLockRank, ?_, ?_,
                  rfl, hpAcqAt, hpAcqDom, hpShared, hpStartDom, hpNextT, hpNextT, rfl, hpBypass,
                  rfl, hpRevoked, hpCreator, rfl, rfl, hpDurRegion, hpArchElapsed, rfl⟩
                · simp only [Step.apply]
                  rw [hpCells]
                · simp only [Step.apply, State.inDurable, hpDurRegion]
                  rw [hpSecretW]
                · simp only [Step.apply, State.inDurable, hpDurRegion]
                  rw [hpWritten]
            · have hpick2 := hpick rfl rfl
              simp only [pickOf, Option.some.injEq, CEv.env.injEq] at hpick2
              cases hpick2
            · have hftrue : h.faults = true := by
                simp only [OutsideStep] at hout2
                exact hout2.1
              have hcontra : (false : Bool) = true := hf.symm.trans hftrue
              cases hcontra
          · rcases outsideStep_f1_class hF.outside hvInv.1 hout2 with
              (⟨c', mv, rfl, hc2, hl2, hp2⟩ | rfl | ⟨l', rfl⟩ | ⟨l', vv, rfl, hv2⟩)
            · have hpick2 := hpick rfl rfl
              simp only [pickOf] at hpick2
              try split_ifs at hpick2 <;>
                simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hpick2
            · have hpick2 := hpick rfl rfl
              simp only [pickOf, Option.some.injEq, CEv.env.injEq] at hpick2
              cases hpick2
            · have hpick2 := hpick rfl rfl
              simp only [pickOf, Option.some.injEq, CEv.env.injEq, Step.writeBack.injEq] at hpick2
              obtain rfl := hpick2
              refine ⟨?_, ?_⟩
              · refine Or.inr ⟨?_, ?_⟩
                · rfl
                · intro c m hcontra
                  cases hcontra
              · refine ⟨hinvW, hinvW', ?_, hpUarch, hpTimeline, ?_⟩
                · simp only [afterOutside, hpCtl]
                · refine ⟨hpCells, hpWord, hpHeld, hpDom, hpEnded, hpEvents, hpElapsed, hpNonces,
                    hpKeysU, hpKeysO, hpLocks, hpAsked, hpMarked, ?_, ?_, hpPrompted, hpAskedBy,
                    hpLockRank, hpSecretW, hpWritten, hpStarted, hpAcqAt, hpAcqDom, hpShared,
                    hpStartDom, hpNextT, hpServing, hpTicket, hpBypass, hpSince, hpRevoked,
                    hpCreator, hpSpawner, hpForced, hpDurRegion, hpArchElapsed, hpReceived⟩
                  · simp only [Step.apply]
                    rw [hpDurable, hpWord]
                  · simp only [Step.apply]
                    rw [hpDirty]
            · have hftrue : h.faults = true := by
                simp only [OutsideStep] at hout2
                exact hout2.1
              have hcontra : (false : Bool) = true := hf.symm.trans hftrue
              cases hcontra
          · have hftrue : h.faults = true := by
              simp only [OutsideStep] at hout1
              exact hout1.1
            have hcontra : (false : Bool) = true := hf.symm.trans hftrue
            cases hcontra
        | spec hf2 ho2 hs2 he2 hpc2 hwin2 htrans2 =>
          have hpick2 := hpick rfl rfl
          simp only [pickOf] at hpick2
          rcases outsideStep_f1_class hF.outside huInv.1 hout1 with
            (⟨c, m, rfl, hc1, hl1, hp1⟩ | rfl | ⟨l, rfl⟩ | ⟨l, vv, rfl, hv1⟩)
          · simp only [pickOf] at hpick2
            try split_ifs at hpick2 <;>
              simp only [Option.some.injEq, reduceCtorEq] at hpick2
          · simp only [Option.some.injEq, reduceCtorEq] at hpick2
          · simp only [Option.some.injEq, reduceCtorEq] at hpick2
          · have hftrue : h.faults = true := by
              simp only [OutsideStep] at hout1
              exact hout1.1
            have hcontra : (false : Bool) = true := hf.symm.trans hftrue
            cases hcontra
        | noise hf2 ht2 =>
          have hpick2 := hpick rfl rfl
          simp only [pickOf] at hpick2
          rcases outsideStep_f1_class hF.outside huInv.1 hout1 with
            (⟨c, m, rfl, hc1, hl1, hp1⟩ | rfl | ⟨l, rfl⟩ | ⟨l, vv, rfl, hv1⟩)
          · simp only [pickOf] at hpick2
            try split_ifs at hpick2 <;>
              simp only [Option.some.injEq, reduceCtorEq] at hpick2
          · simp only [Option.some.injEq, reduceCtorEq] at hpick2
          · simp only [Option.some.injEq, reduceCtorEq] at hpick2
          · have hftrue : h.faults = true := by
              simp only [OutsideStep] at hout1
              exact hout1.1
            have hcontra : (false : Bool) = true := hf.symm.trans hftrue
            cases hcontra
        | glitch hf2 hcpu2 ho2 hs2 he2 =>
          rw [hc] at hcpu2
          cases hcpu2
      | spec hf1 ho1 hs1 he1 hpc1 hwin1 htrans1 =>
        have hc1 := f1_ctx_eq_zero huInv hs1
        subst hc1
        cases hs' with
        | act hf2 ho2 hs2 he2 hi2 hx2 =>
          simp only [actOf, reduceCtorEq] at hact
        | env hf2 hout2 =>
          have hpick2 := hpick rfl rfl
          simp only [pickOf] at hpick2
          rcases outsideStep_f1_class hF.outside hvInv.1 hout2 with
            (⟨c', mv, rfl, hc2, hl2, hp2⟩ | rfl | ⟨l', rfl⟩ | ⟨l', vv, rfl, hv2⟩)
          · simp only [pickOf] at hpick2
            try split_ifs at hpick2 <;>
              simp only [Option.some.injEq, reduceCtorEq] at hpick2
          · simp only [Option.some.injEq, reduceCtorEq] at hpick2
          · simp only [Option.some.injEq, reduceCtorEq] at hpick2
          · have hftrue : h.faults = true := by
              simp only [OutsideStep] at hout2
              exact hout2.1
            have hcontra : (false : Bool) = true := hf.symm.trans hftrue
            cases hcontra
        | spec hf2 ho2 hs2 he2 hpc2 hwin2 htrans2 =>
          have hc2 := f1_ctx_eq_zero hvInv hs2
          subst hc2
          have hpick2 := hpick rfl rfl
          simp only [pickOf] at hpick2
          simp only [Option.some.injEq, CEv.spec.injEq] at hpick2
          obtain ⟨-, -, -, -, -, hscEq, -⟩ := hpick2
          subst hscEq
          rw [hpc1] at htrans1
          rw [hpc2, ← hpCtl0, ← hpUarch, ← hpDom0, ← hpWall] at htrans2
          obtain ⟨hnEq, hwEq, hdsEq⟩ := f1_transient_det hF htrans1 htrans2
          subst hnEq
          subst hwEq
          subst hdsEq
          have hcellEq : h.timingCell (u.ref.dom 0) = h.timingCell (u'.ref.dom 0) := by
            rw [hpDom0]
          refine ⟨?_, ?_⟩
          · refine Or.inr ⟨?_, ?_⟩
            · rw [hpc2, ← hpCtl0, ← hpc1, hcellEq]
            · intro c m hcontra
              cases hcontra
          · refine ⟨hinvW, hinvW', hpCtl, ?_, ?_, ?_⟩
            · rw [hpUarch, hcellEq]
            · rw [hpTimeline, hpDom0]
            · refine ⟨hpCells, hpWord, hpHeld, hpDom, hpEnded, hpEvents, ?_, hpNonces, hpKeysU,
                hpKeysO, hpLocks, hpAsked, hpMarked, hpDurable, hpDirty, hpPrompted, hpAskedBy,
                hpLockRank, hpSecretW, hpWritten, hpStarted, hpAcqAt, hpAcqDom, hpShared,
                hpStartDom, hpNextT, hpServing, hpTicket, hpBypass, hpSince, hpRevoked,
                hpCreator, hpSpawner, hpForced, hpDurRegion, hpArchElapsed, hpReceived⟩
              simp only [Step.apply, State.charge]
              rw [hpElapsed, hpDom]
        | noise hf2 ht2 =>
          have hpick2 := hpick rfl rfl
          simp only [pickOf, Option.some.injEq] at hpick2
          cases hpick2
        | glitch hf2 hcpu2 ho2 hs2 he2 =>
          rw [hc] at hcpu2
          cases hcpu2
      | noise hf1 ht1 =>
        cases hs' with
        | act hf2 ho2 hs2 he2 hi2 hx2 =>
          simp only [actOf, reduceCtorEq] at hact
        | env hf2 hout2 =>
          have hpick2 := hpick rfl rfl
          simp only [pickOf] at hpick2
          rcases outsideStep_f1_class hF.outside hvInv.1 hout2 with
            (⟨c', mv, rfl, hc2, hl2, hp2⟩ | rfl | ⟨l', rfl⟩ | ⟨l', vv, rfl, hv2⟩)
          · simp only [pickOf] at hpick2
            try split_ifs at hpick2 <;>
              simp only [Option.some.injEq, reduceCtorEq] at hpick2
          · simp only [Option.some.injEq, reduceCtorEq] at hpick2
          · simp only [Option.some.injEq, reduceCtorEq] at hpick2
          · have hftrue : h.faults = true := by
              simp only [OutsideStep] at hout2
              exact hout2.1
            have hcontra : (false : Bool) = true := hf.symm.trans hftrue
            cases hcontra
        | spec hf2 ho2 hs2 he2 hpc2 hwin2 htrans2 =>
          have hpick2 := hpick rfl rfl
          simp only [pickOf, Option.some.injEq] at hpick2
          cases hpick2
        | noise hf2 ht2 =>
          have hpick2 := hpick rfl rfl
          simp only [pickOf] at hpick2
          simp only [Option.some.injEq, CEv.noise.injEq] at hpick2
          obtain ⟨hcell, hw_eq⟩ := hpick2
          subst hcell
          subst hw_eq
          refine ⟨?_, ?_⟩
          · refine Or.inr ⟨rfl, ?_⟩
            intro c m hcontra
            cases hcontra
          · refine ⟨hinvW, hinvW', hpCtl, ?_, hpTimeline, hpCells, hpWord, hpHeld, hpDom,
              hpEnded, hpEvents, hpElapsed, hpNonces, hpKeysU, hpKeysO, hpLocks, hpAsked,
              hpMarked, hpDurable, hpDirty, hpPrompted, hpAskedBy, hpLockRank, hpSecretW,
              hpWritten, hpStarted, hpAcqAt, hpAcqDom, hpShared, hpStartDom, hpNextT,
              hpServing, hpTicket, hpBypass, hpSince, hpRevoked, hpCreator, hpSpawner,
              hpForced, hpDurRegion, hpArchElapsed, hpReceived⟩
            rw [hpUarch]
        | glitch hf2 hcpu2 ho2 hs2 he2 =>
          rw [hc] at hcpu2
          cases hcpu2
      | glitch hf1 hcpu1 ho1 hs1 he1 =>
        rw [hc] at hcpu1
        cases hcpu1
    · subst hea'
      subst hwa'
      have hact1 : actOf (ea, wa).1 = none := hact
      have hgl1 : glitchOf (ea, wa).1 = none := hglitch
      have hpe := hpick hact1 hgl1
      exact (f1_pickOf_ne_none hF hc huInv hs ℓ hpe).elim
  · subst hea
    subst hwa
    rcases ha' with hs' | ⟨hea', hwa'⟩
    · have hpe := hpick rfl rfl
      exact (f1_pickOf_ne_none hF hc hvInv hs' ℓ hpe.symm).elim
    · subst hea'
      subst hwa'
      exact ⟨Or.inr ⟨rfl, fun c m hcontra => by cases hcontra⟩, hpair0⟩
/-- The input view of a course is its receipt map: at a course index the input is
    exactly a receipt, and the other candidate events are none. -/
theorem f1_course_view {decl : Decl} {evs : List Ev} {dom : Ctx → Nat}
    {dur : Option (Nat × Nat)} {outside : Ctx → Bool} {n : Nat} {es : List Ev}
    {vs : List (Option Ev)}
    (hout : ∀ c, outside c = false)
    (hnoend : ∀ e ∈ evs, ∀ c, e ≠ .endCtx c)
    (hforms : ∀ e ∈ evs, F1EvForm2' decl 0 e)
    (hcourse : (Execution.ofList evs dom dur).CourseIn outside 0 n es)
    (hview : (Execution.ofList evs dom dur).InputViewIn outside 0 n vs) :
    vs = es.map f1Inp := by
  obtain ⟨is, hpw, hmem, hmap⟩ := hcourse
  obtain ⟨isVs, hpwVs, hmemVs, hmapVs⟩ := hview
  have hisVs : isVs = is := by
    apply List.SortedLT.eq_of_mem_iff hpwVs.sortedLT hpw.sortedLT
    intro i
    constructor
    · intro hi
      have h1 := (hmemVs i).mp hi
      rcases h1.2 with h2 | h2
      · exact (hmem i).mpr h2
      · exact (hmem i).mpr ⟨h1.1, fun j _ _ hje => by
          have hmem2 : Ev.endCtx 0 ∈ evs := List.mem_of_getElem? hje
          exact hnoend _ hmem2 0 rfl⟩
    · intro hi
      have h1 := (hmem i).mp hi
      exact (hmemVs i).mpr ⟨h1.1, Or.inl h1⟩
  have hes : es = is.map (fun i => ((evs[i]?).map Ev.untimed).getD .crash) := by
    have hmap' : is.map (fun i => (evs[i]?).map Ev.untimed) = es.map some := hmap
    have h2 : is.map (fun i => ((evs[i]?).map Ev.untimed).getD .crash) =
        (is.map (fun i => (evs[i]?).map Ev.untimed)).map (fun o => o.getD .crash) := by
      rw [List.map_map]
      rfl
    have hval : is.map (fun i => ((evs[i]?).map Ev.untimed).getD .crash) = es := by
      rw [h2, hmap']
      simp only [List.map_map, Function.comp_def, Option.getD_some, List.map_id']
    exact hval.symm
  rw [← hmapVs, hisVs, hes, List.map_map]
  apply List.map_congr_left
  intro i hi
  obtain ⟨⟨e, hev, hctx, hof, htim, -⟩, -⟩ := (hmem i).mp hi
  have hev2 : evs[i]? = some e := hev
  have hctx0 : e.ctx = 0 := by
    rcases hctx with h1 | h1
    · exact h1
    · rw [hout] at h1
      cases h1.1
  have hmemE : e ∈ evs := List.mem_of_getElem? hev2
  rcases hforms e hmemE with rfl | ⟨d, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨l, rfl⟩ | ⟨pc, nn, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩
  · have hNot : ¬ (Execution.ofList evs dom dur).InputAt outside i := by
      intro hInput
      rcases hInput with ⟨c, m, hm⟩ | ⟨c, v, hm⟩ |
        ⟨c, _, _, _, _, _, _, _, _, _, hm, -⟩ | ⟨c, _, _, _, _, _, _, _, hm, -⟩ |
        ⟨e1, he1, hout1, -⟩ | ⟨e1, j, he1, hreads, -⟩
      · rw [hev] at hm
        simp only [Option.some.injEq, reduceCtorEq] at hm
      · rw [hev] at hm
        simp only [Option.some.injEq, reduceCtorEq] at hm
      · rw [hev] at hm
        simp only [Option.some.injEq, reduceCtorEq] at hm
      · rw [hev] at hm
        simp only [Option.some.injEq, reduceCtorEq] at hm
      · have he1' : e1 = .send 0 ⟨0, 0, 0⟩ 0 false none :=
          Option.some.inj (he1.symm.trans hev)
        subst he1'
        rw [hout] at hout1
        cases hout1
      · have he1' : e1 = .send 0 ⟨0, 0, 0⟩ 0 false none :=
          Option.some.inj (he1.symm.trans hev)
        subst he1'
        simp only [Ev.ReadsFrom] at hreads
    simp only [Function.comp_apply, hev2, Option.map_some, Option.getD_some, Ev.untimed, f1Inp, hNot, ↓reduceIte, ite_false]
  · have hNot : ¬ (Execution.ofList evs dom dur).InputAt outside i := by
      intro hInput
      rcases hInput with ⟨c, m, hm⟩ | ⟨c, v, hm⟩ |
        ⟨c, _, _, _, _, _, _, _, _, _, hm, -⟩ | ⟨c, _, _, _, _, _, _, _, hm, -⟩ |
        ⟨e1, he1, hout1, -⟩ | ⟨e1, j, he1, hreads, -⟩
      · rw [hev] at hm
        simp only [Option.some.injEq, reduceCtorEq] at hm
      · rw [hev] at hm
        simp only [Option.some.injEq, reduceCtorEq] at hm
      · rw [hev] at hm
        simp only [Option.some.injEq, reduceCtorEq] at hm
      · rw [hev] at hm
        simp only [Option.some.injEq, reduceCtorEq] at hm
      · have he1' : e1 = .tick 0 d false := Option.some.inj (he1.symm.trans hev)
        subst he1'
        rw [hout] at hout1
        cases hout1
      · have he1' : e1 = .tick 0 d false := Option.some.inj (he1.symm.trans hev)
        subst he1'
        simp only [Ev.ReadsFrom] at hreads
    simp only [Function.comp_apply, hev2, Option.map_some, Option.getD_some, Ev.untimed, f1Inp, hNot, ↓reduceIte, ite_false]
  · simp only [Ev.timing] at htim
    cases htim
  · have hInput : (Execution.ofList evs dom dur).InputAt outside i :=
      Or.inl ⟨0, AB.toMessage m, hev⟩
    simp only [Function.comp_apply, hev, hev2, Option.map_some, Option.getD_some, Ev.untimed,
      f1Inp, hInput, ↓reduceIte, ite_true]
  · simp only [Ev.ofHw] at hof
    cases hof
  · simp only [Ev.ofHw] at hof
    cases hof
  · simp only [Ev.timing] at htim
    cases htim
  · simp only [Ev.ofHw] at hof
    cases hof
