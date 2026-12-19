module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB11b
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB10c
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB4
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB16b
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB17

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A silent step in address range `pBigBase + 74..pBigBase + 93` keeps the distinctness of active
    live bases: the handles do not change, and the two registers active at
    the successor address were both active before it (a taken branch's
    register was active by its link pair). -/
theorem basesDistB_silent_5 {M : CodeModel} (F : PBigFacts M) {x : Execution}
{hashf : Nat → Nat → Nat} {c n : Nat} {t t' : TCtl} {ins : Instr}
(hE : BasesDistB x n t)
(hins : (M.code p_big).instr t.pc = some ins)
(hs : Silent x hashf c n (t.atJoin (M.code p_big).joinAt) ins t')
(hlo : pBigBase + 74 ≤ t.pc) (hhi : t.pc < pBigBase + 93) :
BasesDistB x n t' := by
  rcases instrCases_74_93 F hins hlo hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 75) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 74) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_75 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 75) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 74) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_75 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs
  · cases hs
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 79) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 78) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_79 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 79) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 78) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_79 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs with
    | branchTaken r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 82) hpc
        (by rw [tctl_branched_pc]) hK' hr
        (fun hR => genCapLink_80_82 hR)
        (fun st hL => (linkPairB_false_at_82 hL).elim)
      have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 82) hpc
        (by rw [tctl_branched_pc]) hJ' hr
        (fun hR => genCapLink_80_82 hR)
        (fun st hL => (linkPairB_false_at_82 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    | branchNext r k hr =>
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 81) hpc
      (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 80) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_81 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 81) hpc
      (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 80) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_81 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 86) hpc
      (by rfl) hK'
      (fun hR => (genCapRangeB_false_all_at_86 hR).elim)
      (fun st hL => (linkPairB_false_at_86 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 86) hpc
      (by rfl) hJ'
      (fun hR => (genCapRangeB_false_all_at_86 hR).elim)
      (fun st hL => (linkPairB_false_at_86 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 83) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 82) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_83 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 83) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 82) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_83 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 84) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 83) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_84 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 84) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 83) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_84 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 87) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 86) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_87 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 87) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 86) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_87 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs with
    | branchTaken r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 90) hpc
        (by rw [tctl_branched_pc]) hK' hr
        (fun hR => genCapLink_88_90 hR)
        (fun st hL => (linkPairB_false_at_90 hL).elim)
      have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 90) hpc
        (by rw [tctl_branched_pc]) hJ' hr
        (fun hR => genCapLink_88_90 hR)
        (fun st hL => (linkPairB_false_at_90 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    | branchNext r k hr =>
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 89) hpc
      (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 88) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_89 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 89) hpc
      (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 88) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_89 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 94) hpc
      (by rfl) hK'
      (fun hR => (genCapRangeB_false_all_at_94 hR).elim)
      (fun st hL => (linkPairB_false_at_94 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 94) hpc
      (by rfl) hJ'
      (fun hR => (genCapRangeB_false_all_at_94 hR).elim)
      (fun st hL => (linkPairB_false_at_94 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 91) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 90) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_91 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 91) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 90) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_91 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 92) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 91) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_92 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 92) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 91) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_92 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs

end Gabbro.Core.Goal.M1.BigB
