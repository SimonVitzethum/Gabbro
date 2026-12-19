module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB8b
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB2
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB7b
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB15

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A silent step in address range `pBigBase + 19..pBigBase + 37` keeps the distinctness of active
    live bases: the handles do not change, and the two registers active at
    the successor address were both active before it (a taken branch's
    register was active by its link pair). -/
theorem basesDistB_silent_2 {M : CodeModel} (F : PBigFacts M) {x : Execution}
    {hashf : Nat → Nat → Nat} {c n : Nat} {t t' : TCtl} {ins : Instr}
    (hE : BasesDistB x n t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hashf c n (t.atJoin (M.code p_big).joinAt) ins t')
    (hlo : pBigBase + 19 ≤ t.pc) (hhi : t.pc < pBigBase + 37) :
    BasesDistB x n t' := by
  rcases instrCases_19_37 F hins hlo hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 22) hpc
      (by rfl) hK'
      (fun hR => (genCapRangeB_false_all_at_22 hR).elim)
      (fun st hL => (linkPairB_false_at_22 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 22) hpc
      (by rfl) hJ'
      (fun hR => (genCapRangeB_false_all_at_22 hR).elim)
      (fun st hL => (linkPairB_false_at_22 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 23) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 22) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_23 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 23) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 22) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_23 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs with
    | branchTaken r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 26) (st0 := 8) hpc
        (by rw [tctl_branched_pc]) hK' hr
        (fun hR => genCapLink_24_26 hR)
        (fun st hL => (linkPairB_false_at_26 hL).elim)
      have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 26) (st0 := 8) hpc
        (by rw [tctl_branched_pc]) hJ' hr
        (fun hR => genCapLink_24_26 hR)
        (fun st hL => (linkPairB_false_at_26 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    | branchNext r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 25) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 24) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_25 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 25) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 24) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_25 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 27) hpc
      (by rfl) hK'
      (fun hR => (genCapRangeB_false_all_at_27 hR).elim)
      (fun st hL => (linkPairB_false_at_27 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 27) hpc
      (by rfl) hJ'
      (fun hR => (genCapRangeB_false_all_at_27 hR).elim)
      (fun st hL => (linkPairB_false_at_27 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 28) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 27) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_28 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 28) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 27) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_28 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 30) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 29) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_30 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 30) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 29) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_30 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs with
    | branchTaken r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 33) (st0 := 8) hpc
        (by rw [tctl_branched_pc]) hK' hr
        (fun hR => genCapLink_31_33 hR)
        (fun st hL => (linkPairB_false_at_33 hL).elim)
      have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 33) (st0 := 8) hpc
        (by rw [tctl_branched_pc]) hJ' hr
        (fun hR => genCapLink_31_33 hR)
        (fun st hL => (linkPairB_false_at_33 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    | branchNext r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 32) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 31) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_32 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 32) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 31) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_32 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 38) hpc
      (by rfl) hK'
      (fun hR => (genCapRangeB_false_all_at_38 hR).elim)
      (fun st hL => (linkPairB_false_at_38 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 38) hpc
      (by rfl) hJ'
      (fun hR => (genCapRangeB_false_all_at_38 hR).elim)
      (fun st hL => (linkPairB_false_at_38 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 34) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 33) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_34 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 34) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 33) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_34 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 35) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 34) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_35 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 35) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 34) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_35 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs

end Gabbro.Core.Goal.M1.BigB
