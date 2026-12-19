module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB9a
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB3
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB8c

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
/-- A silent step in address range `pBigBase + 37..pBigBase + 56` keeps the distinctness of active
    live bases: the handles do not change, and the two registers active at
    the successor address were both active before it (a taken branch's
    register was active by its link pair). -/
theorem basesDistB_silent_3 {M : CodeModel} (F : PBigFacts M) {x : Execution}
    {hashf : Nat → Nat → Nat} {c n : Nat} {t t' : TCtl} {ins : Instr}
    (hE : BasesDistB x n t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hashf c n (t.atJoin (M.code p_big).joinAt) ins t')
    (hlo : pBigBase + 37 ≤ t.pc) (hhi : t.pc < pBigBase + 56) :
    BasesDistB x n t' := by
  by_cases h46 : t.pc < pBigBase + 46
  · rcases instrCases_37_46 F hins hlo h46 with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    · cases hs
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 39) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 38) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_39 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 39) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 38) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_39 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
    · cases hs with
      | branchTaken r k hr =>
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 42) hpc
          (by rw [tctl_branched_pc]) hK' hr
          (fun hR => genCapLink_40_42 hR)
          (fun st hL => (linkPairB_false_at_42 hL).elim)
        have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 42) hpc
          (by rw [tctl_branched_pc]) hJ' hr
          (fun hR => genCapLink_40_42 hR)
          (fun st hL => (linkPairB_false_at_42 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      | branchNext r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 41) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 40) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_41 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 41) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 40) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_41 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 47) hpc
        (by rfl) hK'
        (fun hR => (genCapRangeB_false_all_at_47 hR).elim)
        (fun st hL => (linkPairB_false_at_47 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 47) hpc
        (by rfl) hJ'
        (fun hR => (genCapRangeB_false_all_at_47 hR).elim)
        (fun st hL => (linkPairB_false_at_47 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 43) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 42) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_43 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 43) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 42) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_43 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 44) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 43) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_44 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 44) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 43) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_44 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
    · cases hs
  · have h46' : pBigBase + 46 ≤ t.pc := by omega
    rcases instrCases_46_56 F hins h46' (by omega) with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩
    · cases hs
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 48) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 47) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_48 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 48) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 47) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_48 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
    · cases hs with
      | branchTaken r k hr =>
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 51) hpc
          (by rw [tctl_branched_pc]) hK' hr
          (fun hR => genCapLink_49_51 hR)
          (fun st hL => (linkPairB_false_at_51 hL).elim)
        have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 51) hpc
          (by rw [tctl_branched_pc]) hJ' hr
          (fun hR => genCapLink_49_51 hR)
          (fun st hL => (linkPairB_false_at_51 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      | branchNext r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 50) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 49) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_50 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 50) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 49) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_50 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 52) hpc
        (by rfl) hK'
        (fun hR => (genCapRangeB_false_all_at_52 hR).elim)
        (fun st hL => (linkPairB_false_at_52 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 52) hpc
        (by rfl) hJ'
        (fun hR => (genCapRangeB_false_all_at_52 hR).elim)
        (fun st hL => (linkPairB_false_at_52 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 53) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 52) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_53 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 53) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 52) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_53 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
    · cases hs with
      | branchTaken r k hr =>
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 56) hpc
          (by rw [tctl_branched_pc]) hK' hr
          (fun hR => genCapLink_54_56 hR)
          (fun st hL => (linkPairB_false_at_56 hL).elim)
        have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 56) hpc
          (by rw [tctl_branched_pc]) hJ' hr
          (fun hR => genCapLink_54_56 hR)
          (fun st hL => (linkPairB_false_at_56 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      | branchNext r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 55) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 54) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_55 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 55) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 54) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_55 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 60) hpc
        (by rfl) hK'
        (fun hR => (genCapRangeB_false_all_at_60 hR).elim)
        (fun st hL => (linkPairB_false_at_60 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 60) hpc
        (by rfl) hJ'
        (fun hR => (genCapRangeB_false_all_at_60 hR).elim)
        (fun st hL => (linkPairB_false_at_60 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ

end Gabbro.Core.Goal.M1.BigB
