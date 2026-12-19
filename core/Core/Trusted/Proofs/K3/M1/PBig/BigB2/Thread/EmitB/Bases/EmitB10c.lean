module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB10b
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB20
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB3
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB9b

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A silent step in address range `pBigBase + 56..pBigBase + 74` keeps the distinctness of active
    live bases: the handles do not change, and the two registers active at
    the successor address were both active before it (a taken branch's
    register was active by its link pair). -/
theorem basesDistB_silent_4 {M : CodeModel} (F : PBigFacts M) {x : Execution}
    {hashf : Nat → Nat → Nat} {c n : Nat} {t t' : TCtl} {ins : Instr}
    (hE : BasesDistB x n t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hashf c n (t.atJoin (M.code p_big).joinAt) ins t')
    (hlo : pBigBase + 56 ≤ t.pc) (hhi : t.pc < pBigBase + 74) :
    BasesDistB x n t' := by
  by_cases h65 : t.pc < pBigBase + 65
  · rcases instrCases_56_65 F hins hlo h65 with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 57) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 56) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_57 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 57) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 56) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_57 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 58) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 57) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_58 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 58) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 57) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_58 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
    · cases hs
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 61) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 60) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_61 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 61) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 60) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_61 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
    · cases hs with
      | branchTaken r k hr =>
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 64) hpc
          (by rw [tctl_branched_pc]) hK' hr
          (fun hR => genCapLink_62_64 hR)
          (fun st hL => (linkPairB_false_at_64 hL).elim)
        have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 64) hpc
          (by rw [tctl_branched_pc]) hJ' hr
          (fun hR => genCapLink_62_64 hR)
          (fun st hL => (linkPairB_false_at_64 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      | branchNext r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 63) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 62) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_63 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 63) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 62) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_63 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 69) hpc
        (by rfl) hK'
        (fun hR => (genCapRangeB_false_all_at_69 hR).elim)
        (fun st hL => (linkPairB_false_at_69 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 69) hpc
        (by rfl) hJ'
        (fun hR => (genCapRangeB_false_all_at_69 hR).elim)
        (fun st hL => (linkPairB_false_at_69 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 65) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 64) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_65 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 65) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 64) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_65 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
  · have h65' : pBigBase + 65 ≤ t.pc := by omega
    rcases instrCases_65_74 F hins h65' (by omega) with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 66) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 65) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_66 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 66) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 65) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_66 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
    · cases hs
    · cases hs
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 70) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 69) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_70 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 70) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 69) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_70 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
    · cases hs with
      | branchTaken r k hr =>
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 73) hpc
          (by rw [tctl_branched_pc]) hK' hr
          (fun hR => genCapLink_71_73 hR)
          (fun st hL => (linkPairB_false_at_73 hL).elim)
        have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 73) hpc
          (by rw [tctl_branched_pc]) hJ' hr
          (fun hR => genCapLink_71_73 hR)
          (fun st hL => (linkPairB_false_at_73 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      | branchNext r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 72) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 71) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_72 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 72) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 71) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_72 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 78) hpc
        (by rfl) hK'
        (fun hR => (genCapRangeB_false_all_at_78 hR).elim)
        (fun st hL => (linkPairB_false_at_78 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 78) hpc
        (by rfl) hJ'
        (fun hR => (genCapRangeB_false_all_at_78 hR).elim)
        (fun st hL => (linkPairB_false_at_78 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 74) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 73) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_74 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 74) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 73) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_74 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ

end Gabbro.Core.Goal.M1.BigB
