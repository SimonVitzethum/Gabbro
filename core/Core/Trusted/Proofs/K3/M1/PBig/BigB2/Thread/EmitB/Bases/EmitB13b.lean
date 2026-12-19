module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB13a
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB12c
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB6

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
/-- A silent step in address range `pBigBase + 111..pBigBase + 130` keeps the distinctness of active
    live bases: the handles do not change, and the two registers active at
    the successor address were both active before it (a taken branch's
    register was active by its link pair). -/
theorem basesDistB_silent_7 {M : CodeModel} (F : PBigFacts M) {x : Execution}
    {hashf : Nat → Nat → Nat} {c n : Nat} {t t' : TCtl} {ins : Instr}
    (hE : BasesDistB x n t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hashf c n (t.atJoin (M.code p_big).joinAt) ins t')
    (hlo : pBigBase + 111 ≤ t.pc) (hhi : t.pc < pBigBase + 130) :
    BasesDistB x n t' := by
  by_cases h120 : t.pc < pBigBase + 120
  · rcases instrCases_111_120 F hins hlo h120 with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    · cases hs
    · cases hs with
      | branchTaken r k hr =>
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 114) hpc
          (by rw [tctl_branched_pc]) hK' hr
          (fun hR => genCapLink_112_114 hR)
          (fun st hL => (linkPairB_false_at_114 hL).elim)
        have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 114) hpc
          (by rw [tctl_branched_pc]) hJ' hr
          (fun hR => genCapLink_112_114 hR)
          (fun st hL => (linkPairB_false_at_114 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      | branchNext r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 113) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 112) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_113 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 113) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 112) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_113 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 122) hpc
        (by rfl) hK'
        (fun hR => genCapRangeB_122_113 hR)
        (fun st hL => (linkPairB_false_at_122 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 122) hpc
        (by rfl) hJ'
        (fun hR => genCapRangeB_122_113 hR)
        (fun st hL => (linkPairB_false_at_122 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 115) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 114) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_115 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 115) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 114) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_115 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 116) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 115) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_116 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 116) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 115) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_116 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
    · cases hs
    · cases hs
    · cases hs
  · have h120' : pBigBase + 120 ≤ t.pc := by omega
    rcases instrCases_120_130 F hins h120' hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩
    · cases hs
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 123) hpc
        (by rfl) hK'
        (fun hR => (genCapRangeB_false_all_at_123 hR).elim)
        (fun st hL => (linkPairB_false_at_123 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 123) hpc
        (by rfl) hJ'
        (fun hR => (genCapRangeB_false_all_at_123 hR).elim)
        (fun st hL => (linkPairB_false_at_123 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
    · cases hs
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 125) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 124) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_125 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 125) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 124) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_125 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 126) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 125) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_126 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 126) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 125) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_126 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 127) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 126) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_127 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 127) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 126) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_127 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 128) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 127) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_128 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 128) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 127) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_128 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
    · cases hs with
      | branchTaken r k hr =>
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 131) hpc
          (by rw [tctl_branched_pc]) hK' hr
          (fun hR => genCapLink_129_131 hR)
          (fun st hL => (linkPairB_false_at_131 hL).elim)
        have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 131) hpc
          (by rw [tctl_branched_pc]) hJ' hr
          (fun hR => genCapLink_129_131 hR)
          (fun st hL => (linkPairB_false_at_131 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      | branchNext r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 130) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 129) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_130 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 130) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 129) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_130 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ

end Gabbro.Core.Goal.M1.BigB
