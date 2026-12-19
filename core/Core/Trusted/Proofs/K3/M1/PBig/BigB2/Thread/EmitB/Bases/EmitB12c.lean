module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB12b
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB11c
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB5

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A silent step in address range `pBigBase + 93..pBigBase + 111` keeps the distinctness of active
    live bases: the handles do not change, and the two registers active at
    the successor address were both active before it (a taken branch's
    register was active by its link pair). -/
theorem basesDistB_silent_6 {M : CodeModel} (F : PBigFacts M) {x : Execution}
    {hashf : Nat → Nat → Nat} {c n : Nat} {t t' : TCtl} {ins : Instr}
    (hE : BasesDistB x n t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hashf c n (t.atJoin (M.code p_big).joinAt) ins t')
    (hlo : pBigBase + 93 ≤ t.pc) (hhi : t.pc < pBigBase + 111) :
    BasesDistB x n t' := by
  by_cases h98 : t.pc < pBigBase + 98
  · rcases instrCases_93_98 F hins hlo h98 with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    · cases hs
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 95) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 94) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_95 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 95) hpc
        (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 94) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_95 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
    · cases hs with
      | branchTaken r k hr =>
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 98) hpc
          (by rw [tctl_branched_pc]) hK' hr
          (fun hR => genCapLink_96_98 hR)
          (fun st hL => (linkPairB_false_at_98 hL).elim)
        have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 98) hpc
          (by rw [tctl_branched_pc]) hJ' hr
          (fun hR => genCapLink_96_98 hR)
          (fun st hL => (linkPairB_false_at_98 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      | branchNext r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 97) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 96) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_97 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 97) hpc
        (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
        (by intro hR
            refine genCapRangeB_pred hR ?_
            intro n hn
            refine genStarts_ne (m := 96) hn ?_
            decide)
        (by intro st hL
            exact (linkPairB_false_at_97 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    · cases hs
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 100) hpc
        (by rfl) hK'
        (fun hR => (genCapRangeB_false_all_at_100 hR).elim)
        (fun st hL => (linkPairB_false_at_100 hL).elim)
      have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 100) hpc
        (by rfl) hJ'
        (fun hR => (genCapRangeB_false_all_at_100 hR).elim)
        (fun st hL => (linkPairB_false_at_100 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
  · by_cases h102 : t.pc < pBigBase + 102
    · rcases instrCases_98_102 F hins (by omega) h102 with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
        | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 99) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 98) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_99 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 99) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 98) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_99 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 100) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 99) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_100 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 100) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 99) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_100 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 101) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 100) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_101 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 101) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 100) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_101 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      · cases hs
    · have h102' : pBigBase + 102 ≤ t.pc := by omega
      rcases instrCases_102_111 F hins h102' hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
        | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      · cases hs with
        | branchTaken r k hr =>
          intro K J hKJ hK' hJ' hlK hlJ
          have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 104) hpc
            (by rw [tctl_branched_pc]) hK' hr
            (fun hR => genCapLink_102_104 hR)
            (fun st hL => (linkPairB_false_at_104 hL).elim)
          have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 104) hpc
            (by rw [tctl_branched_pc]) hJ' hr
            (fun hR => genCapLink_102_104 hR)
            (fun st hL => (linkPairB_false_at_104 hL).elim)
          exact hE K J hKJ hactK hactJ hlK hlJ
        | branchNext r k hr =>
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 103) hpc
          (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 102) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_103 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 103) hpc
          (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 102) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_103 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 107) hpc
          (by rfl) hK'
          (fun hR => (genCapRangeB_false_all_at_107 hR).elim)
          (fun st hL => (linkPairB_false_at_107 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 107) hpc
          (by rfl) hJ'
          (fun hR => (genCapRangeB_false_all_at_107 hR).elim)
          (fun st hL => (linkPairB_false_at_107 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 105) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 104) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_105 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 105) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 104) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_105 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 106) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 105) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_106 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 106) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 105) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_106 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      · cases hs
      · cases hs
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 108) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 107) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_108 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 108) hpc
          (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 107) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_108 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
      · cases hs
      · cases hs with
        | branchTaken r k hr =>
          intro K J hKJ hK' hJ' hlK hlJ
          have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 111) hpc
            (by rw [tctl_branched_pc]) hK' hr
            (fun hR => genCapLink_109_111 hR)
            (fun st hL => (linkPairB_false_at_111 hL).elim)
          have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 111) hpc
            (by rw [tctl_branched_pc]) hJ' hr
            (fun hR => genCapLink_109_111 hR)
            (fun st hL => (linkPairB_false_at_111 hL).elim)
          exact hE K J hKJ hactK hactJ hlK hlJ
        | branchNext r k hr =>
        intro K J hKJ hK' hJ' hlK hlJ
        have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 110) hpc
          (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 109) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_110 hL).elim)
        have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 110) hpc
          (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
          (by intro hR
              refine genCapRangeB_pred hR ?_
              intro n hn
              refine genStarts_ne (m := 109) hn ?_
              decide)
          (by intro st hL
              exact (linkPairB_false_at_110 hL).elim)
        exact hE K J hKJ hactK hactJ hlK hlJ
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

end Gabbro.Core.Goal.M1.BigB
