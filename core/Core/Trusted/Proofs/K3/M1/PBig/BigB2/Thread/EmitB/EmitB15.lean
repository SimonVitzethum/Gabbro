module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.EmitBCases
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB1
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.LiveB4

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The remaining cases of `genB_emit_at`: a register anticipated at the
    successor address, or whose handle the step changes, is the destination of
    an allocation of the step, or its range at the successor address is the
    range at the current address. At `pBigBase + 135` the instruction is the
    lock: acquired, its successor only advances; waiting, its successor
    stands at the same address with the same registers and handles. -/
theorem genB_emit_at_else_8a2 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed) {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0)
    {K : Nat} (hK : ActB t'.pc K t')
    (hdisjK : ¬ActB t.pc K t ∨ ¬t'.cap K = t.cap K)
    (hlo : pBigBase + 135 ≤ t.pc)
    (hhi : t.pc < pBigBase + 136) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  subst hc0
  intro lb hl
  rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
  · exact hall0 a _ sz _ own lb kd pu hcr
  · exfalso
    rcases instrCases_135_136 F hins hlo hhi with ⟨hpc, rfl⟩
    · cases hem
      · refine actB_false_of_next ?_ ?_ ?_ ?_ hK hdisjK
        · rw [tctl_next_cap, tctl_atJoin_cap]
        · intro r
          rw [tctl_next_reg, tctl_atJoin_reg]
        · intro hR
          rw [tctl_next_pc, tctl_atJoin_pc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          rw [hpc]
          refine genStarts_ne hn ?_
          decide
        · intro st hL
          rw [tctl_next_pc, tctl_atJoin_pc] at hL
          refine linkPairB_pred hL ?_
          intro n hn
          rw [hpc]
          refine linkStarts_ne hn ?_
          decide
      · refine actB_false_of_next ?_ ?_ ?_ ?_ hK hdisjK
        · rw [tctl_atJoin_cap]
        · intro r
          rw [tctl_atJoin_reg]
        · intro hR
          rw [tctl_atJoin_pc] at hR
          exact hR
        · intro st hL
          rw [tctl_atJoin_pc] at hL
          exact hL


theorem genCapRangeB_false_at_3 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 3) K) :
    False := by
  unfold GenCapRangeB at h
  omega

theorem genCapRangeB_false_all_at_22 {K : Nat}
    (h : GenCapRangeB pBigBase (pBigBase + 22) K) : False := by
  unfold GenCapRangeB at h
  omega

theorem linkPairB_false_at_1 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 1) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_2 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 2) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_3 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 3) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_4 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 4) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_7 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 7) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_10 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 10) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_13 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 13) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_14 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 14) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_20 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 20) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem genCapLink_6_8 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 8) K) :
    GenCapRangeB pBigBase (pBigBase + 6) K ∨ LinkPairB pBigBase (pBigBase + 6) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  all_goals unfold GenCapRangeB LinkPairB; omega

theorem genCapLink_9_11 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 11) K) :
    GenCapRangeB pBigBase (pBigBase + 9) K ∨ LinkPairB pBigBase (pBigBase + 9) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact Or.inl (by unfold GenCapRangeB; omega)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  all_goals unfold GenCapRangeB LinkPairB; omega

theorem genCapLink_12_14 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 14) K) :
    GenCapRangeB pBigBase (pBigBase + 12) K ∨ LinkPairB pBigBase (pBigBase + 12) K 8 := by
  unfold GenCapRangeB at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, h2⟩
  · exact Or.inl (by unfold GenCapRangeB; omega)
  · exact Or.inl (by unfold GenCapRangeB; omega)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  · unfold GenCapRangeB LinkPairB; omega

theorem genCapRangeB_21_10 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 21) K) :
    GenCapRangeB pBigBase (pBigBase + 10) K := by
  unfold GenCapRangeB at h ⊢
  omega

theorem genCapRangeB_20_13 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 20) K) :
    GenCapRangeB pBigBase (pBigBase + 13) K := by
  unfold GenCapRangeB at h ⊢
  omega

/-- A silent step in address range `pBigBase..pBigBase + 19` keeps the distinctness of active
    live bases: the handles do not change, and the two registers active at
    the successor address were both active before it (a taken branch's
    register was active by its link pair). -/
theorem basesDistB_silent_1 {M : CodeModel} (F : PBigFacts M) {x : Execution}
    {hashf : Nat → Nat → Nat} {c n : Nat} {t t' : TCtl} {ins : Instr}
    (hE : BasesDistB x n t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hashf c n (t.atJoin (M.code p_big).joinAt) ins t')
    (hhi : t.pc < pBigBase + 19) :
    BasesDistB x n t' := by
  rcases instrCases_0_19 F hins hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 1) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_1 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 1) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_1 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs with
    | branchTaken r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 3) (st0 := r) hpc
        (by rw [tctl_branched_pc]) hK' hr
        (fun hR => (genCapRangeB_false_at_3 hR).elim)
        (fun st hL => (linkPairB_false_at_3 hL).elim)
      have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 3) (st0 := r) hpc
        (by rw [tctl_branched_pc]) hJ' hr
        (fun hR => (genCapRangeB_false_at_3 hR).elim)
        (fun st hL => (linkPairB_false_at_3 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    | branchNext r k hr =>
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 2) hpc
      (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          rw [tctl_branched_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_branched_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_2 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 2) hpc
      (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          rw [tctl_branched_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_branched_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_2 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 3) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_3 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 3) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_3 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 4) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_4 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 4) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_4 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 5) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_5 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 5) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_5 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs with
    | branchTaken r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 8) (st0 := r) hpc
        (by rw [tctl_branched_pc]) hK' hr
        (fun hR => genCapLink_6_8 hR)
        (fun st hL => (linkPairB_false_at_8 hL).elim)
      have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 8) (st0 := r) hpc
        (by rw [tctl_branched_pc]) hJ' hr
        (fun hR => genCapLink_6_8 hR)
        (fun st hL => (linkPairB_false_at_8 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    | branchNext r k hr =>
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 7) hpc
      (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          rw [tctl_branched_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_branched_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_7 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 7) hpc
      (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          rw [tctl_branched_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_branched_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_7 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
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
  · cases hs with
    | branchTaken r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 11) (st0 := r) hpc
        (by rw [tctl_branched_pc]) hK' hr
        (fun hR => genCapLink_9_11 hR)
        (fun st hL => (linkPairB_false_at_11 hL).elim)
      have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 11) (st0 := r) hpc
        (by rw [tctl_branched_pc]) hJ' hr
        (fun hR => genCapLink_9_11 hR)
        (fun st hL => (linkPairB_false_at_11 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    | branchNext r k hr =>
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 10) hpc
      (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          rw [tctl_branched_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_branched_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_10 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 10) hpc
      (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          rw [tctl_branched_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_branched_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_10 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 21) hpc
      (by rfl) hK'
      (fun hR => genCapRangeB_21_10 hR)
      (fun st hL => (linkPairB_false_at_21 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 21) hpc
      (by rfl) hJ'
      (fun hR => genCapRangeB_21_10 hR)
      (fun st hL => (linkPairB_false_at_21 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs with
    | branchTaken r k hr =>
      intro K J hKJ hK' hJ' hlK hlJ
      have hactK : ActB t.pc K t := actB_silent_transfer (pc' := 14) (st0 := r) hpc
        (by rw [tctl_branched_pc]) hK' hr
        (fun hR => genCapLink_12_14 hR)
        (fun st hL => (linkPairB_false_at_14 hL).elim)
      have hactJ : ActB t.pc J t := actB_silent_transfer (pc' := 14) (st0 := r) hpc
        (by rw [tctl_branched_pc]) hJ' hr
        (fun hR => genCapLink_12_14 hR)
        (fun st hL => (linkPairB_false_at_14 hL).elim)
      exact hE K J hKJ hactK hactJ hlK hlJ
    | branchNext r k hr =>
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 13) hpc
      (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          rw [tctl_branched_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_branched_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_13 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 13) hpc
      (by rw [tctl_branched_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          rw [tctl_branched_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_branched_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_13 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 20) hpc
      (by rfl) hK'
      (fun hR => genCapRangeB_20_13 hR)
      (fun st hL => (linkPairB_false_at_20 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 20) hpc
      (by rfl) hJ'
      (fun hR => genCapRangeB_20_13 hR)
      (fun st hL => (linkPairB_false_at_20 hL).elim)
    exact hE K J hKJ hactK hactJ hlK hlJ
  · cases hs
  · cases hs
  · cases hs
  · cases hs
  · cases hs

end Gabbro.Core.Goal.M1.BigB
