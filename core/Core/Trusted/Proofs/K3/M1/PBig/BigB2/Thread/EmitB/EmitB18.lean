module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.EmitBCases
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.LiveB4

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem genCapRangeB_false_at_142 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 142) K) : False := by
  unfold GenCapRangeB at h
  omega

theorem genCapRangeB_false_at_143 {K : Nat} (h : GenCapRangeB pBigBase (pBigBase + 143) K) : False := by
  unfold GenCapRangeB at h
  omega

theorem linkPairB_false_at_142 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 142) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_143 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 143) K st) :
    False := by
  unfold LinkPairB at h
  omega


theorem linkPairB_false_at_133 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 133) K st) :
    False := by
  unfold LinkPairB at h
  omega


set_option maxHeartbeats 30000 in
/-- The remaining cases of `genB_emit_at`: a register anticipated at the
    successor address, or whose handle the step changes, is the destination of
    an allocation of the step, or its range at the successor address is the
    range at the current address. Between `pBigBase + 132` and
    `pBigBase + 139` the emitting instructions are the mac at
    `pBigBase + 132` (its successor writes register `6` and advances,
    handles unchanged), the free at `pBigBase + 133`, the fence at
    `pBigBase + 134`, the lock at `pBigBase + 135` (acquired: successor
    advances; waiting: successor stands), the unlock at `pBigBase + 136`,
    the mark at `pBigBase + 137` and the require at `pBigBase + 138`
    (successors only advance); the other instruction emits no event. -/
theorem genB_emit_at_else_8a3 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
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
    (hlo : pBigBase + 132 ≤ t.pc)
    (hhi : t.pc < pBigBase + 140) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  subst hc0
  intro lb hl
  rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
  · exact hall0 a _ sz _ own lb kd pu hcr
  · exfalso
    rcases instrCases_132_140 F hins hlo hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    · cases hem
      refine actB_false_of_putNext ?_ ?_ ?_ hK hdisjK
      · rw [tctl_next_cap, tctl_putRel_cap, tctl_atJoin_cap]
      · intro hR
        rw [tctl_next_pc, tctl_putRel_pc, tctl_atJoin_pc] at hR
        refine genCapRangeB_pred hR ?_
        intro n hn
        rw [hpc]
        refine genStarts_ne hn ?_
        decide
      · intro st hL
        rw [tctl_next_pc, tctl_putRel_pc, tctl_atJoin_pc, hpc] at hL
        exact (linkPairB_false_at_133 hL).elim
    · cases hem
      refine actB_false_of_next ?_ ?_ ?_ ?_ hK hdisjK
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
    · cases hem
      refine actB_false_of_next ?_ ?_ ?_ ?_ hK hdisjK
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
    · cases hem
      refine actB_false_of_next ?_ ?_ ?_ ?_ hK hdisjK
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
    · cases hem
      refine actB_false_of_next ?_ ?_ ?_ ?_ hK hdisjK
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
    · cases hem
      refine actB_false_of_next ?_ ?_ ?_ ?_ hK hdisjK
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
    · cases hem

set_option maxHeartbeats 30000 in
/-- The remaining cases of `genB_emit_at`: a register anticipated at the
    successor address, or whose handle the step changes, is the destination of
    an allocation of the step, or its range at the successor address is the
    range at the current address. From `pBigBase + 140` the emitting
    instructions are the assert at `pBigBase + 140`, the ask at
    `pBigBase + 143` and the send at `pBigBase + 146` (successors only
    advance) and the domain switches at `pBigBase + 141` and
    `pBigBase + 142` (their successors clear the control at addresses in
    no generation range or link pair); the other instructions emit no
    event. -/
theorem genB_emit_at_else_8b2 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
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
    (hlo : pBigBase + 140 ≤ t.pc) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  subst hc0
  intro lb hl
  rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
  · exact hall0 a _ sz _ own lb kd pu hcr
  · exfalso
    rcases instrCases_140_148 F hins hlo with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    · cases hem
      refine actB_false_of_next ?_ ?_ ?_ ?_ hK hdisjK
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
    · cases hem
      refine actB_false_of_altPc ?_ ?_ hK
      · intro hR
        rw [tctl_cleared_pc, tctl_atJoin_pc, hpc] at hR
        exact genCapRangeB_false_at_142 hR
      · intro st hL
        rw [tctl_cleared_pc, tctl_atJoin_pc, hpc] at hL
        exact linkPairB_false_at_142 hL
    · cases hem
      refine actB_false_of_altPc ?_ ?_ hK
      · intro hR
        rw [tctl_cleared_pc, tctl_atJoin_pc, hpc] at hR
        exact genCapRangeB_false_at_143 hR
      · intro st hL
        rw [tctl_cleared_pc, tctl_atJoin_pc, hpc] at hL
        exact linkPairB_false_at_143 hL
    · cases hem
      refine actB_false_of_next ?_ ?_ ?_ ?_ hK hdisjK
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
    · cases hem
    · cases hem
    · cases hem
      refine actB_false_of_next ?_ ?_ ?_ ?_ hK hdisjK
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
    · cases hem

end Gabbro.Core.Goal.M1.BigB
