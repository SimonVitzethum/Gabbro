module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.EmitBCases
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.LiveB4

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem genCapRangeB_false_at_96 (h : GenCapRangeB pBigBase (pBigBase + 96) 1) : False := by
  unfold GenCapRangeB at h
  omega

theorem linkPairB_false_at_95 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 95) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_at_96 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 96) K st) :
    K = 1 ∧ st = 9 := by
  unfold LinkPairB at h
  omega


set_option maxHeartbeats 30000 in
/-- The remaining cases of `genB_emit_at`: a register anticipated at the
    successor address, or whose handle the step changes, is the destination of
    an allocation of the step, or its range at the successor address is the
    range at the current address. Between `pBigBase + 84` and
    `pBigBase + 86` the emitting instructions are the store at
    `pBigBase + 84` and the protect at `pBigBase + 85` (successors only
    advance); the other instruction emits no event. -/
theorem genB_emit_at_else_5b {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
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
    (hlo : pBigBase + 84 ≤ t.pc)
    (hhi : t.pc < pBigBase + 87) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  subst hc0
  intro lb hl
  rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
  · exact hall0 a _ sz _ own lb kd pu hcr
  · exfalso
    rcases instrCases_84_87 F hins hlo hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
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
    range at the current address. Between `pBigBase + 93` and
    `pBigBase + 97` the emitting instructions are the revoke at
    `pBigBase + 93` (its successor only advances) and the page allocation
    at `pBigBase + 95` into register `1` with status register `9` (success:
    the new handle; failure: status `0`); the other instructions emit no
    event. -/
theorem genB_emit_at_else_6a {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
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
    (hlo : pBigBase + 93 ≤ t.pc)
    (hhi : t.pc < pBigBase + 98) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  subst hc0
  intro lb hl
  rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
  · exact hall0 a _ sz _ own lb kd pu hcr
  · exfalso
    rcases instrCases_93_98 F hins hlo hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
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
      · refine actB_false_of_allocSucc (k := 1) ?_ ?_ ?_ ?_ hK hdisjK
        · intro hK1
          subst hK1
          exact false_of_newHandle hnocr emitAlloc_cap_self hev
        · intro hKk
          rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap]
        · intro hR
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          rw [hpc]
          refine genStarts_ne hn ?_
          decide
        · intro st hL
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_at_96 hL).1
      · refine actB_false_of_allocFail (k := 1) (stReg := 9) ?_ ?_ ?_
          ?_ ?_ ?_ hK hdisjK
        · rw [tctl_put_reg_self]
          simp only [Nat.zero_mod]
        · intro hKk
          rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap]
        · intro hKk hR
          subst hKk
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          exact genCapRangeB_false_at_96 hR
        · intro hR
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          rw [hpc]
          refine genStarts_ne hn ?_
          decide
        · intro st hL
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
          exact Or.inl (linkPairB_at_96 hL).2
        · intro st hL
          rw [hpc] at hL
          exact linkPairB_false_at_95 hL
    · cases hem
    · cases hem

end Gabbro.Core.Goal.M1.BigB
