module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.EmitBCases
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.LiveB4

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The remaining cases of `genB_emit_at`: a register anticipated at the
    successor address, or whose handle the step changes, is the destination of
    an allocation of the step, or its range at the successor address is the
    range at the current address. Between `pBigBase + 28` and
    `pBigBase + 36` the emitting instructions are the reporting allocations
    at `pBigBase + 28` and `pBigBase + 30` into register `1` with status
    register `8`, the store at `pBigBase + 35` (its successor only advances)
    and the load at `pBigBase + 36` (its successor writes register `3` and
    advances, handles unchanged); the other instructions emit no event. -/
theorem genB_emit_at_else_2b {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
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
    (hlo : pBigBase + 28 ≤ t.pc)
    (hhi : t.pc < pBigBase + 37) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  subst hc0
  intro lb hl
  rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
  · exact hall0 a _ sz _ own lb kd pu hcr
  · exfalso
    rcases F.instrCases t.pc ins hins with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    all_goals try (exfalso; omega)
    · cases hem
      · refine actB_false_of_allocSucc (k := 1) ?hnew ?hcapNe ?hgen ?hlink hK hdisjK
        · intro hK1
          subst hK1
          exact false_of_newHandle hnocr emitAlloc_cap_self hev
        · intro hKk
          rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap]
        · intro hR
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          rw [hpc]
          unfold GenCapRangeB at hR ⊢
          omega
        · intro st hL
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
          unfold LinkPairB at hL
          omega
      · refine actB_false_of_allocFail (k := 1) (stReg := 8) ?hstatus ?hcapNe ?hgenK
          ?hgen ?hlink ?hlinkPcFalse hK hdisjK
        · rw [tctl_put_reg_self]
          simp only [Nat.zero_mod]
        · intro hKk
          rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap]
        · intro hKk hR
          subst hKk
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          unfold GenCapRangeB at hR
          omega
        · intro hR
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          rw [hpc]
          unfold GenCapRangeB at hR ⊢
          omega
        · intro st hL
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
          unfold LinkPairB at hL ⊢
          omega
        · intro st hL
          rw [hpc] at hL
          unfold LinkPairB at hL
          omega
    · cases hem
    · cases hem
      · refine actB_false_of_allocSucc (k := 1) ?hnew ?hcapNe ?hgen ?hlink hK hdisjK
        · intro hK1
          subst hK1
          exact false_of_newHandle hnocr emitAlloc_cap_self hev
        · intro hKk
          rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap]
        · intro hR
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          rw [hpc]
          unfold GenCapRangeB at hR ⊢
          omega
        · intro st hL
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
          unfold LinkPairB at hL
          omega
      · refine actB_false_of_allocFail (k := 1) (stReg := 8) ?hstatus ?hcapNe ?hgenK
          ?hgen ?hlink ?hlinkPcFalse hK hdisjK
        · rw [tctl_put_reg_self]
          simp only [Nat.zero_mod]
        · intro hKk
          rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap]
        · intro hKk hR
          subst hKk
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          unfold GenCapRangeB at hR
          omega
        · intro hR
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          rw [hpc]
          unfold GenCapRangeB at hR ⊢
          omega
        · intro st hL
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
          unfold LinkPairB at hL ⊢
          omega
        · intro st hL
          rw [hpc] at hL
          unfold LinkPairB at hL
          omega
    · cases hem
    · cases hem
    · cases hem
    · cases hem
    · cases hem
      refine actB_false_of_next ?hcap ?hreg ?hgen ?hlink hK hdisjK
      · rw [tctl_next_cap, tctl_atJoin_cap]
      · intro r
        rw [tctl_next_reg, tctl_atJoin_reg]
      · intro hR
        rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hR
        rw [hpc]
        unfold GenCapRangeB at hR ⊢
        omega
      · intro st hL
        rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hL
        rw [hpc]
        unfold LinkPairB at hL ⊢
        omega
    · cases hem
      refine actB_false_of_putNext ?hcap ?hgen ?hlink hK hdisjK
      · rw [tctl_next_cap, tctl_put_cap, tctl_atJoin_cap]
      · intro hR
        rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hR
        rw [hpc]
        unfold GenCapRangeB at hR ⊢
        omega
      · intro st hL
        exfalso
        rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hL
        unfold LinkPairB at hL
        omega

/-- The remaining cases of `genB_emit_at`: a register anticipated at the
    successor address, or whose handle the step changes, is the destination of
    an allocation of the step, or its range at the successor address is the
    range at the current address. Between `pBigBase + 37` and
    `pBigBase + 45` the emitting instructions are the free at
    `pBigBase + 37`, the store at `pBigBase + 44` (successors only advance),
    the reporting allocation at `pBigBase + 39` into register `1` with
    status register `8`, and the swap at `pBigBase + 45` (its successor
    writes register `4` and advances, handles unchanged); the other
    instructions emit no event. -/
theorem genB_emit_at_else_3a {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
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
    (hlo : pBigBase + 37 ≤ t.pc)
    (hhi : t.pc < pBigBase + 46) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  subst hc0
  intro lb hl
  rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
  · exact hall0 a _ sz _ own lb kd pu hcr
  · exfalso
    rcases F.instrCases t.pc ins hins with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    all_goals try (exfalso; omega)
    · cases hem
      refine actB_false_of_next ?hcap ?hreg ?hgen ?hlink hK hdisjK
      · rw [tctl_next_cap, tctl_atJoin_cap]
      · intro r
        rw [tctl_next_reg, tctl_atJoin_reg]
      · intro hR
        rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hR
        rw [hpc]
        unfold GenCapRangeB at hR ⊢
        omega
      · intro st hL
        rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hL
        rw [hpc]
        unfold LinkPairB at hL ⊢
        omega
    · cases hem
    · cases hem
      · refine actB_false_of_allocSucc (k := 1) ?hnew ?hcapNe ?hgen ?hlink hK hdisjK
        · intro hK1
          subst hK1
          exact false_of_newHandle hnocr emitAlloc_cap_self hev
        · intro hKk
          rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap]
        · intro hR
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          rw [hpc]
          unfold GenCapRangeB at hR ⊢
          omega
        · intro st hL
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
          unfold LinkPairB at hL
          omega
      · refine actB_false_of_allocFail (k := 1) (stReg := 8) ?hstatus ?hcapNe ?hgenK
          ?hgen ?hlink ?hlinkPcFalse hK hdisjK
        · rw [tctl_put_reg_self]
          simp only [Nat.zero_mod]
        · intro hKk
          rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap]
        · intro hKk hR
          subst hKk
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          unfold GenCapRangeB at hR
          omega
        · intro hR
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          rw [hpc]
          unfold GenCapRangeB at hR ⊢
          omega
        · intro st hL
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
          unfold LinkPairB at hL ⊢
          omega
        · intro st hL
          rw [hpc] at hL
          unfold LinkPairB at hL
          omega
    · cases hem
    · cases hem
    · cases hem
    · cases hem
    · cases hem
      refine actB_false_of_next ?hcap ?hreg ?hgen ?hlink hK hdisjK
      · rw [tctl_next_cap, tctl_atJoin_cap]
      · intro r
        rw [tctl_next_reg, tctl_atJoin_reg]
      · intro hR
        rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hR
        rw [hpc]
        unfold GenCapRangeB at hR ⊢
        omega
      · intro st hL
        rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hL
        rw [hpc]
        unfold LinkPairB at hL ⊢
        omega
    · cases hem
      refine actB_false_of_putNext ?hcap ?hgen ?hlink hK hdisjK
      · rw [tctl_next_cap, tctl_put_cap, tctl_atJoin_cap]
      · intro hR
        rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hR
        rw [hpc]
        unfold GenCapRangeB at hR ⊢
        omega
      · intro st hL
        exfalso
        rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hL
        unfold LinkPairB at hL
        omega

/-- The remaining cases of `genB_emit_at`: a register anticipated at the
    successor address, or whose handle the step changes, is the destination of
    an allocation of the step, or its range at the successor address is the
    range at the current address. Between `pBigBase + 46` and
    `pBigBase + 55` the emitting instructions are the frees at
    `pBigBase + 46` and `pBigBase + 51` (successors only advance) and the
    reporting allocations at `pBigBase + 48` and `pBigBase + 53` into
    register `1` with status register `8`; the other instructions emit no
    event. -/
theorem genB_emit_at_else_3b {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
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
    (hlo : pBigBase + 46 ≤ t.pc)
    (hhi : t.pc < pBigBase + 56) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  subst hc0
  intro lb hl
  rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
  · exact hall0 a _ sz _ own lb kd pu hcr
  · exfalso
    rcases F.instrCases t.pc ins hins with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    all_goals try (exfalso; omega)
    · cases hem
      refine actB_false_of_next ?hcap ?hreg ?hgen ?hlink hK hdisjK
      · rw [tctl_next_cap, tctl_atJoin_cap]
      · intro r
        rw [tctl_next_reg, tctl_atJoin_reg]
      · intro hR
        rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hR
        rw [hpc]
        unfold GenCapRangeB at hR ⊢
        omega
      · intro st hL
        rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hL
        rw [hpc]
        unfold LinkPairB at hL ⊢
        omega
    · cases hem
    · cases hem
      · refine actB_false_of_allocSucc (k := 1) ?hnew ?hcapNe ?hgen ?hlink hK hdisjK
        · intro hK1
          subst hK1
          exact false_of_newHandle hnocr emitAlloc_cap_self hev
        · intro hKk
          rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap]
        · intro hR
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          rw [hpc]
          unfold GenCapRangeB at hR ⊢
          omega
        · intro st hL
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
          unfold LinkPairB at hL
          omega
      · refine actB_false_of_allocFail (k := 1) (stReg := 8) ?hstatus ?hcapNe ?hgenK
          ?hgen ?hlink ?hlinkPcFalse hK hdisjK
        · rw [tctl_put_reg_self]
          simp only [Nat.zero_mod]
        · intro hKk
          rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap]
        · intro hKk hR
          subst hKk
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          unfold GenCapRangeB at hR
          omega
        · intro hR
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          rw [hpc]
          unfold GenCapRangeB at hR ⊢
          omega
        · intro st hL
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
          unfold LinkPairB at hL ⊢
          omega
        · intro st hL
          rw [hpc] at hL
          unfold LinkPairB at hL
          omega
    · cases hem
    · cases hem
    · cases hem
      refine actB_false_of_next ?hcap ?hreg ?hgen ?hlink hK hdisjK
      · rw [tctl_next_cap, tctl_atJoin_cap]
      · intro r
        rw [tctl_next_reg, tctl_atJoin_reg]
      · intro hR
        rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hR
        rw [hpc]
        unfold GenCapRangeB at hR ⊢
        omega
      · intro st hL
        rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hL
        rw [hpc]
        unfold LinkPairB at hL ⊢
        omega
    · cases hem
    · cases hem
      · refine actB_false_of_allocSucc (k := 1) ?hnew ?hcapNe ?hgen ?hlink hK hdisjK
        · intro hK1
          subst hK1
          exact false_of_newHandle hnocr emitAlloc_cap_self hev
        · intro hKk
          rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap]
        · intro hR
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          rw [hpc]
          unfold GenCapRangeB at hR ⊢
          omega
        · intro st hL
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
          unfold LinkPairB at hL
          omega
      · refine actB_false_of_allocFail (k := 1) (stReg := 8) ?hstatus ?hcapNe ?hgenK
          ?hgen ?hlink ?hlinkPcFalse hK hdisjK
        · rw [tctl_put_reg_self]
          simp only [Nat.zero_mod]
        · intro hKk
          rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap]
        · intro hKk hR
          subst hKk
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          unfold GenCapRangeB at hR
          omega
        · intro hR
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          rw [hpc]
          unfold GenCapRangeB at hR ⊢
          omega
        · intro st hL
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
          unfold LinkPairB at hL ⊢
          omega
        · intro st hL
          rw [hpc] at hL
          unfold LinkPairB at hL
          omega
    · cases hem
    · cases hem

end Gabbro.Core.Goal.M1.BigB
