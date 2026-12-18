module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.EmitBCases
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.LiveB4

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem genCapRangeB_false_at_6 (h : GenCapRangeB pBigBase (pBigBase + 6) 1) : False := by
  unfold GenCapRangeB at h
  omega

theorem genCapRangeB_false_at_9 (h : GenCapRangeB pBigBase (pBigBase + 9) 2) : False := by
  unfold GenCapRangeB at h
  omega

theorem genCapRangeB_false_at_12 (h : GenCapRangeB pBigBase (pBigBase + 12) 3) : False := by
  unfold GenCapRangeB at h
  omega

theorem genCapRangeB_false_at_24 (h : GenCapRangeB pBigBase (pBigBase + 24) 1) : False := by
  unfold GenCapRangeB at h
  omega

theorem linkPairB_false_at_5 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 5) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_8 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 8) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_11 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 11) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_23 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 23) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_at_6 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 6) K st) :
    K = 1 ∧ st = 8 := by
  unfold LinkPairB at h
  omega

theorem linkPairB_at_9 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 9) K st) :
    K = 2 ∧ st = 8 := by
  unfold LinkPairB at h
  omega

theorem linkPairB_at_12 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 12) K st) :
    K = 3 ∧ st = 8 := by
  unfold LinkPairB at h
  omega

theorem linkPairB_at_24 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 24) K st) :
    K = 1 ∧ st = 8 := by
  unfold LinkPairB at h
  omega


/-- The remaining cases of `genB_emit_at`: a register anticipated at the
    successor address, or whose handle the step changes, is the destination of
    an allocation of the step, or its range at the successor address is the
    range at the current address. Below `pBigBase + 9` the emitting
    instructions are the reporting allocations at `pBigBase + 5` (register
    `1`) and `pBigBase + 8` (register `2`), both with status register `8`;
    the other instructions emit no event. -/
theorem genB_emit_at_else_1a {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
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
    (hhi : t.pc < pBigBase + 9) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  subst hc0
  intro lb hl
  rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
  · exact hall0 a _ sz _ own lb kd pu hcr
  · exfalso
    rcases instrCases_0_9 F hins hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    · cases hem
    · cases hem
    · cases hem
    · cases hem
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
          exact (linkPairB_at_6 hL).1
      · refine actB_false_of_allocFail (k := 1) (stReg := 8) ?_ ?_ ?_
          ?_ ?_ ?_ hK hdisjK
        · rw [tctl_put_reg_self]
          simp only [Nat.zero_mod]
        · intro hKk
          rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap]
        · intro hKk hR
          subst hKk
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          exact genCapRangeB_false_at_6 hR
        · intro hR
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          rw [hpc]
          refine genStarts_ne hn ?_
          decide
        · intro st hL
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
          exact Or.inl (linkPairB_at_6 hL).2
        · intro st hL
          rw [hpc] at hL
          exact linkPairB_false_at_5 hL
    · cases hem
    · cases hem
    · cases hem
      · refine actB_false_of_allocSucc (k := 2) ?_ ?_ ?_ ?_ hK hdisjK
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
          exact (linkPairB_at_9 hL).1
      · refine actB_false_of_allocFail (k := 2) (stReg := 8) ?_ ?_ ?_
          ?_ ?_ ?_ hK hdisjK
        · rw [tctl_put_reg_self]
          simp only [Nat.zero_mod]
        · intro hKk
          rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap]
        · intro hKk hR
          subst hKk
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          exact genCapRangeB_false_at_9 hR
        · intro hR
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          rw [hpc]
          refine genStarts_ne hn ?_
          decide
        · intro st hL
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
          exact Or.inl (linkPairB_at_9 hL).2
        · intro st hL
          rw [hpc] at hL
          exact linkPairB_false_at_8 hL

/-- The remaining cases of `genB_emit_at`: a register anticipated at the
    successor address, or whose handle the step changes, is the destination of
    an allocation of the step, or its range at the successor address is the
    range at the current address. Between `pBigBase + 9` and
    `pBigBase + 18` the emitting instructions are the reporting allocation
    at `pBigBase + 11` into register `3` with status register `8` and the
    advancing instructions at `pBigBase + 14` to `pBigBase + 18`; the other
    instructions emit no event. -/
theorem genB_emit_at_else_1b {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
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
    (hlo : pBigBase + 9 ≤ t.pc)
    (hhi : t.pc < pBigBase + 19) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  subst hc0
  intro lb hl
  rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
  · exact hall0 a _ sz _ own lb kd pu hcr
  · exfalso
    rcases instrCases_9_19 F hins hlo hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    · cases hem
    · cases hem
    · cases hem
      · refine actB_false_of_allocSucc (k := 3) ?_ ?_ ?_ ?_ hK hdisjK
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
          exact (linkPairB_at_12 hL).1
      · refine actB_false_of_allocFail (k := 3) (stReg := 8) ?_ ?_ ?_
          ?_ ?_ ?_ hK hdisjK
        · rw [tctl_put_reg_self]
          simp only [Nat.zero_mod]
        · intro hKk
          rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap]
        · intro hKk hR
          subst hKk
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          exact genCapRangeB_false_at_12 hR
        · intro hR
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          rw [hpc]
          refine genStarts_ne hn ?_
          decide
        · intro st hL
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
          exact Or.inl (linkPairB_at_12 hL).2
        · intro st hL
          rw [hpc] at hL
          exact linkPairB_false_at_11 hL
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

/-- The remaining cases of `genB_emit_at`: a register anticipated at the
    successor address, or whose handle the step changes, is the destination of
    an allocation of the step, or its range at the successor address is the
    range at the current address. Between `pBigBase + 19` and
    `pBigBase + 27` the emitting instructions are the frees at
    `pBigBase + 20`, `pBigBase + 21` and `pBigBase + 26` (successors only
    advance) and the reporting allocation at `pBigBase + 23` into register
    `1` with status register `8`; the other instructions emit no event. -/
theorem genB_emit_at_else_2a {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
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
    (hlo : pBigBase + 19 ≤ t.pc)
    (hhi : t.pc < pBigBase + 28) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  subst hc0
  intro lb hl
  rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
  · exact hall0 a _ sz _ own lb kd pu hcr
  · exfalso
    rcases instrCases_19_28 F hins hlo hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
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
          exact (linkPairB_at_24 hL).1
      · refine actB_false_of_allocFail (k := 1) (stReg := 8) ?_ ?_ ?_
          ?_ ?_ ?_ hK hdisjK
        · rw [tctl_put_reg_self]
          simp only [Nat.zero_mod]
        · intro hKk
          rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap]
        · intro hKk hR
          subst hKk
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          exact genCapRangeB_false_at_24 hR
        · intro hR
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          rw [hpc]
          refine genStarts_ne hn ?_
          decide
        · intro st hL
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
          exact Or.inl (linkPairB_at_24 hL).2
        · intro st hL
          rw [hpc] at hL
          exact linkPairB_false_at_23 hL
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
