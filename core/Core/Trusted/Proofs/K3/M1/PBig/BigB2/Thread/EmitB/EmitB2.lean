module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.EmitBCases
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.LiveB4

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem genCapRangeB_false_at_29 (h : GenCapRangeB pBigBase (pBigBase + 29) 1) : False := by
  unfold GenCapRangeB at h
  omega
theorem genCapRangeB_false_at_31 (h : GenCapRangeB pBigBase (pBigBase + 31) 1) : False := by
  unfold GenCapRangeB at h
  omega
theorem genCapRangeB_false_at_40 (h : GenCapRangeB pBigBase (pBigBase + 40) 1) : False := by
  unfold GenCapRangeB at h
  omega
theorem genCapRangeB_false_at_49 (h : GenCapRangeB pBigBase (pBigBase + 49) 1) : False := by
  unfold GenCapRangeB at h
  omega
theorem genCapRangeB_false_at_54 (h : GenCapRangeB pBigBase (pBigBase + 54) 1) : False := by
  unfold GenCapRangeB at h
  omega
theorem linkPairB_false_at_28 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 28) K st) :
    False := by
  unfold LinkPairB at h
  omega
theorem linkPairB_false_at_30 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 30) K st) :
    False := by
  unfold LinkPairB at h
  omega
theorem linkPairB_false_at_39 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 39) K st) :
    False := by
  unfold LinkPairB at h
  omega
theorem linkPairB_false_at_48 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 48) K st) :
    False := by
  unfold LinkPairB at h
  omega
theorem linkPairB_false_at_53 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 53) K st) :
    False := by
  unfold LinkPairB at h
  omega
theorem linkPairB_false_at_37 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 37) K st) :
    False := by
  unfold LinkPairB at h
  omega
theorem linkPairB_false_at_46 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 46) K st) :
    False := by
  unfold LinkPairB at h
  omega
theorem linkPairB_at_31 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 31) K st) :
    K = 1 ∧ st = 8 := by
  unfold LinkPairB at h
  omega
theorem linkPairB_at_40 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 40) K st) :
    K = 1 ∧ st = 8 := by
  unfold LinkPairB at h
  omega
theorem linkPairB_at_49 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 49) K st) :
    K = 1 ∧ st = 8 := by
  unfold LinkPairB at h
  omega
theorem linkPairB_at_54 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 54) K st) :
    K = 1 ∧ st = 8 := by
  unfold LinkPairB at h
  omega

/-- The remaining cases of `genB_emit_at` between `pBigBase + 28` and
    `pBigBase + 36`: the reporting allocations at `pBigBase + 28` and
    `pBigBase + 30` (register `1`, status `8`), the store at `pBigBase + 35`
    and the load at `pBigBase + 36`; the other instructions emit no event. -/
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
    rcases instrCases_28_37 F hins hlo hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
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
          exact (linkPairB_false_at_29 hL).elim
      · refine actB_false_of_allocFail (k := 1) (stReg := 8) ?_ ?_ ?_
          ?_ ?_ ?_ hK hdisjK
        · rw [tctl_put_reg_self]
          simp only [Nat.zero_mod]
        · intro hKk
          rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap]
        · intro hKk hR
          subst hKk
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          exact genCapRangeB_false_at_29 hR
        · intro hR
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          rw [hpc]
          refine genStarts_ne hn ?_
          decide
        · intro st hL
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_29 hL).elim
        · intro st hL
          rw [hpc] at hL
          exact linkPairB_false_at_28 hL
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
          exact (linkPairB_at_31 hL).1
      · refine actB_false_of_allocFail (k := 1) (stReg := 8) ?_ ?_ ?_
          ?_ ?_ ?_ hK hdisjK
        · rw [tctl_put_reg_self]
          simp only [Nat.zero_mod]
        · intro hKk
          rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap]
        · intro hKk hR
          subst hKk
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          exact genCapRangeB_false_at_31 hR
        · intro hR
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          rw [hpc]
          refine genStarts_ne hn ?_
          decide
        · intro st hL
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
          exact Or.inl (linkPairB_at_31 hL).2
        · intro st hL
          rw [hpc] at hL
          exact linkPairB_false_at_30 hL
    · cases hem
    · cases hem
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
      refine actB_false_of_putNext ?_ ?_ ?_ hK hdisjK
      · rw [tctl_next_cap, tctl_put_cap, tctl_atJoin_cap]
      · intro hR
        rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc] at hR
        refine genCapRangeB_pred hR ?_
        intro n hn
        rw [hpc]
        refine genStarts_ne hn ?_
        decide
      · intro st hL
        rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hL
        exact (linkPairB_false_at_37 hL).elim

/-- The remaining cases of `genB_emit_at` between `pBigBase + 37` and
    `pBigBase + 45`: the free at `pBigBase + 37`, the allocation at
    `pBigBase + 39` (register `1`, status `8`), the store at `pBigBase + 44`
    and the swap at `pBigBase + 45`; the other instructions emit no event. -/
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
    rcases instrCases_37_46 F hins hlo hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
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
          exact (linkPairB_at_40 hL).1
      · refine actB_false_of_allocFail (k := 1) (stReg := 8) ?_ ?_ ?_
          ?_ ?_ ?_ hK hdisjK
        · rw [tctl_put_reg_self]
          simp only [Nat.zero_mod]
        · intro hKk
          rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap]
        · intro hKk hR
          subst hKk
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          exact genCapRangeB_false_at_40 hR
        · intro hR
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          rw [hpc]
          refine genStarts_ne hn ?_
          decide
        · intro st hL
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
          exact Or.inl (linkPairB_at_40 hL).2
        · intro st hL
          rw [hpc] at hL
          exact linkPairB_false_at_39 hL
    · cases hem
    · cases hem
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
      refine actB_false_of_putNext ?_ ?_ ?_ hK hdisjK
      · rw [tctl_next_cap, tctl_put_cap, tctl_atJoin_cap]
      · intro hR
        rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc] at hR
        refine genCapRangeB_pred hR ?_
        intro n hn
        rw [hpc]
        refine genStarts_ne hn ?_
        decide
      · intro st hL
        rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hL
        exact (linkPairB_false_at_46 hL).elim

/-- The remaining cases of `genB_emit_at` between `pBigBase + 46` and
    `pBigBase + 55`: the frees at `pBigBase + 46` and `pBigBase + 51` and
    the allocations at `pBigBase + 48` and `pBigBase + 53` (register `1`,
    status `8`); the other instructions emit no event. -/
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
    rcases instrCases_46_56 F hins hlo hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
      | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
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
          exact (linkPairB_at_49 hL).1
      · refine actB_false_of_allocFail (k := 1) (stReg := 8) ?_ ?_ ?_
          ?_ ?_ ?_ hK hdisjK
        · rw [tctl_put_reg_self]
          simp only [Nat.zero_mod]
        · intro hKk
          rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap]
        · intro hKk hR
          subst hKk
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          exact genCapRangeB_false_at_49 hR
        · intro hR
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          rw [hpc]
          refine genStarts_ne hn ?_
          decide
        · intro st hL
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
          exact Or.inl (linkPairB_at_49 hL).2
        · intro st hL
          rw [hpc] at hL
          exact linkPairB_false_at_48 hL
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
          exact (linkPairB_at_54 hL).1
      · refine actB_false_of_allocFail (k := 1) (stReg := 8) ?_ ?_ ?_
          ?_ ?_ ?_ hK hdisjK
        · rw [tctl_put_reg_self]
          simp only [Nat.zero_mod]
        · intro hKk
          rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap]
        · intro hKk hR
          subst hKk
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
          exact genCapRangeB_false_at_54 hR
        · intro hR
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          rw [hpc]
          refine genStarts_ne hn ?_
          decide
        · intro st hL
          rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
          exact Or.inl (linkPairB_at_54 hL).2
        · intro st hL
          rw [hpc] at hL
          exact linkPairB_false_at_53 hL
    · cases hem
    · cases hem

end Gabbro.Core.Goal.M1.BigB
