module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.EmitBCases
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.Emit
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitQuar

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- An unchanged handle of a register active before and after the step keeps
    label `0` at the next index: a created handle by `hall0`, otherwise its cell
    stays recorded not freed over the emitting event. -/
theorem liveB_succ_1 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed)
    (hfresh : ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂, a ≠ b →
      x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) →
      x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂) → False)
    {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    (hhist : CapHistEnds x i)
    {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0)
    {K : Nat} (hact : ActB t.pc K t) (hKsucc : ActB t'.pc K t')
    (hcapEq : t'.cap K = t.cap K) (hhi : t.pc < pBigBase + 19) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  subst hc0
  have hgenBs : GenB x i (t.atJoin (M.code p_big).joinAt).pc
      (t.atJoin (M.code p_big).joinAt) := hgenB
  rcases instrCases_0_19 F hins hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  all_goals cases hem
  all_goals intro lb hl
  all_goals rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
  all_goals first
    | exact hall0 a _ sz _ own lb kd pu hcr
    | (exfalso
       obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ :=
         genB_alive hgenBs hact
       obtain ⟨a2, own2, l2, kd2, pu2, hcr2, ha2i⟩ :=
         cellsAt_some_created i (t.cap K).base sz1 (t.cap K).gen st1 hcell1
       obtain ⟨st2, hcell2, hne2⟩ := cellsAt_alive_of_alive (i + 1) i
         (t.cap K).base sz1 (t.cap K).gen st1 (by omega) hcell1 hne1 (by
           intro f e0 hf hf1 hf2
           have hfi : f = i := by omega
           subst hfi
           have hee := Option.some.inj (hev.symm.trans hf)
           subst hee
           refine ⟨?_, ?_, ?_⟩
           · intro c h d shp hcon hEqB
             have hpcS : (t.atJoin (M.code p_big).joinAt).pc = t.pc := rfl
             first
               | (cases hcon <;> omega)
               | (cases hcon
                  rcases hKsucc with hS | ⟨s2, hLS, hrS⟩
                  · unfold GenCapRange GenCapRangeB at hS
                    rcases hS with ⟨rfl, hSr⟩ | ⟨rfl, hSr⟩ | ⟨rfl, hSr⟩ | ⟨rfl, hSr⟩
                    all_goals first
                      | (refine (hE _ _ ?_ hact ?_ (genB_alive hgenBs hact) ?_) hEqB.symm
                         · omega
                         · exact Or.inl (by unfold GenCapRange GenCapRangeB; omega)
                         · exact genB_alive hgenBs
                             (Or.inl (by unfold GenCapRange GenCapRangeB; omega)))
                      | (rw [show ((t.atJoin (M.code p_big).joinAt).next).pc = t.pc + 1 from rfl, hpc] at hSr; omega)
                  · unfold LinkPair LinkPairB at hLS
                    simp only [TCtl.next, hpcS, hpc] at hLS
                    omega)
           · intro hcon; cases hcon
           · intro c sz3 gn3 ow3 lb3 kd3 pu3 du3 ly3 shp3 hcon
             first
               | (cases hcon <;> omega)
               | (cases hcon
                  exact alloc_base_live_false' hdisj hwf hfresh hhist ⟨_, _, _, _, hev⟩ hcell1 hne1))
       exact hnocr a1 sz1 own1 l1 kd1 pu1 st2
         ⟨by rw [hcapEq]; exact hcr1, by rw [hcapEq]; exact hcell2, hne2⟩)


/-- The free case of the top-label step of `liveB_succ_2`: a freed handle
    at the base of the unchanged active handle `K` contradicts the
    distinctness of active live bases, unless `K` is the freed register. -/
theorem liveB_free_false {x : Execution} {i : Nat} {t : TCtl} {K k m : Nat}
    {ja : Nat → Option Nat}
    (hE : BasesDistB x i t)
    (hgenBs : GenB x i (t.atJoin ja).pc (t.atJoin ja))
    (hact : ActB t.pc K t)
    (hactk : ActB t.pc k t)
    (hKsucc : ActB (t.atJoin ja).next.pc K (t.atJoin ja).next)
    (hpc : t.pc = pBigBase + m)
    (hkfalse : GenCapRangeB pBigBase (pBigBase + (m + 1)) k → False)
    (hlinkfalse : ∀ st, LinkPairB pBigBase (pBigBase + (m + 1)) K st → False)
    (hEqB : ((t.atJoin ja).cap k).base = (t.cap K).base) : False := by
  rcases hKsucc with hS | ⟨s2, hLS, hrS⟩
  · rw [show ((t.atJoin ja).next).pc = t.pc + 1 from rfl] at hS
    by_cases hKk : K = k
    · subst hKk
      apply hkfalse
      rwa [hpc] at hS
    · refine (hE K k hKk hact hactk (genB_alive hgenBs hact) (genB_alive hgenBs hactk)) ?_
      exact hEqB.symm
  · rw [show ((t.atJoin ja).next).pc = t.pc + 1 from rfl, hpc] at hLS
    exact hlinkfalse s2 hLS

theorem liveB_succ_2 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed)
    (hfresh : ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂, a ≠ b →
      x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) →
      x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂) → False)
    {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    (hhist : CapHistEnds x i)
    {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0)
    {K : Nat} (hact : ActB t.pc K t) (hKsucc : ActB t'.pc K t')
    (hcapEq : t'.cap K = t.cap K) (hlo : pBigBase + 19 ≤ t.pc) (hhi : t.pc < pBigBase + 37) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  subst hc0
  have hgenBs : GenB x i (t.atJoin (M.code p_big).joinAt).pc
      (t.atJoin (M.code p_big).joinAt) := hgenB
  rcases instrCases_19_37 F hins hlo hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  · cases hem
  · cases hem
    intro lb hl
    rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
    · exact hall0 a _ sz _ own lb kd pu hcr
    · refine (liveB_top_false hgenBs hact hcapEq hev ?_ ?_ ?_ hnocr).elim
      · intro c h d shp hcon hEqB
        cases hcon
        exact liveB_free_false hE hgenBs hact (by rw [hpc]; exact Or.inl genCapRangeB_at_20)
          hKsucc hpc genCapRangeB_false_at_21 (fun st hLS => linkPairB_false_at_21 hLS) hEqB
      · intro hcon
        cases hcon
      · intro c sz gn ow lb kd pu du ly shp hcon
        cases hcon
  · cases hem
    intro lb hl
    rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
    · exact hall0 a _ sz _ own lb kd pu hcr
    · refine (liveB_top_false hgenBs hact hcapEq hev ?_ ?_ ?_ hnocr).elim
      · intro c h d shp hcon hEqB
        cases hcon
        exact liveB_free_false hE hgenBs hact (by rw [hpc]; exact Or.inl genCapRangeB_at_21)
          hKsucc hpc genCapRangeB_false_at_22 (fun st hLS => linkPairB_false_at_22 hLS) hEqB
      · intro hcon
        cases hcon
      · intro c sz gn ow lb kd pu du ly shp hcon
        cases hcon
  · cases hem
  · cases hem
    · intro lb hl
      rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
      · exact hall0 a _ sz _ own lb kd pu hcr
      · obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ := genB_alive hgenBs hact
        refine (liveB_top_false hgenBs hact hcapEq hev ?_ ?_ ?_ hnocr).elim
        · intro c h d shp hcon hEqB
          cases hcon
        · intro hcon
          cases hcon
        · intro c sz gn ow lb kd pu du ly shp hcon
          cases hcon
          exact alloc_base_live_false' hdisj hwf hfresh hhist ⟨_, _, _, _, hev⟩ hcell1 hne1
    · intro lb hl
      rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
      · exact hall0 a _ sz _ own lb kd pu hcr
      · refine (liveB_top_false hgenBs hact hcapEq hev ?_ ?_ ?_ hnocr).elim
        · intro c h d shp hcon hEqB
          cases hcon
        · intro hcon
          cases hcon
        · intro c sz gn ow lb kd pu du ly shp hcon
          cases hcon
  · cases hem
  · cases hem
  · cases hem
    intro lb hl
    rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
    · exact hall0 a _ sz _ own lb kd pu hcr
    · refine (liveB_top_false hgenBs hact hcapEq hev ?_ ?_ ?_ hnocr).elim
      · intro c h d shp hcon hEqB
        cases hcon
        exact liveB_free_false hE hgenBs hact (by rw [hpc]; exact Or.inl genCapRangeB_at_26)
          hKsucc hpc genCapRangeB_false_at_27 (fun st hLS => linkPairB_false_at_27 hLS) hEqB
      · intro hcon
        cases hcon
      · intro c sz gn ow lb kd pu du ly shp hcon
        cases hcon
  · cases hem
  · cases hem
    · intro lb hl
      rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
      · exact hall0 a _ sz _ own lb kd pu hcr
      · obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ := genB_alive hgenBs hact
        refine (liveB_top_false hgenBs hact hcapEq hev ?_ ?_ ?_ hnocr).elim
        · intro c h d shp hcon hEqB
          cases hcon
        · intro hcon
          cases hcon
        · intro c sz gn ow lb kd pu du ly shp hcon
          cases hcon
          exact alloc_base_live_false' hdisj hwf hfresh hhist ⟨_, _, _, _, hev⟩ hcell1 hne1
    · intro lb hl
      rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
      · exact hall0 a _ sz _ own lb kd pu hcr
      · refine (liveB_top_false hgenBs hact hcapEq hev ?_ ?_ ?_ hnocr).elim
        · intro c h d shp hcon hEqB
          cases hcon
        · intro hcon
          cases hcon
        · intro c sz gn ow lb kd pu du ly shp hcon
          cases hcon
  · cases hem
  · cases hem
    · intro lb hl
      rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
      · exact hall0 a _ sz _ own lb kd pu hcr
      · obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ := genB_alive hgenBs hact
        refine (liveB_top_false hgenBs hact hcapEq hev ?_ ?_ ?_ hnocr).elim
        · intro c h d shp hcon hEqB
          cases hcon
        · intro hcon
          cases hcon
        · intro c sz gn ow lb kd pu du ly shp hcon
          cases hcon
          exact alloc_base_live_false' hdisj hwf hfresh hhist ⟨_, _, _, _, hev⟩ hcell1 hne1
    · intro lb hl
      rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
      · exact hall0 a _ sz _ own lb kd pu hcr
      · refine (liveB_top_false hgenBs hact hcapEq hev ?_ ?_ ?_ hnocr).elim
        · intro c h d shp hcon hEqB
          cases hcon
        · intro hcon
          cases hcon
        · intro c sz gn ow lb kd pu du ly shp hcon
          cases hcon
  · cases hem
  · cases hem
  · cases hem
  · cases hem
  · cases hem
    intro lb hl
    rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
    · exact hall0 a _ sz _ own lb kd pu hcr
    · refine (liveB_top_false hgenBs hact hcapEq hev ?_ ?_ ?_ hnocr).elim
      · intro c h d shp hcon hEqB
        cases hcon
      · intro hcon
        cases hcon
      · intro c sz gn ow lb kd pu du ly shp hcon
        cases hcon
  · cases hem
    intro lb hl
    rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
    · exact hall0 a _ sz _ own lb kd pu hcr
    · refine (liveB_top_false hgenBs hact hcapEq hev ?_ ?_ ?_ hnocr).elim
      · intro c h d shp hcon hEqB
        cases hcon
      · intro hcon
        cases hcon
      · intro c sz gn ow lb kd pu du ly shp hcon
        cases hcon


theorem basesDistB_succ_1 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed)
    (hfresh : ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂, a ≠ b →
      x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) →
      x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂) → False)
    {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    (hhist : CapHistEnds x i)
    {t t' : TCtl} {ins : Instr}
    (hcapB : CapHistB x i t) (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hhi : t.pc < pBigBase + 19) :
    BasesDistB x (i + 1) t' := by
  subst hc0
  rcases instrCases_0_19 F hins hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  · cases hem
  · cases hem
  · cases hem
  · cases hem
  · cases hem
  · cases hem
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 1
      · subst hKk
        exact basesDistB_alloc hfresh hcapB hgenB emitAlloc_cap_self
          (by rw [emitAlloc_cap_ne (show J ≠ 1 from fun hJ => hKJ hJ.symm), tctl_atJoin_cap])
          hev (by assumption)
          (actB_of_alloc_ne hJ' (show J ≠ 1 from fun hJ => hKJ hJ.symm)
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_6 hL).1))
          hlK hlJ
      · by_cases hJk : J = 1
        · subst hJk
          exact Ne.symm (basesDistB_alloc hfresh hcapB hgenB emitAlloc_cap_self
            (by rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap])
            hev (by assumption)
            (actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_6 hL).1))
            hlJ hlK)
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_6 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_6 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 1
      · subst hKk
        exact (actB_false_of_allocFail_k
          (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
          (by intro hR
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
              exact genCapRangeB_false_at_6 hR)
          (by intro st hL
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
              exact (linkPairB_at_6 hL).2)
          hK').elim
      · by_cases hJk : J = 1
        · subst hJk
          exact (actB_false_of_allocFail_k
            (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                exact genCapRangeB_false_at_6 hR)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_6 hL).2)
            hJ').elim
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_6 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_6 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
  · cases hem
  · cases hem
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 2
      · subst hKk
        exact basesDistB_alloc hfresh hcapB hgenB emitAlloc_cap_self
          (by rw [emitAlloc_cap_ne (show J ≠ 2 from fun hJ => hKJ hJ.symm), tctl_atJoin_cap])
          hev (by assumption)
          (actB_of_alloc_ne hJ' (show J ≠ 2 from fun hJ => hKJ hJ.symm)
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_9 hL).1))
          hlK hlJ
      · by_cases hJk : J = 2
        · subst hJk
          exact Ne.symm (basesDistB_alloc hfresh hcapB hgenB emitAlloc_cap_self
            (by rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap])
            hev (by assumption)
            (actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_9 hL).1))
            hlJ hlK)
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_9 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_9 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 2
      · subst hKk
        exact (actB_false_of_allocFail_k
          (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
          (by intro hR
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
              exact genCapRangeB_false_at_9 hR)
          (by intro st hL
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
              exact (linkPairB_at_9 hL).2)
          hK').elim
      · by_cases hJk : J = 2
        · subst hJk
          exact (actB_false_of_allocFail_k
            (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                exact genCapRangeB_false_at_9 hR)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_9 hL).2)
            hJ').elim
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_9 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_9 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
  · cases hem
  · cases hem
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 3
      · subst hKk
        exact basesDistB_alloc hfresh hcapB hgenB emitAlloc_cap_self
          (by rw [emitAlloc_cap_ne (show J ≠ 3 from fun hJ => hKJ hJ.symm), tctl_atJoin_cap])
          hev (by assumption)
          (actB_of_alloc_ne hJ' (show J ≠ 3 from fun hJ => hKJ hJ.symm)
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_12 hL).1))
          hlK hlJ
      · by_cases hJk : J = 3
        · subst hJk
          exact Ne.symm (basesDistB_alloc hfresh hcapB hgenB emitAlloc_cap_self
            (by rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap])
            hev (by assumption)
            (actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_12 hL).1))
            hlJ hlK)
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_12 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_12 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 3
      · subst hKk
        exact (actB_false_of_allocFail_k
          (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
          (by intro hR
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
              exact genCapRangeB_false_at_12 hR)
          (by intro st hL
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
              exact (linkPairB_at_12 hL).2)
          hK').elim
      · by_cases hJk : J = 3
        · subst hJk
          exact (actB_false_of_allocFail_k
            (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                exact genCapRangeB_false_at_12 hR)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_12 hL).2)
            hJ').elim
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_12 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_12 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
  · cases hem
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 15) (m := 14) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 14) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_15 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 15) (m := 14) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 14) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_15 hL).elim)
    exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 16) (m := 15) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 15) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_16 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 16) (m := 15) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 15) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_16 hL).elim)
    exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 17) (m := 16) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 16) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_17 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 17) (m := 16) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 16) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_17 hL).elim)
    exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 18) (m := 17) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 17) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_18 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 18) (m := 17) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 17) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_18 hL).elim)
    exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 19) (m := 18) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 18) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_19 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 19) (m := 18) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne (m := 18) hn ?_
          decide)
      (by intro st hL
          exact (linkPairB_false_at_19 hL).elim)
    exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)

end Gabbro.Core.Goal.M1.BigB
