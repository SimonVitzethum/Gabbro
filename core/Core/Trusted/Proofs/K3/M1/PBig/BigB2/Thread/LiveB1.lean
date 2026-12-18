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


/-- The top-label case of `liveB_succ`: a handle active before the step
    and unchanged by it keeps a created, recorded-not-freed cell at the
    next index, unless the step's event frees it at its base, crashes, or
    allocates at its base. -/
theorem liveB_top_false {x : Execution} {i : Nat} {t t' : TCtl} {K : Nat} {e : Ev}
    {ja : Nat → Option Nat}
    (hgenBs : GenB x i (t.atJoin ja).pc (t.atJoin ja))
    (hact : ActB t.pc K t)
    (hcapEq : t'.cap K = t.cap K)
    (hev : x.event i = some e)
    (hfree : ∀ c h d shp, e = .free c h d shp → h.base ≠ (t.cap K).base)
    (hcrash : e ≠ .crash)
    (halloc : ∀ c sz gn ow lb kd pu du ly shp,
      e = .alloc c (t.cap K).base sz gn ow lb kd pu du ly shp → False)
    (hnocr : ∀ a size owner l kind purpose st,
      ¬(x.Created a (t'.cap K).base size (t'.cap K).gen owner l kind purpose ∧
        x.cellsAt (i + 1) (t'.cap K).base = some (size, (t'.cap K).gen, st) ∧
        st ≠ CellState.freed)) :
    False := by
  obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ := genB_alive hgenBs hact
  obtain ⟨st2, hcell2, hne2⟩ := cellsAt_alive_of_alive (i + 1) i (t.cap K).base sz1
    (t.cap K).gen st1 (by omega) hcell1 hne1 (by
      intro f e0 hf hf1 hf2
      have hfi : f = i := by omega
      subst hfi
      have hee := Option.some.inj (hev.symm.trans hf)
      subst hee
      exact ⟨hfree, hcrash, halloc⟩)
  exact hnocr a1 sz1 own1 l1 kd1 pu1 st2
    ⟨by rw [hcapEq]; exact hcr1, by rw [hcapEq]; exact hcell2, hne2⟩

theorem genCapRangeB_false_at_6 (h : GenCapRangeB pBigBase (pBigBase + 6) 1) : False := by
  unfold GenCapRangeB at h
  omega

theorem genCapRangeB_false_at_9 (h : GenCapRangeB pBigBase (pBigBase + 9) 2) : False := by
  unfold GenCapRangeB at h
  omega

theorem genCapRangeB_false_at_12 (h : GenCapRangeB pBigBase (pBigBase + 12) 3) : False := by
  unfold GenCapRangeB at h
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

theorem linkPairB_false_at_15 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 15) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_16 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 16) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_17 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 17) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_18 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 18) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_19 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 19) K st) :
    False := by
  unfold LinkPairB at h
  omega

theorem linkPairB_false_at_36 {K st : Nat} (h : LinkPairB pBigBase (pBigBase + 36) K st) :
    False := by
  unfold LinkPairB at h
  omega

end Gabbro.Core.Goal.M1.BigB
