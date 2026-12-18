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
  rcases F.instrCases t.pc ins hins with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  all_goals first
    | exact absurd hpc (by omega)
    | skip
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


/-- An emitting step in the first address range keeps the distinctness of
    active live bases at the next index: two unchanged active handles were
    already distinct before the step, and a handle allocated by the step
    differs in base from every other live handle (freshness of generations
    against the cap history, or, for the empty handle, the generation the
    runtime gives the allocation over the recorded cell). -/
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
  rcases F.instrCases t.pc ins hins with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  all_goals first
    | exact absurd hpc (by omega)
    | skip
  all_goals have hpc' : t'.pc = t.pc + 1 ∨ t'.pc = t.pc := emit_pc_big F hins hem
  all_goals cases hem
  all_goals intro K J hKJ hK' hJ' hlK hlJ
  all_goals rcases hK' with hK' | ⟨stK, hlinkK, hrK⟩
  all_goals rcases hJ' with hJ' | ⟨stJ, hlinkJ, hrJ⟩
  all_goals first
    | (unfold GenCapRange GenCapRangeB at hK'
       rcases hK' with ⟨rfl, hrK⟩ | ⟨rfl, hrK⟩ | ⟨rfl, hrK⟩ | ⟨rfl, hrK⟩)
    | skip
  all_goals first
    | (unfold GenCapRange GenCapRangeB at hJ'
       rcases hJ' with ⟨rfl, hrJ⟩ | ⟨rfl, hrJ⟩ | ⟨rfl, hrJ⟩ | ⟨rfl, hrJ⟩)
    | skip
  all_goals first
    | (unfold LinkPair LinkPairB at hlinkK
       rcases hlinkK with ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩
         | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩
         | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩
         | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩
         | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩)
    | skip
  all_goals first
    | (unfold LinkPair LinkPairB at hlinkJ
       rcases hlinkJ with ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩
         | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩
         | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩
         | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩
         | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩)
    | skip
  all_goals first
    | (refine hE K J hKJ ?_ ?_ ?_ ?_ <;> first
        | exact Or.inl (by unfold GenCapRange GenCapRangeB; omega)
        | exact Or.inr ⟨_, by unfold LinkPair LinkPairB; omega, by assumption⟩
        | exact genB_alive hgenB (Or.inl (by unfold GenCapRange GenCapRangeB; omega))
        | exact genB_alive hgenB
            (Or.inr ⟨_, by unfold LinkPair LinkPairB; omega, by assumption⟩))
    | (intro hEqB
       obtain ⟨aJ, szJ, ownJ, lJ, kdJ, puJ, stJ, hcrJ, hcellJ, hneJ⟩ := hlJ
       obtain ⟨aK, szK, ownK, lK, kdK, puK, stK, hcrK, hcellK, hneK⟩ := hlK
       have hnew := cellsAt_alloc_succ (kind := 0) (ly := 0) hev
       have he := Option.some.inj (hnew.symm.trans hcellK)
       simp only [Prod.mk.injEq] at he
       obtain ⟨-, hgenK, -⟩ := he
       rw [hEqB] at hcellK
       have he2 := Option.some.inj (hcellK.symm.trans hcellJ)
       simp only [Prod.mk.injEq] at he2
       obtain ⟨-, hgenJ, -⟩ := he2
       obtain ⟨cJ, duJ, lyJ, shpJ, hevJ⟩ := hcrJ
       have hevI : x.event i = some (.alloc _ (t'.cap J).base _ (t'.cap J).gen
           _ _ _ _ _ _ _) := by
         rw [← hEqB, ← hgenJ]
         exact hev
       have haaJ : aJ = i := alloc_eq_of_sameGen hfresh hevJ hevI
       by_cases hcapJ0 : t.cap J = noHandle
       · have hactJ : ActB t.pc J t :=
           Or.inl (by unfold GenCapRange GenCapRangeB; omega)
         obtain ⟨aJ2, szJ2, ownJ2, lJ2, kdJ2, puJ2, stJ2, hcrJ2, hcellJ2, hneJ2⟩ :=
           genB_alive hgenB hactJ
         have hcellJ2' : x.cellsAt i (t'.cap J).base =
             some (szJ2, (t'.cap J).gen, stJ2) := hcellJ2
         have hgenf : _ = ((x.cellsAt i (t'.cap J).base).elim 0 fun c => c.2.1 + 1) := by
           rw [← hEqB]
           assumption
         have hstep : (t'.cap K).gen = (t'.cap J).gen + 1 := by
           rw [← hgenK, hgenf, hcellJ2']
         have hgen0 : (t'.cap J).gen = 0 := congrArg Handle.gen hcapJ0
         omega
       · obtain ⟨aJ', szJ', ownJ', lJ', kdJ', puJ', hcrJ', haJ'i⟩ :=
           hcapB.1 J hcapJ0
         have hcrJ'' : x.Created aJ' (t'.cap J).base szJ' (t'.cap J).gen ownJ'
             lJ' kdJ' puJ' := hcrJ'
         obtain ⟨cJ', duJ', lyJ', shpJ', hevJ'⟩ := hcrJ''
         have haaJJ : aJ' = aJ := alloc_eq_of_sameGen hfresh hevJ' hevJ
         omega)
    | (intro hEqB
       obtain ⟨aJ, szJ, ownJ, lJ, kdJ, puJ, stJ, hcrJ, hcellJ, hneJ⟩ := hlJ
       obtain ⟨aK, szK, ownK, lK, kdK, puK, stK, hcrK, hcellK, hneK⟩ := hlK
       have hnew := cellsAt_alloc_succ (kind := 0) (ly := 0) hev
       have he := Option.some.inj (hnew.symm.trans hcellJ)
       simp only [Prod.mk.injEq] at he
       obtain ⟨-, hgenJ, -⟩ := he
       rw [← hEqB] at hcellJ
       have he2 := Option.some.inj (hcellJ.symm.trans hcellK)
       simp only [Prod.mk.injEq] at he2
       obtain ⟨-, hgenK, -⟩ := he2
       obtain ⟨cK, duK, lyK, shpK, hevK⟩ := hcrK
       have hevI : x.event i = some (.alloc _ (t'.cap K).base _ (t'.cap K).gen
           _ _ _ _ _ _ _) := by
         rw [hEqB, ← hgenK]
         exact hev
       have haaK : aK = i := alloc_eq_of_sameGen hfresh hevK hevI
       by_cases hcapK0 : t.cap K = noHandle
       · have hactK : ActB t.pc K t :=
           Or.inl (by unfold GenCapRange GenCapRangeB; omega)
         obtain ⟨aK2, szK2, ownK2, lK2, kdK2, puK2, stK2, hcrK2, hcellK2, hneK2⟩ :=
           genB_alive hgenB hactK
         have hcellK2' : x.cellsAt i (t'.cap K).base =
             some (szK2, (t'.cap K).gen, stK2) := hcellK2
         have hgenf : _ = ((x.cellsAt i (t'.cap K).base).elim 0 fun c => c.2.1 + 1) := by
           rw [hEqB]
           assumption
         have hstep : (t'.cap J).gen = (t'.cap K).gen + 1 := by
           rw [← hgenJ, hgenf, hcellK2']
         have hgen0 : (t'.cap K).gen = 0 := congrArg Handle.gen hcapK0
         omega
       · obtain ⟨aK', szK', ownK', lK', kdK', puK', hcrK', haK'i⟩ :=
           hcapB.1 K hcapK0
         have hcrK'' : x.Created aK' (t'.cap K).base szK' (t'.cap K).gen ownK'
             lK' kdK' puK' := hcrK'
         obtain ⟨cK', duK', lyK', shpK', hevK'⟩ := hcrK''
         have haaKK : aK' = aK := alloc_eq_of_sameGen hfresh hevK' hevK
         omega)
    | (exfalso
       omega)
    | (exfalso
       simp only [TCtl.put, ↓reduceIte] at hrK
       omega)
    | (exfalso
       simp only [TCtl.put, ↓reduceIte] at hrJ
       omega)

end Gabbro.Core.Goal.M1.BigB
