module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.Emit

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem liveB_succ_5 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    label `0` at the next index: a created handle by `hall0`, otherwise its cell
    stays recorded not freed over the emitting event. -/
theorem liveB_succ_5 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed) {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hev2 : ∀ f e0, x.event f = some e0 →
      ((e0.ctx = c ∧ e0.ofHw = false) ∨ e0 = .crash) → (f, e0) ∈ (i, e) :: evs)
    (hincr : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1))
    (hbform : ∀ f e0, f ≤ i → x.event f = some e0 → BEventFormBig hw.pageWords e0)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0)
    {K : Nat} (hact : ActB t.pc K t) (hKsucc : ActB t'.pc K t')
    (hcapEq : t'.cap K = t.cap K) (hlo : pBigBase + 74 ≤ t.pc) (hhi : t.pc < pBigBase + 93) :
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
    | exact hall0 a sz _ _ own lb kd pu hcr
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
                      | (refine (hE K _ ?_ hact ?_ (genB_alive hgenBs hact) ?_) hEqB.symm
                         · omega
                         · exact Or.inl (by unfold GenCapRange GenCapRangeB; omega)
                         · exact genB_alive hgenBs
                             (Or.inl (by unfold GenCapRange GenCapRangeB; omega)))
                      | (simp only [TCtl.next, hpcS, hpc] at hSr; omega)
                  · unfold LinkPair LinkPairB at hLS
                    simp only [TCtl.next, hpcS, hpc] at hLS
                    omega)
           · intro hcon; cases hcon
           · intro c sz3 gn3 ow3 lb3 kd3 pu3 du3 ly3 shp3 hcon
             first
               | (cases hcon <;> omega)
               | (cases hcon
                  exact alloc_base_live_false hdisj hwf hev2 hincr hbform ha2i hcr2
                    ⟨_, _, _, _, hev⟩))
       exact hnocr a1 sz1 own1 l1 kd1 pu1 st2
         ⟨by rw [hcapEq]; exact hcr1, by rw [hcapEq]; exact hcell2, hne2⟩)

theorem liveB_succ_6 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    label `0` at the next index: a created handle by `hall0`, otherwise its cell
    stays recorded not freed over the emitting event. -/
theorem liveB_succ_6 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed) {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hev2 : ∀ f e0, x.event f = some e0 →
      ((e0.ctx = c ∧ e0.ofHw = false) ∨ e0 = .crash) → (f, e0) ∈ (i, e) :: evs)
    (hincr : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1))
    (hbform : ∀ f e0, f ≤ i → x.event f = some e0 → BEventFormBig hw.pageWords e0)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0)
    {K : Nat} (hact : ActB t.pc K t) (hKsucc : ActB t'.pc K t')
    (hcapEq : t'.cap K = t.cap K) (hlo : pBigBase + 93 ≤ t.pc) (hhi : t.pc < pBigBase + 111) :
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
    | exact hall0 a sz _ _ own lb kd pu hcr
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
                      | (refine (hE K _ ?_ hact ?_ (genB_alive hgenBs hact) ?_) hEqB.symm
                         · omega
                         · exact Or.inl (by unfold GenCapRange GenCapRangeB; omega)
                         · exact genB_alive hgenBs
                             (Or.inl (by unfold GenCapRange GenCapRangeB; omega)))
                      | (simp only [TCtl.next, hpcS, hpc] at hSr; omega)
                  · unfold LinkPair LinkPairB at hLS
                    simp only [TCtl.next, hpcS, hpc] at hLS
                    omega)
           · intro hcon; cases hcon
           · intro c sz3 gn3 ow3 lb3 kd3 pu3 du3 ly3 shp3 hcon
             first
               | (cases hcon <;> omega)
               | (cases hcon
                  exact alloc_base_live_false hdisj hwf hev2 hincr hbform ha2i hcr2
                    ⟨_, _, _, _, hev⟩))
       exact hnocr a1 sz1 own1 l1 kd1 pu1 st2
         ⟨by rw [hcapEq]; exact hcr1, by rw [hcapEq]; exact hcell2, hne2⟩)

end Gabbro.Core.Goal.M1.BigB
