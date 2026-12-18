module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.Dist

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The emitting step of the thread classification for `p_big` over machine B,
  with the generation facts indexed by the execution index: at the emitting
  index `i` the step keeps `GenB` at `i + 1`. A created handle is labelled `0`
  by `hall0`; a handle unchanged by the step and live at `i` stays live at
  `i + 1` unless the event at `i` ends it: an allocation at its base is
  excluded by disjointness (the free or crash between the overlapping cells
  would be an event of this thread before `i`, hence in its event list), a free
  at its base by the distinctness of active live bases (the freed register is
  active and live at the free address) or, for the freed register itself, by
  the successor address leaving its range; a freshly allocated handle is live
  at `i + 1` by its allocation over the top label. The full step to the next
  thread index is in `EmitB`.
-/

/-- The successor address of an emitting step of `p_big` advances by one, or stays
    (a waiting lock). -/
theorem emit_pc_big {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    {dur : Instr → Nat} {c : Ctx} {i : Nat} {e : Ev} {t t' : TCtl} {ins : Instr}
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t') :
    t'.pc = t.pc + 1 ∨ t'.pc = t.pc := by
  cases hem <;> first
    | exact Or.inl rfl
    | exact Or.inr rfl

/-- A free event in classified form acts for context `0`. -/
theorem ctx_eq_zero_of_free_form {pw : Nat} {c : Nat} {h : Handle} {d shp : Nat}
    (hform : BEventFormBig pw (.free c h d shp)) : c = 0 := by
  rcases hform with ⟨_, _, _, _, _, _, _, hh, _, _, _⟩ | ⟨_, _, _, _, _, hh, _, _⟩ | ⟨_, _, _, _, hh, _⟩
    | ⟨_, hh⟩ | ⟨_, _, _, _, hh, _⟩ | ⟨_, _, _, _, _, _, hh, _⟩ | ⟨_, _, _, _, _, hh, _⟩
    | ⟨_, _, _, hh, _⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩
    | ⟨_, _, _, _, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, _, _, _, hh⟩ | hh | hh | hh | hh
    | hh | hh | hh | ⟨_, hh, _⟩ | hh | ⟨_, hh, _⟩ | ⟨_, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩
    | ⟨_, hh, _, _⟩ | hh | ⟨_, _, _, _, _, _, hh, _, _⟩ | hh | ⟨_, hh, _⟩ | ⟨_, _, hh⟩ | ⟨_, hh⟩
  <;> cases hh
  rfl

/-- No allocation at the base of a cell created earlier can stand at index `i`
    when every event of this thread up to `i` is in its list: disjointness puts
    a free or a crash between the two creations, and each lies before `i`. -/
theorem alloc_base_live_false {x : Execution} {pw : Nat} (hdisj : Disjoint x)
    (hwf : x.WellFormed) {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    (hev2 : ∀ f e0, x.event f = some e0 →
      ((e0.ctx = 0 ∧ e0.ofHw = false) ∨ e0 = .crash) → (f, e0) ∈ (i, e) :: evs)
    (hincr : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1))
    (hbform : ∀ f e0, f ≤ i → x.event f = some e0 → BEventFormBig pw e0)
    {a base sz g sz2 gn2 ow1 ow2 l1 l2 pu1 pu2 : Nat} {kd1 kd2 : CellKind}
    (ha : a < i) (hcrA : x.Created a base sz g ow1 l1 kd1 pu1)
    (hcri : x.Created i base sz2 gn2 ow2 l2 kd2 pu2) : False := by
  have hmemge : ∀ {f : Nat} {e0 : Ev}, (f, e0) ∈ (i, e) :: evs → i ≤ f := by
    intro f e0 hm
    rcases List.mem_cons.mp hm with hEq | hm
    · have hfi : f = i := congrArg Prod.fst hEq
      omega
    · exact Nat.le_of_lt ((List.pairwise_cons.mp hincr).1 (f, e0) hm)
  have hsz1 : 0 < sz := (hdisj.1 a base sz g ow1 l1 kd1 pu1 hcrA).1
  have hsz2 : 0 < sz2 := (hdisj.1 i base sz2 gn2 ow2 l2 kd2 pu2 hcri).1
  obtain ⟨-, -, hc⟩ := hdisj.2 a i base sz g ow1 l1 kd1 pu1 base sz2 gn2 ow2 l2 kd2 pu2
    hcrA hcri (by omega) (by omega) (by omega)
  rcases hc with ⟨f, hfree, hHb⟩ | ⟨f, hfree, hHb⟩ | hcr | hcr
  · obtain ⟨cf, hh, df, shpf, hfev, -, -⟩ := hfree
    have hfi : f < i := hwf.hbForward f i hHb
    have hcf0 : cf = 0 := ctx_eq_zero_of_free_form
      (hbform f (.free cf hh df shpf) (by omega) hfev)
    have hmem := hev2 f (.free cf hh df shpf) hfev (Or.inl ⟨hcf0, rfl⟩)
    have hle := hmemge hmem
    omega
  · obtain ⟨cf, hh, df, shpf, hfev, -, -⟩ := hfree
    have hfa : f < a := hwf.hbForward f a hHb
    have hcf0 : cf = 0 := ctx_eq_zero_of_free_form
      (hbform f (.free cf hh df shpf) (by omega) hfev)
    have hmem := hev2 f (.free cf hh df shpf) hfev (Or.inl ⟨hcf0, rfl⟩)
    have hle := hmemge hmem
    omega
  · obtain ⟨k, hk, hHb1, hHb2⟩ := hcr
    have hak : a < k := hwf.hbForward a k hHb1
    have hki : k < i := hwf.hbForward k i hHb2
    have hmem := hev2 k .crash hk (Or.inr rfl)
    have hle := hmemge hmem
    omega
  · obtain ⟨k, -, hHb1, hHb2⟩ := hcr
    have hik : i < k := hwf.hbForward i k hHb1
    have hka : k < a := hwf.hbForward k a hHb2
    omega

/-- An emitting step of `p_big` keeps the generation facts at the next index. -/
theorem genB_emit_at {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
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
      x.Created a base size gen owner l kind purpose → l = 0) :
    GenB x (i + 1) t'.pc t' := by
  subst hc0
  have hmemge : ∀ {f : Nat} {e0 : Ev}, (f, e0) ∈ (i, e) :: evs → i ≤ f := by
    intro f e0 hm
    rcases List.mem_cons.mp hm with hEq | hm
    · have hfi : f = i := congrArg Prod.fst hEq
      omega
    · exact Nat.le_of_lt ((List.pairwise_cons.mp hincr).1 (f, e0) hm)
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
  all_goals have hpc' := emit_pc_big F hins hem
  all_goals cases hem
  all_goals intro K hK lb hl
  all_goals rcases hl with ⟨a, sz, own, kd, pu, stt, hcr, -, -⟩ | ⟨hnocr, htop⟩
  all_goals first
    | exact hall0 a sz _ _ own lb kd pu hcr
    | (exfalso
       rcases hpc' with hsucc | hstay
       · rw [hsucc] at hK
         rcases hK with hR | ⟨st2, hL, hr2⟩
         · have hK4 : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by
             unfold GenCapRange GenCapRangeB at hR
             rcases hR with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
             · exact Or.inl rfl
             · exact Or.inr (Or.inl rfl)
             · exact Or.inr (Or.inr (Or.inl rfl))
             · exact Or.inr (Or.inr (Or.inr rfl))
           rcases hK4 with rfl | rfl | rfl | rfl
           · rcases genCapRangeB_succ1 hR with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
             | h1 | h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (by_cases hcapEq : t'.cap K = t.cap K
                    · obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ :=
                        genB_alive hgenBs (Or.inl h1)
                      obtain ⟨a2, own2, l2, kd2, pu2, hcr2, ha2i⟩ :=
                        cellsAt_some_created i (t.cap K).base sz1 (t.cap K).gen st1 hcell1
                      obtain ⟨st2, hcell2, hne2⟩ := cellsAt_alive_of_alive (i + 1) i
                        (t.cap K).base sz1 (t.cap K).gen st1 (by omega) hcell1 hne1 (by
                          intro f e0 hf hf1 hf2
                          have hfi : f = i := by omega
                          subst hfi
                          have hee : e = e0 := Option.some.inj (hev.symm.trans hf)
                          subst hee
                          refine ⟨?_, ?_, ?_⟩
                          · intro c h d shp hcon hEqB
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 refine (hE K _ ?_ (Or.inl h1) ?_
                                   (genB_alive hgenBs (Or.inl h1))
                                   (genB_alive hgenBs (Or.inl (by
                                     unfold GenCapRange GenCapRangeB; omega)))) hEqB.symm
                                 · omega
                                 · exact Or.inl (by unfold GenCapRange GenCapRangeB; omega))
                              | (unfold GenCapRange GenCapRangeB at hR; simp only [hpc] at hR; omega)
                          · intro hcon; cases hcon
                          · intro c sz3 gn3 ow3 lb3 kd3 pu3 du3 ly3 shp3 hcon
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 exact alloc_base_live_false hdisj hwf hev2 hincr hbform ha2i hcr2
                                   ⟨c, du3, ly3, shp3, hev⟩))
                      exact hnocr a1 sz1 own1 l1 kd1 pu1 st2
                        ⟨by rw [hcapEq]; exact hcr1, by rw [hcapEq]; exact hcell2, hne2⟩
                    · first
                        | exact (hcapEq rfl).elim
                        | exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev, cellsAt_alloc_succ hev,
                            by intro hcon; cases hcon⟩)
               | (rcases genCapRangeB_succ2 hR with h1 | h1 | h1
                  all_goals first
                    | exact absurd h1 (by simp only [hpc]; omega)
                    | (by_cases hcapEq : t'.cap K = t.cap K
                    · obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ :=
                        genB_alive hgenBs (Or.inl h1)
                      obtain ⟨a2, own2, l2, kd2, pu2, hcr2, ha2i⟩ :=
                        cellsAt_some_created i (t.cap K).base sz1 (t.cap K).gen st1 hcell1
                      obtain ⟨st2, hcell2, hne2⟩ := cellsAt_alive_of_alive (i + 1) i
                        (t.cap K).base sz1 (t.cap K).gen st1 (by omega) hcell1 hne1 (by
                          intro f e0 hf hf1 hf2
                          have hfi : f = i := by omega
                          subst hfi
                          have hee : e = e0 := Option.some.inj (hev.symm.trans hf)
                          subst hee
                          refine ⟨?_, ?_, ?_⟩
                          · intro c h d shp hcon hEqB
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 refine (hE K _ ?_ (Or.inl h1) ?_
                                   (genB_alive hgenBs (Or.inl h1))
                                   (genB_alive hgenBs (Or.inl (by
                                     unfold GenCapRange GenCapRangeB; omega)))) hEqB.symm
                                 · omega
                                 · exact Or.inl (by unfold GenCapRange GenCapRangeB; omega))
                              | (unfold GenCapRange GenCapRangeB at hR; simp only [hpc] at hR; omega)
                          · intro hcon; cases hcon
                          · intro c sz3 gn3 ow3 lb3 kd3 pu3 du3 ly3 shp3 hcon
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 exact alloc_base_live_false hdisj hwf hev2 hincr hbform ha2i hcr2
                                   ⟨c, du3, ly3, shp3, hev⟩))
                      exact hnocr a1 sz1 own1 l1 kd1 pu1 st2
                        ⟨by rw [hcapEq]; exact hcr1, by rw [hcapEq]; exact hcell2, hne2⟩
                    · first
                        | exact (hcapEq rfl).elim
                        | exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev, cellsAt_alloc_succ hev,
                            by intro hcon; cases hcon⟩)
               | (rcases genCapRangeB_succ3 hR with h1 | h1
                  all_goals first
                    | exact absurd h1 (by simp only [hpc]; omega)
                    | (by_cases hcapEq : t'.cap K = t.cap K
                    · obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ :=
                        genB_alive hgenBs (Or.inl h1)
                      obtain ⟨a2, own2, l2, kd2, pu2, hcr2, ha2i⟩ :=
                        cellsAt_some_created i (t.cap K).base sz1 (t.cap K).gen st1 hcell1
                      obtain ⟨st2, hcell2, hne2⟩ := cellsAt_alive_of_alive (i + 1) i
                        (t.cap K).base sz1 (t.cap K).gen st1 (by omega) hcell1 hne1 (by
                          intro f e0 hf hf1 hf2
                          have hfi : f = i := by omega
                          subst hfi
                          have hee : e = e0 := Option.some.inj (hev.symm.trans hf)
                          subst hee
                          refine ⟨?_, ?_, ?_⟩
                          · intro c h d shp hcon hEqB
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 refine (hE K _ ?_ (Or.inl h1) ?_
                                   (genB_alive hgenBs (Or.inl h1))
                                   (genB_alive hgenBs (Or.inl (by
                                     unfold GenCapRange GenCapRangeB; omega)))) hEqB.symm
                                 · omega
                                 · exact Or.inl (by unfold GenCapRange GenCapRangeB; omega))
                              | (unfold GenCapRange GenCapRangeB at hR; simp only [hpc] at hR; omega)
                          · intro hcon; cases hcon
                          · intro c sz3 gn3 ow3 lb3 kd3 pu3 du3 ly3 shp3 hcon
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 exact alloc_base_live_false hdisj hwf hev2 hincr hbform ha2i hcr2
                                   ⟨c, du3, ly3, shp3, hev⟩))
                      exact hnocr a1 sz1 own1 l1 kd1 pu1 st2
                        ⟨by rw [hcapEq]; exact hcr1, by rw [hcapEq]; exact hcell2, hne2⟩
                    · first
                        | exact (hcapEq rfl).elim
                        | exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev, cellsAt_alloc_succ hev,
                            by intro hcon; cases hcon⟩)
               | (rcases genCapRangeB_succ4 hR with h1 | h1
                  all_goals first
                    | exact absurd h1 (by simp only [hpc]; omega)
                    | (by_cases hcapEq : t'.cap K = t.cap K
                    · obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ :=
                        genB_alive hgenBs (Or.inl h1)
                      obtain ⟨a2, own2, l2, kd2, pu2, hcr2, ha2i⟩ :=
                        cellsAt_some_created i (t.cap K).base sz1 (t.cap K).gen st1 hcell1
                      obtain ⟨st2, hcell2, hne2⟩ := cellsAt_alive_of_alive (i + 1) i
                        (t.cap K).base sz1 (t.cap K).gen st1 (by omega) hcell1 hne1 (by
                          intro f e0 hf hf1 hf2
                          have hfi : f = i := by omega
                          subst hfi
                          have hee : e = e0 := Option.some.inj (hev.symm.trans hf)
                          subst hee
                          refine ⟨?_, ?_, ?_⟩
                          · intro c h d shp hcon hEqB
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 refine (hE K _ ?_ (Or.inl h1) ?_
                                   (genB_alive hgenBs (Or.inl h1))
                                   (genB_alive hgenBs (Or.inl (by
                                     unfold GenCapRange GenCapRangeB; omega)))) hEqB.symm
                                 · omega
                                 · exact Or.inl (by unfold GenCapRange GenCapRangeB; omega))
                              | (unfold GenCapRange GenCapRangeB at hR; simp only [hpc] at hR; omega)
                          · intro hcon; cases hcon
                          · intro c sz3 gn3 ow3 lb3 kd3 pu3 du3 ly3 shp3 hcon
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 exact alloc_base_live_false hdisj hwf hev2 hincr hbform ha2i hcr2
                                   ⟨c, du3, ly3, shp3, hev⟩))
                      exact hnocr a1 sz1 own1 l1 kd1 pu1 st2
                        ⟨by rw [hcapEq]; exact hcr1, by rw [hcapEq]; exact hcell2, hne2⟩
                    · first
                        | exact (hcapEq rfl).elim
                        | exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev, cellsAt_alloc_succ hev,
                            by intro hcon; cases hcon⟩)
           · rcases genCapRangeB_succ2 hR with h1 | h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (by_cases hcapEq : t'.cap K = t.cap K
                    · obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ :=
                        genB_alive hgenBs (Or.inl h1)
                      obtain ⟨a2, own2, l2, kd2, pu2, hcr2, ha2i⟩ :=
                        cellsAt_some_created i (t.cap K).base sz1 (t.cap K).gen st1 hcell1
                      obtain ⟨st2, hcell2, hne2⟩ := cellsAt_alive_of_alive (i + 1) i
                        (t.cap K).base sz1 (t.cap K).gen st1 (by omega) hcell1 hne1 (by
                          intro f e0 hf hf1 hf2
                          have hfi : f = i := by omega
                          subst hfi
                          have hee : e = e0 := Option.some.inj (hev.symm.trans hf)
                          subst hee
                          refine ⟨?_, ?_, ?_⟩
                          · intro c h d shp hcon hEqB
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 refine (hE K _ ?_ (Or.inl h1) ?_
                                   (genB_alive hgenBs (Or.inl h1))
                                   (genB_alive hgenBs (Or.inl (by
                                     unfold GenCapRange GenCapRangeB; omega)))) hEqB.symm
                                 · omega
                                 · exact Or.inl (by unfold GenCapRange GenCapRangeB; omega))
                              | (unfold GenCapRange GenCapRangeB at hR; simp only [hpc] at hR; omega)
                          · intro hcon; cases hcon
                          · intro c sz3 gn3 ow3 lb3 kd3 pu3 du3 ly3 shp3 hcon
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 exact alloc_base_live_false hdisj hwf hev2 hincr hbform ha2i hcr2
                                   ⟨c, du3, ly3, shp3, hev⟩))
                      exact hnocr a1 sz1 own1 l1 kd1 pu1 st2
                        ⟨by rw [hcapEq]; exact hcr1, by rw [hcapEq]; exact hcell2, hne2⟩
                    · first
                        | exact (hcapEq rfl).elim
                        | exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev, cellsAt_alloc_succ hev,
                            by intro hcon; cases hcon⟩)
               | (rcases genCapRangeB_succ2 hR with h1 | h1 | h1
                  all_goals first
                    | exact absurd h1 (by simp only [hpc]; omega)
                    | (by_cases hcapEq : t'.cap K = t.cap K
                    · obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ :=
                        genB_alive hgenBs (Or.inl h1)
                      obtain ⟨a2, own2, l2, kd2, pu2, hcr2, ha2i⟩ :=
                        cellsAt_some_created i (t.cap K).base sz1 (t.cap K).gen st1 hcell1
                      obtain ⟨st2, hcell2, hne2⟩ := cellsAt_alive_of_alive (i + 1) i
                        (t.cap K).base sz1 (t.cap K).gen st1 (by omega) hcell1 hne1 (by
                          intro f e0 hf hf1 hf2
                          have hfi : f = i := by omega
                          subst hfi
                          have hee : e = e0 := Option.some.inj (hev.symm.trans hf)
                          subst hee
                          refine ⟨?_, ?_, ?_⟩
                          · intro c h d shp hcon hEqB
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 refine (hE K _ ?_ (Or.inl h1) ?_
                                   (genB_alive hgenBs (Or.inl h1))
                                   (genB_alive hgenBs (Or.inl (by
                                     unfold GenCapRange GenCapRangeB; omega)))) hEqB.symm
                                 · omega
                                 · exact Or.inl (by unfold GenCapRange GenCapRangeB; omega))
                              | (unfold GenCapRange GenCapRangeB at hR; simp only [hpc] at hR; omega)
                          · intro hcon; cases hcon
                          · intro c sz3 gn3 ow3 lb3 kd3 pu3 du3 ly3 shp3 hcon
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 exact alloc_base_live_false hdisj hwf hev2 hincr hbform ha2i hcr2
                                   ⟨c, du3, ly3, shp3, hev⟩))
                      exact hnocr a1 sz1 own1 l1 kd1 pu1 st2
                        ⟨by rw [hcapEq]; exact hcr1, by rw [hcapEq]; exact hcell2, hne2⟩
                    · first
                        | exact (hcapEq rfl).elim
                        | exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev, cellsAt_alloc_succ hev,
                            by intro hcon; cases hcon⟩)
               | (rcases genCapRangeB_succ3 hR with h1 | h1
                  all_goals first
                    | exact absurd h1 (by simp only [hpc]; omega)
                    | (by_cases hcapEq : t'.cap K = t.cap K
                    · obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ :=
                        genB_alive hgenBs (Or.inl h1)
                      obtain ⟨a2, own2, l2, kd2, pu2, hcr2, ha2i⟩ :=
                        cellsAt_some_created i (t.cap K).base sz1 (t.cap K).gen st1 hcell1
                      obtain ⟨st2, hcell2, hne2⟩ := cellsAt_alive_of_alive (i + 1) i
                        (t.cap K).base sz1 (t.cap K).gen st1 (by omega) hcell1 hne1 (by
                          intro f e0 hf hf1 hf2
                          have hfi : f = i := by omega
                          subst hfi
                          have hee : e = e0 := Option.some.inj (hev.symm.trans hf)
                          subst hee
                          refine ⟨?_, ?_, ?_⟩
                          · intro c h d shp hcon hEqB
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 refine (hE K _ ?_ (Or.inl h1) ?_
                                   (genB_alive hgenBs (Or.inl h1))
                                   (genB_alive hgenBs (Or.inl (by
                                     unfold GenCapRange GenCapRangeB; omega)))) hEqB.symm
                                 · omega
                                 · exact Or.inl (by unfold GenCapRange GenCapRangeB; omega))
                              | (unfold GenCapRange GenCapRangeB at hR; simp only [hpc] at hR; omega)
                          · intro hcon; cases hcon
                          · intro c sz3 gn3 ow3 lb3 kd3 pu3 du3 ly3 shp3 hcon
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 exact alloc_base_live_false hdisj hwf hev2 hincr hbform ha2i hcr2
                                   ⟨c, du3, ly3, shp3, hev⟩))
                      exact hnocr a1 sz1 own1 l1 kd1 pu1 st2
                        ⟨by rw [hcapEq]; exact hcr1, by rw [hcapEq]; exact hcell2, hne2⟩
                    · first
                        | exact (hcapEq rfl).elim
                        | exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev, cellsAt_alloc_succ hev,
                            by intro hcon; cases hcon⟩)
               | (rcases genCapRangeB_succ4 hR with h1 | h1
                  all_goals first
                    | exact absurd h1 (by simp only [hpc]; omega)
                    | (by_cases hcapEq : t'.cap K = t.cap K
                    · obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ :=
                        genB_alive hgenBs (Or.inl h1)
                      obtain ⟨a2, own2, l2, kd2, pu2, hcr2, ha2i⟩ :=
                        cellsAt_some_created i (t.cap K).base sz1 (t.cap K).gen st1 hcell1
                      obtain ⟨st2, hcell2, hne2⟩ := cellsAt_alive_of_alive (i + 1) i
                        (t.cap K).base sz1 (t.cap K).gen st1 (by omega) hcell1 hne1 (by
                          intro f e0 hf hf1 hf2
                          have hfi : f = i := by omega
                          subst hfi
                          have hee : e = e0 := Option.some.inj (hev.symm.trans hf)
                          subst hee
                          refine ⟨?_, ?_, ?_⟩
                          · intro c h d shp hcon hEqB
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 refine (hE K _ ?_ (Or.inl h1) ?_
                                   (genB_alive hgenBs (Or.inl h1))
                                   (genB_alive hgenBs (Or.inl (by
                                     unfold GenCapRange GenCapRangeB; omega)))) hEqB.symm
                                 · omega
                                 · exact Or.inl (by unfold GenCapRange GenCapRangeB; omega))
                              | (unfold GenCapRange GenCapRangeB at hR; simp only [hpc] at hR; omega)
                          · intro hcon; cases hcon
                          · intro c sz3 gn3 ow3 lb3 kd3 pu3 du3 ly3 shp3 hcon
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 exact alloc_base_live_false hdisj hwf hev2 hincr hbform ha2i hcr2
                                   ⟨c, du3, ly3, shp3, hev⟩))
                      exact hnocr a1 sz1 own1 l1 kd1 pu1 st2
                        ⟨by rw [hcapEq]; exact hcr1, by rw [hcapEq]; exact hcell2, hne2⟩
                    · first
                        | exact (hcapEq rfl).elim
                        | exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev, cellsAt_alloc_succ hev,
                            by intro hcon; cases hcon⟩)
           · rcases genCapRangeB_succ3 hR with h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (by_cases hcapEq : t'.cap K = t.cap K
                    · obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ :=
                        genB_alive hgenBs (Or.inl h1)
                      obtain ⟨a2, own2, l2, kd2, pu2, hcr2, ha2i⟩ :=
                        cellsAt_some_created i (t.cap K).base sz1 (t.cap K).gen st1 hcell1
                      obtain ⟨st2, hcell2, hne2⟩ := cellsAt_alive_of_alive (i + 1) i
                        (t.cap K).base sz1 (t.cap K).gen st1 (by omega) hcell1 hne1 (by
                          intro f e0 hf hf1 hf2
                          have hfi : f = i := by omega
                          subst hfi
                          have hee : e = e0 := Option.some.inj (hev.symm.trans hf)
                          subst hee
                          refine ⟨?_, ?_, ?_⟩
                          · intro c h d shp hcon hEqB
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 refine (hE K _ ?_ (Or.inl h1) ?_
                                   (genB_alive hgenBs (Or.inl h1))
                                   (genB_alive hgenBs (Or.inl (by
                                     unfold GenCapRange GenCapRangeB; omega)))) hEqB.symm
                                 · omega
                                 · exact Or.inl (by unfold GenCapRange GenCapRangeB; omega))
                              | (unfold GenCapRange GenCapRangeB at hR; simp only [hpc] at hR; omega)
                          · intro hcon; cases hcon
                          · intro c sz3 gn3 ow3 lb3 kd3 pu3 du3 ly3 shp3 hcon
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 exact alloc_base_live_false hdisj hwf hev2 hincr hbform ha2i hcr2
                                   ⟨c, du3, ly3, shp3, hev⟩))
                      exact hnocr a1 sz1 own1 l1 kd1 pu1 st2
                        ⟨by rw [hcapEq]; exact hcr1, by rw [hcapEq]; exact hcell2, hne2⟩
                    · first
                        | exact (hcapEq rfl).elim
                        | exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev, cellsAt_alloc_succ hev,
                            by intro hcon; cases hcon⟩)
               | (rcases genCapRangeB_succ2 hR with h1 | h1 | h1
                  all_goals first
                    | exact absurd h1 (by simp only [hpc]; omega)
                    | (by_cases hcapEq : t'.cap K = t.cap K
                    · obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ :=
                        genB_alive hgenBs (Or.inl h1)
                      obtain ⟨a2, own2, l2, kd2, pu2, hcr2, ha2i⟩ :=
                        cellsAt_some_created i (t.cap K).base sz1 (t.cap K).gen st1 hcell1
                      obtain ⟨st2, hcell2, hne2⟩ := cellsAt_alive_of_alive (i + 1) i
                        (t.cap K).base sz1 (t.cap K).gen st1 (by omega) hcell1 hne1 (by
                          intro f e0 hf hf1 hf2
                          have hfi : f = i := by omega
                          subst hfi
                          have hee : e = e0 := Option.some.inj (hev.symm.trans hf)
                          subst hee
                          refine ⟨?_, ?_, ?_⟩
                          · intro c h d shp hcon hEqB
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 refine (hE K _ ?_ (Or.inl h1) ?_
                                   (genB_alive hgenBs (Or.inl h1))
                                   (genB_alive hgenBs (Or.inl (by
                                     unfold GenCapRange GenCapRangeB; omega)))) hEqB.symm
                                 · omega
                                 · exact Or.inl (by unfold GenCapRange GenCapRangeB; omega))
                              | (unfold GenCapRange GenCapRangeB at hR; simp only [hpc] at hR; omega)
                          · intro hcon; cases hcon
                          · intro c sz3 gn3 ow3 lb3 kd3 pu3 du3 ly3 shp3 hcon
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 exact alloc_base_live_false hdisj hwf hev2 hincr hbform ha2i hcr2
                                   ⟨c, du3, ly3, shp3, hev⟩))
                      exact hnocr a1 sz1 own1 l1 kd1 pu1 st2
                        ⟨by rw [hcapEq]; exact hcr1, by rw [hcapEq]; exact hcell2, hne2⟩
                    · first
                        | exact (hcapEq rfl).elim
                        | exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev, cellsAt_alloc_succ hev,
                            by intro hcon; cases hcon⟩)
               | (rcases genCapRangeB_succ3 hR with h1 | h1
                  all_goals first
                    | exact absurd h1 (by simp only [hpc]; omega)
                    | (by_cases hcapEq : t'.cap K = t.cap K
                    · obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ :=
                        genB_alive hgenBs (Or.inl h1)
                      obtain ⟨a2, own2, l2, kd2, pu2, hcr2, ha2i⟩ :=
                        cellsAt_some_created i (t.cap K).base sz1 (t.cap K).gen st1 hcell1
                      obtain ⟨st2, hcell2, hne2⟩ := cellsAt_alive_of_alive (i + 1) i
                        (t.cap K).base sz1 (t.cap K).gen st1 (by omega) hcell1 hne1 (by
                          intro f e0 hf hf1 hf2
                          have hfi : f = i := by omega
                          subst hfi
                          have hee : e = e0 := Option.some.inj (hev.symm.trans hf)
                          subst hee
                          refine ⟨?_, ?_, ?_⟩
                          · intro c h d shp hcon hEqB
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 refine (hE K _ ?_ (Or.inl h1) ?_
                                   (genB_alive hgenBs (Or.inl h1))
                                   (genB_alive hgenBs (Or.inl (by
                                     unfold GenCapRange GenCapRangeB; omega)))) hEqB.symm
                                 · omega
                                 · exact Or.inl (by unfold GenCapRange GenCapRangeB; omega))
                              | (unfold GenCapRange GenCapRangeB at hR; simp only [hpc] at hR; omega)
                          · intro hcon; cases hcon
                          · intro c sz3 gn3 ow3 lb3 kd3 pu3 du3 ly3 shp3 hcon
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 exact alloc_base_live_false hdisj hwf hev2 hincr hbform ha2i hcr2
                                   ⟨c, du3, ly3, shp3, hev⟩))
                      exact hnocr a1 sz1 own1 l1 kd1 pu1 st2
                        ⟨by rw [hcapEq]; exact hcr1, by rw [hcapEq]; exact hcell2, hne2⟩
                    · first
                        | exact (hcapEq rfl).elim
                        | exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev, cellsAt_alloc_succ hev,
                            by intro hcon; cases hcon⟩)
               | (rcases genCapRangeB_succ4 hR with h1 | h1
                  all_goals first
                    | exact absurd h1 (by simp only [hpc]; omega)
                    | (by_cases hcapEq : t'.cap K = t.cap K
                    · obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ :=
                        genB_alive hgenBs (Or.inl h1)
                      obtain ⟨a2, own2, l2, kd2, pu2, hcr2, ha2i⟩ :=
                        cellsAt_some_created i (t.cap K).base sz1 (t.cap K).gen st1 hcell1
                      obtain ⟨st2, hcell2, hne2⟩ := cellsAt_alive_of_alive (i + 1) i
                        (t.cap K).base sz1 (t.cap K).gen st1 (by omega) hcell1 hne1 (by
                          intro f e0 hf hf1 hf2
                          have hfi : f = i := by omega
                          subst hfi
                          have hee : e = e0 := Option.some.inj (hev.symm.trans hf)
                          subst hee
                          refine ⟨?_, ?_, ?_⟩
                          · intro c h d shp hcon hEqB
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 refine (hE K _ ?_ (Or.inl h1) ?_
                                   (genB_alive hgenBs (Or.inl h1))
                                   (genB_alive hgenBs (Or.inl (by
                                     unfold GenCapRange GenCapRangeB; omega)))) hEqB.symm
                                 · omega
                                 · exact Or.inl (by unfold GenCapRange GenCapRangeB; omega))
                              | (unfold GenCapRange GenCapRangeB at hR; simp only [hpc] at hR; omega)
                          · intro hcon; cases hcon
                          · intro c sz3 gn3 ow3 lb3 kd3 pu3 du3 ly3 shp3 hcon
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 exact alloc_base_live_false hdisj hwf hev2 hincr hbform ha2i hcr2
                                   ⟨c, du3, ly3, shp3, hev⟩))
                      exact hnocr a1 sz1 own1 l1 kd1 pu1 st2
                        ⟨by rw [hcapEq]; exact hcr1, by rw [hcapEq]; exact hcell2, hne2⟩
                    · first
                        | exact (hcapEq rfl).elim
                        | exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev, cellsAt_alloc_succ hev,
                            by intro hcon; cases hcon⟩)
           · rcases genCapRangeB_succ4 hR with h1 | h1
             all_goals first
               | exact absurd h1 (by simp only [hpc]; omega)
               | (by_cases hcapEq : t'.cap K = t.cap K
                    · obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ :=
                        genB_alive hgenBs (Or.inl h1)
                      obtain ⟨a2, own2, l2, kd2, pu2, hcr2, ha2i⟩ :=
                        cellsAt_some_created i (t.cap K).base sz1 (t.cap K).gen st1 hcell1
                      obtain ⟨st2, hcell2, hne2⟩ := cellsAt_alive_of_alive (i + 1) i
                        (t.cap K).base sz1 (t.cap K).gen st1 (by omega) hcell1 hne1 (by
                          intro f e0 hf hf1 hf2
                          have hfi : f = i := by omega
                          subst hfi
                          have hee : e = e0 := Option.some.inj (hev.symm.trans hf)
                          subst hee
                          refine ⟨?_, ?_, ?_⟩
                          · intro c h d shp hcon hEqB
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 refine (hE K _ ?_ (Or.inl h1) ?_
                                   (genB_alive hgenBs (Or.inl h1))
                                   (genB_alive hgenBs (Or.inl (by
                                     unfold GenCapRange GenCapRangeB; omega)))) hEqB.symm
                                 · omega
                                 · exact Or.inl (by unfold GenCapRange GenCapRangeB; omega))
                              | (unfold GenCapRange GenCapRangeB at hR; simp only [hpc] at hR; omega)
                          · intro hcon; cases hcon
                          · intro c sz3 gn3 ow3 lb3 kd3 pu3 du3 ly3 shp3 hcon
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 exact alloc_base_live_false hdisj hwf hev2 hincr hbform ha2i hcr2
                                   ⟨c, du3, ly3, shp3, hev⟩))
                      exact hnocr a1 sz1 own1 l1 kd1 pu1 st2
                        ⟨by rw [hcapEq]; exact hcr1, by rw [hcapEq]; exact hcell2, hne2⟩
                    · first
                        | exact (hcapEq rfl).elim
                        | exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev, cellsAt_alloc_succ hev,
                            by intro hcon; cases hcon⟩)
               | (rcases genCapRangeB_succ2 hR with h1 | h1 | h1
                  all_goals first
                    | exact absurd h1 (by simp only [hpc]; omega)
                    | (by_cases hcapEq : t'.cap K = t.cap K
                    · obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ :=
                        genB_alive hgenBs (Or.inl h1)
                      obtain ⟨a2, own2, l2, kd2, pu2, hcr2, ha2i⟩ :=
                        cellsAt_some_created i (t.cap K).base sz1 (t.cap K).gen st1 hcell1
                      obtain ⟨st2, hcell2, hne2⟩ := cellsAt_alive_of_alive (i + 1) i
                        (t.cap K).base sz1 (t.cap K).gen st1 (by omega) hcell1 hne1 (by
                          intro f e0 hf hf1 hf2
                          have hfi : f = i := by omega
                          subst hfi
                          have hee : e = e0 := Option.some.inj (hev.symm.trans hf)
                          subst hee
                          refine ⟨?_, ?_, ?_⟩
                          · intro c h d shp hcon hEqB
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 refine (hE K _ ?_ (Or.inl h1) ?_
                                   (genB_alive hgenBs (Or.inl h1))
                                   (genB_alive hgenBs (Or.inl (by
                                     unfold GenCapRange GenCapRangeB; omega)))) hEqB.symm
                                 · omega
                                 · exact Or.inl (by unfold GenCapRange GenCapRangeB; omega))
                              | (unfold GenCapRange GenCapRangeB at hR; simp only [hpc] at hR; omega)
                          · intro hcon; cases hcon
                          · intro c sz3 gn3 ow3 lb3 kd3 pu3 du3 ly3 shp3 hcon
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 exact alloc_base_live_false hdisj hwf hev2 hincr hbform ha2i hcr2
                                   ⟨c, du3, ly3, shp3, hev⟩))
                      exact hnocr a1 sz1 own1 l1 kd1 pu1 st2
                        ⟨by rw [hcapEq]; exact hcr1, by rw [hcapEq]; exact hcell2, hne2⟩
                    · first
                        | exact (hcapEq rfl).elim
                        | exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev, cellsAt_alloc_succ hev,
                            by intro hcon; cases hcon⟩)
               | (rcases genCapRangeB_succ3 hR with h1 | h1
                  all_goals first
                    | exact absurd h1 (by simp only [hpc]; omega)
                    | (by_cases hcapEq : t'.cap K = t.cap K
                    · obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ :=
                        genB_alive hgenBs (Or.inl h1)
                      obtain ⟨a2, own2, l2, kd2, pu2, hcr2, ha2i⟩ :=
                        cellsAt_some_created i (t.cap K).base sz1 (t.cap K).gen st1 hcell1
                      obtain ⟨st2, hcell2, hne2⟩ := cellsAt_alive_of_alive (i + 1) i
                        (t.cap K).base sz1 (t.cap K).gen st1 (by omega) hcell1 hne1 (by
                          intro f e0 hf hf1 hf2
                          have hfi : f = i := by omega
                          subst hfi
                          have hee : e = e0 := Option.some.inj (hev.symm.trans hf)
                          subst hee
                          refine ⟨?_, ?_, ?_⟩
                          · intro c h d shp hcon hEqB
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 refine (hE K _ ?_ (Or.inl h1) ?_
                                   (genB_alive hgenBs (Or.inl h1))
                                   (genB_alive hgenBs (Or.inl (by
                                     unfold GenCapRange GenCapRangeB; omega)))) hEqB.symm
                                 · omega
                                 · exact Or.inl (by unfold GenCapRange GenCapRangeB; omega))
                              | (unfold GenCapRange GenCapRangeB at hR; simp only [hpc] at hR; omega)
                          · intro hcon; cases hcon
                          · intro c sz3 gn3 ow3 lb3 kd3 pu3 du3 ly3 shp3 hcon
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 exact alloc_base_live_false hdisj hwf hev2 hincr hbform ha2i hcr2
                                   ⟨c, du3, ly3, shp3, hev⟩))
                      exact hnocr a1 sz1 own1 l1 kd1 pu1 st2
                        ⟨by rw [hcapEq]; exact hcr1, by rw [hcapEq]; exact hcell2, hne2⟩
                    · first
                        | exact (hcapEq rfl).elim
                        | exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev, cellsAt_alloc_succ hev,
                            by intro hcon; cases hcon⟩)
               | (rcases genCapRangeB_succ4 hR with h1 | h1
                  all_goals first
                    | exact absurd h1 (by simp only [hpc]; omega)
                    | (by_cases hcapEq : t'.cap K = t.cap K
                    · obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ :=
                        genB_alive hgenBs (Or.inl h1)
                      obtain ⟨a2, own2, l2, kd2, pu2, hcr2, ha2i⟩ :=
                        cellsAt_some_created i (t.cap K).base sz1 (t.cap K).gen st1 hcell1
                      obtain ⟨st2, hcell2, hne2⟩ := cellsAt_alive_of_alive (i + 1) i
                        (t.cap K).base sz1 (t.cap K).gen st1 (by omega) hcell1 hne1 (by
                          intro f e0 hf hf1 hf2
                          have hfi : f = i := by omega
                          subst hfi
                          have hee : e = e0 := Option.some.inj (hev.symm.trans hf)
                          subst hee
                          refine ⟨?_, ?_, ?_⟩
                          · intro c h d shp hcon hEqB
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 refine (hE K _ ?_ (Or.inl h1) ?_
                                   (genB_alive hgenBs (Or.inl h1))
                                   (genB_alive hgenBs (Or.inl (by
                                     unfold GenCapRange GenCapRangeB; omega)))) hEqB.symm
                                 · omega
                                 · exact Or.inl (by unfold GenCapRange GenCapRangeB; omega))
                              | (unfold GenCapRange GenCapRangeB at hR; simp only [hpc] at hR; omega)
                          · intro hcon; cases hcon
                          · intro c sz3 gn3 ow3 lb3 kd3 pu3 du3 ly3 shp3 hcon
                            first
                              | (cases hcon; omega)
                              | (cases hcon
                                 exact alloc_base_live_false hdisj hwf hev2 hincr hbform ha2i hcr2
                                   ⟨c, du3, ly3, shp3, hev⟩))
                      exact hnocr a1 sz1 own1 l1 kd1 pu1 st2
                        ⟨by rw [hcapEq]; exact hcr1, by rw [hcapEq]; exact hcell2, hne2⟩
                    · first
                        | exact (hcapEq rfl).elim
                        | exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev, cellsAt_alloc_succ hev,
                            by intro hcon; cases hcon⟩)
           rcases linkPairB_succ hL with h1 | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
             | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
             | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
             | ⟨h1, rfl, rfl⟩
           all_goals first
             | (unfold LinkPairB at h1; simp only [hpc] at h1; omega)
             | exact absurd h1 (by simp only [hpc]; omega)
             | (simp only [hpc] at h1; simp only [TCtl.put, ↓reduceIte, Nat.zero_mod] at hr2;
                exact absurd rfl hr2)
             | exact hnocr i _ _ _ _ _ _ ⟨_, _, _, _, hev, cellsAt_alloc_succ hev,
                 by intro hcon; cases hcon⟩
       · first
           | (dsimp only at hstay; omega)
           | (obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, hcr1, hcell1, hne1⟩ :=
                genB_alive hgenBs hK
              obtain ⟨st2, hcell2, hne2⟩ := cellsAt_alive_of_alive (i + 1) i
                (t.cap K).base sz1 (t.cap K).gen st1 (by omega) hcell1 hne1 (by
                  intro f e0 hf hf1 hf2
                  have hfi : f = i := by omega
                  subst hfi
                  have hee : e = e0 := Option.some.inj (hev.symm.trans hf)
                  subst hee
                  refine ⟨?_, ?_, ?_⟩
                  · intro c h d shp hcon; cases hcon
                  · intro hcon; cases hcon
                  · intro c sz3 gn3 ow3 lb3 kd3 pu3 du3 ly3 shp3 hcon; cases hcon)
              exact hnocr a1 sz1 own1 l1 kd1 pu1 st2 ⟨hcr1, hcell2, hne2⟩))

end Gabbro.Core.Goal.M1.BigB
