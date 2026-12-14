module

public import Core.Trusted.Proofs.K3.B.CoupleB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Determinacy of the next event at `p0` (assignment K3-B4): from phase-related controls, the
  events the two threads produce at a common index agree whenever their picks at that index
  match, since every classified event's content is forced by the phase, the timeline state
  before it, and (for a transient run) its script.
-/

/-- The event a thread of `p0` produces at its first index at or after `N` is forced by the
    phase it stands in, the timing state before it, and (for a transient run) its script. -/
theorem thread_head_form {hw : Hw} (hc : hw.cpuFaults = false) {z : Execution}
    (hDom : ∀ i d, z.DomainAt 0 i d → d = 0) {N : Nat} {e : Ev} {t : TCtl}
    {eh : List (Nat × Ev)} (hth : Thread z (M0.code p0) hw 0 t eh) (ht : BInvD hw t)
    (hpair : eh.Pairwise (fun p q => p.1 < q.1)) (hmin : ∀ p ∈ eh, N ≤ p.1)
    (hmem : (N, e) ∈ eh) :
    (∃ m, e = .recv 0 m) ∨ e = .crash ∨
    (e = .send 0 ⟨0, 0, 0⟩ 0 false none ∧ bPhase t = 0) ∨
    (∃ d, e = .tick 0 d ∧ d = hw.dur (.send 0 0 0 0 false none)
      (z.uarchAt N (hw.timingCell 0)) ⟨0, fun _ => 0, 0, []⟩ ∧ bPhase t = 2) ∨
    (∃ d, e = .tick 0 d ∧ d = hw.dur (.jump 0)
      (z.uarchAt N (hw.timingCell 0)) ⟨1, fun _ => 0, 0, []⟩ ∧
        (bPhase t = 4 ∨ bPhase t = 1)) ∨
    (∃ cell w, e = .touch 0 cell w ∧ cell = hw.timingCell 0 ∧
      w = hw.touch (z.uarchAt N (hw.timingCell 0)) (.send 0 0 0 0 false none)
        ⟨0, 1, 0, fun _ => 0, fun _ => 0, [], 0⟩ ∧ bPhase t = 3) ∨
    (∃ cell w, e = .touch 0 cell w ∧ cell = hw.timingCell 0 ∧
      w = hw.touch (z.uarchAt N (hw.timingCell 0)) (.jump 0)
        ⟨1, 0, 0, fun _ => 0, fun _ => 0, [], 0⟩ ∧ bPhase t = 5) ∨
    ∃ pc n w sc ds, e = .spec 0 pc n (hw.timingCell 0) w sc ds ∧ pc = t.pc ∧
      (bPhase t = 0 ∨ bPhase t = 1) ∧
      TransientB z (M0.code p0) hw 0 N [] [] n { t with pc := pc }
        (z.uarchAt N (hw.timingCell 0)) w ds sc := by
  obtain ⟨rest, heh⟩ := pairwise_head_eq hpair hmem hmin
  subst heh
  cases hth with
  | @silent t t' ins evs dm w hown hins hs hdm htail =>
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := p0_code_instr_cases t.pc ins hins
      · rw [rins] at hs
        cases hs
      · subst rins
        cases hs with
        | jump k =>
            have htj := bInvD_atJoin ht (M0.code p0).joinAt
            have hpcj : (t.atJoin (M0.code p0).joinAt).pc = 1 := hpc1
            have ht1post : BInvD hw { { (t.atJoin (M0.code p0).joinAt) with pc := 0 } with
                owed := some (⟨.jump 0, t.view (.jump 0),
                  t.touchOf { (t.atJoin (M0.code p0).joinAt) with pc := 0 } (.jump 0),
                  hw.timingCell dm, w, false⟩ : Pending) } :=
              bInvD_silent_jump htj hpcj (hDom _ dm hdm)
            have hph1 : bPhase t = 1 := by
              simp only [bPhase, hown, hpc1] <;> rfl
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @tick t1 p1 i1 evs1 hown1 htk1 hu1 _ =>
                have hpp : p1 = ⟨.jump 0, t.view (.jump 0),
                    t.touchOf { (t.atJoin (M0.code p0).joinAt) with pc := 0 } (.jump 0),
                    hw.timingCell dm, w, false⟩ :=
                  (Option.some.inj hown1).symm
                subst hpp
                have hdm0 : dm = 0 := hDom _ dm hdm
                have hv : t.view (.jump 0) = ⟨1, fun _ => 0, 0, []⟩ := by
                  simp only [TCtl.view, hpc1, show t.reg = fun _ => 0 from funext ht.1.1,
                    touchAddr_p0 _ (Or.inr rfl), cellBases_p0 _ (Or.inr rfl)]
                refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, ?_, Or.inr hph1⟩))))
                rw [← hu1, hdm0, hv]
            | @touch t1 p1 i1 evs1 hown1 htk1 _ =>
                have hpp : p1 = ⟨.jump 0, t.view (.jump 0),
                    t.touchOf { (t.atJoin (M0.code p0).joinAt) with pc := 0 } (.jump 0),
                    hw.timingCell dm, w, false⟩ :=
                  (Option.some.inj hown1).symm
                subst hpp
                cases htk1
            | @spec t1 i1 pc1 n1 w1 ds1 sc1 evs1 dm1 hown1 _ _ _ _ _ =>
                cases hown1
            | @stop t1 i1 evs1 dm1 hown1 hins1 _ _ =>
                cases hown1
            | @stopCrash t1 i1 k1 evs1 rest1 dm1 hown1 hins1 _ _ _ =>
                cases hown1
            | @answer t1 i1 m1 evs1 _ =>
                exact Or.inl ⟨m1, rfl⟩
            | @crash t1 i1 evs1 _ =>
                exact Or.inr (Or.inl rfl)
            | @glitch t1 i1 r1 v1 h1 evs1 hg1 hown1 _ =>
                rw [hc] at hg1
                cases hg1
  | @emit t t' ins i e evs dm w hown hins hem hdm htail =>
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := p0_code_instr_cases t.pc ins hins
      · subst rins
        cases hem with
        | send q p label channel released auth ai hAuth =>
            simp only [AuthIdx] at hAuth
            subst hAuth
            have hreg0 : (t.atJoin (M0.code p0).joinAt).reg 0 = 0 := ht.1.1 0
            have hlab0 : (t.atJoin (M0.code p0).joinAt).lab 0 = 0 := ht.1.2.1 0
            have hrel0 : (t.atJoin (M0.code p0).joinAt).rel 0 = false := ht.1.2.2.1 0
            have hctl : t.ctl = [] := ht.1.2.2.2.2.2.2.2.1
            have hctl' : (t.atJoin (M0.code p0).joinAt).ctl = [] := by
              simp only [TCtl.atJoin, hctl, List.filter_nil]
            have hctlLab : (t.atJoin (M0.code p0).joinAt).ctlLab = 0 := by
              simp only [TCtl.ctlLab, hctl', List.foldl_nil]
            have hph : bPhase t = 0 := by
              simp only [bPhase, hown, hpc1] <;> rfl
            refine Or.inr (Or.inr (Or.inl ⟨?_, hph⟩))
            simp only [hreg0, hlab0, hrel0, hctlLab, Bool.false_and, ↓reduceIte, joinLabel,
              Nat.or_zero] <;> rfl
      · rw [rins] at hem
        cases hem
  | @tick t p i evs hown htk hu _ =>
      have hpin := ht.2 p hown
      rcases bInvD_phase ht with h1 | h1 | h1 | h1 | h1 | h1
      · obtain ⟨-, -, hn⟩ := h1
        rw [hown] at hn
        cases hn
      · obtain ⟨-, -, hn⟩ := h1
        rw [hown] at hn
        cases hn
      · obtain ⟨p0, h0b, hins, -, hpcb, hphb⟩ := h1
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        subst hpp
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, ?_, hphb⟩)))
        rw [hins, ← hu, hpin.1, (hpin.2.1 hins).1]
      · obtain ⟨p0, h0b, -, htkb, -, -⟩ := h1
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        rw [hpp, htk] at htkb
        cases htkb
      · obtain ⟨p0, h0b, hins, -, hpcb, hphb⟩ := h1
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        subst hpp
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, ?_, Or.inl hphb⟩))))
        rw [hins, ← hu, hpin.1, (hpin.2.2 hins).1]
      · obtain ⟨p0, h0b, -, htkb, -, -⟩ := h1
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        rw [hpp, htk] at htkb
        cases htkb
  | @touch t p i evs hown htk _ =>
      have hpin := ht.2 p hown
      rcases bInvD_phase ht with h1 | h1 | h1 | h1 | h1 | h1
      · obtain ⟨-, -, hn⟩ := h1
        rw [hown] at hn
        cases hn
      · obtain ⟨-, -, hn⟩ := h1
        rw [hown] at hn
        cases hn
      · obtain ⟨p0, h0b, -, htkb, -, -⟩ := h1
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        rw [hpp, htk] at htkb
        cases htkb
      · obtain ⟨p0, h0b, hins, -, hpcb, hphb⟩ := h1
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        subst hpp
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, hpin.1, ?_,
          hphb⟩)))))
        rw [hins, hpin.1, (hpin.2.1 hins).2]
      · obtain ⟨p0, h0b, -, htkb, -, -⟩ := h1
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        rw [hpp, htk] at htkb
        cases htkb
      · obtain ⟨p0, h0b, hins, -, hpcb, hphb⟩ := h1
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        subst hpp
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, hpin.1, ?_,
          hphb⟩))))))
        rw [hins, hpin.1, (hpin.2.2 hins).2]
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ =>
      have hdm0 : dm = 0 := hDom N dm hdom
      rw [hdm0] at htr
      rcases bPhase_none_pre ht hown with ⟨hph, -⟩ | ⟨hph, -⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pc, n, w, sc, ds,
          by rw [hdm0], hpcEq, Or.inl hph, htr⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pc, n, w, sc, ds,
          by rw [hdm0], hpcEq, Or.inr hph, htr⟩))))))
  | @stop t i evs dm hown hins hdom htail =>
      obtain (⟨-, heq⟩ | ⟨-, heq⟩) := p0_code_instr_cases t.pc .stop hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail _ =>
      obtain (⟨-, heq⟩ | ⟨-, heq⟩) := p0_code_instr_cases t.pc .stop hins <;> cases heq
  | @answer t i m evs _ =>
      exact Or.inl ⟨m, rfl⟩
  | @crash t i evs _ =>
      exact Or.inr (Or.inl rfl)
  | @glitch t i r v h evs hg hown _ =>
      rw [hc] at hg
      cases hg

/-- Two coupled threads at `p0` produce the same event at their common index whenever their
    picks there match: program events by phase and timeline state, the rest by their pick. -/
theorem head_det_p0 {hw : Hw} (hc : hw.cpuFaults = false) {z z' : Execution} {N : Nat}
    (hDom : ∀ i d, z.DomainAt 0 i d → d = 0) (hDom' : ∀ i d, z'.DomainAt 0 i d → d = 0)
    (hEv : ∀ i, i < N → z.event i = z'.event i)
    {t t2 : TCtl} {eh eh' : List (Nat × Ev)}
    (h1 : Thread z (M0.code p0) hw 0 t eh) (h2 : Thread z' (M0.code p0) hw 0 t2 eh')
    (ht : BInvD hw t) (ht2 : BInvD hw t2) (hrel : BRel t t2)
    (hpair : eh.Pairwise (fun p q => p.1 < q.1))
    (hpair' : eh'.Pairwise (fun p q => p.1 < q.1))
    (hmin : ∀ p ∈ eh, N ≤ p.1) (hmin' : ∀ p ∈ eh', N ≤ p.1)
    {e e' : Ev} (he : z.event N = some e) (he' : z'.event N = some e')
    (hform : BEventForm e) (hform' : BEventForm e')
    (hmem : (N, e) ∈ eh ∨ e.ofHw = true) (hmem' : (N, e') ∈ eh' ∨ e'.ofHw = true)
    (hprog : progCtx (M0.decl p0) e = progCtx (M0.decl p0) e') {ℓ : Nat}
    (hpick : progCtx (M0.decl p0) e = none →
      pickB (M0.decl p0) ℓ z e = pickB (M0.decl p0) ℓ z' e') :
    e = e' := by
  have hmem_e : e.ofHw = false → (N, e) ∈ eh := fun hf => by
    rcases hmem with hm | hm
    · exact hm
    · rw [hf] at hm
      cases hm
  have hmem_e' : e'.ofHw = false → (N, e') ∈ eh' := fun hf => by
    rcases hmem' with hm | hm
    · exact hm
    · rw [hf] at hm
      cases hm
  rcases hform with heq | ⟨d, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, hl, hpl⟩ | heq |
    ⟨pc, n, cell, w, sc, ds, heq, hpc01⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;>
  rcases hform' with heq' | ⟨d', heq'⟩ | ⟨cell', w', heq'⟩ | ⟨m', heq', hl', hpl'⟩ | heq' |
    ⟨pc', n', cell', w', sc', ds', heq', hpc01'⟩ | ⟨cell', w', heq'⟩ | ⟨l', heq'⟩ <;>
  subst_vars <;>
  simp only [progCtx_p0_send, progCtx_p0_tick, progCtx_p0_touch, progCtx_p0_spec,
    progCtx_p0_recv, progCtx_p0_crash, progCtx_p0_noise, progCtx_p0_writeBack,
    ↓reduceCtorEq] at hprog
  · rfl
  · have hf1 := thread_head_form hc hDom h1 ht hpair hmin (hmem_e rfl)
    have hf2 := thread_head_form hc hDom' h2 ht2 hpair' hmin' (hmem_e' rfl)
    rcases hf1 with hf1d | hf1d | hf1d | hf1d | hf1d | hf1d | hf1d | hf1d <;>
    rcases hf2 with hf2d | hf2d | hf2d | hf2d | hf2d | hf2d | hf2d | hf2d <;>
    first
      | simp only [↓reduceCtorEq, false_and, exists_false] at hf1d; done
      | simp only [↓reduceCtorEq, false_and, exists_false] at hf2d; done
      | skip
    · obtain ⟨-, hph1⟩ := hf1d
      obtain ⟨-, -, -, hph2⟩ := hf2d
      simp only [BRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · obtain ⟨-, hph1⟩ := hf1d
      obtain ⟨-, -, -, hph2⟩ := hf2d
      rcases hph2 with hph2 | hph2 <;>
        simp only [BRel, hph1, hph2] at hrel <;> exact absurd hrel (by omega)
  · have hf1 := thread_head_form hc hDom h1 ht hpair hmin (hmem_e rfl)
    have hf2 := thread_head_form hc hDom' h2 ht2 hpair' hmin' (hmem_e' rfl)
    rcases hf1 with hf1d | hf1d | hf1d | hf1d | hf1d | hf1d | hf1d | hf1d <;>
    rcases hf2 with hf2d | hf2d | hf2d | hf2d | hf2d | hf2d | hf2d | hf2d <;>
    first
      | simp only [↓reduceCtorEq, false_and, exists_false] at hf1d; done
      | simp only [↓reduceCtorEq, false_and, exists_false] at hf2d; done
      | skip
    · obtain ⟨-, -, -, hph1⟩ := hf1d
      obtain ⟨-, hph2⟩ := hf2d
      simp only [BRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · obtain ⟨-, -, -, hph1⟩ := hf1d
      obtain ⟨-, hph2⟩ := hf2d
      rcases hph1 with hph1 | hph1 <;>
        simp only [BRel, hph1, hph2] at hrel <;> exact absurd hrel (by omega)
  · have hf1 := thread_head_form hc hDom h1 ht hpair hmin (hmem_e rfl)
    have hf2 := thread_head_form hc hDom' h2 ht2 hpair' hmin' (hmem_e' rfl)
    rcases hf1 with hf1d | hf1d | hf1d | hf1d | hf1d | hf1d | hf1d | hf1d <;>
    rcases hf2 with hf2d | hf2d | hf2d | hf2d | hf2d | hf2d | hf2d | hf2d <;>
    first
      | simp only [↓reduceCtorEq, false_and, exists_false] at hf1d; done
      | simp only [↓reduceCtorEq, false_and, exists_false] at hf2d; done
      | skip
    · obtain ⟨d1, hrest1⟩ := hf1d
      obtain ⟨d2, hrest2⟩ := hf2d
      have hev1 := hrest1.1
      have hd1 := hrest1.2.1
      have hev2 := hrest2.1
      have hd2 := hrest2.2.1
      simp only [Ev.tick.injEq] at hev1 hev2
      obtain ⟨-, hd_eq1⟩ := hev1
      obtain ⟨-, hd_eq2⟩ := hev2
      rw [hd_eq1, hd1, hd_eq2, hd2, uarchAt_eq_of_event_eq hEv N le_rfl (hw.timingCell 0)]
    · obtain ⟨-, -, -, hph1⟩ := hf1d
      obtain ⟨-, -, -, hph2⟩ := hf2d
      rcases hph2 with hph2 | hph2 <;>
        simp only [BRel, hph1, hph2] at hrel <;> exact absurd hrel (by omega)
    · obtain ⟨-, -, -, hph1⟩ := hf1d
      obtain ⟨-, -, -, hph2⟩ := hf2d
      rcases hph1 with hph1 | hph1 <;>
        simp only [BRel, hph1, hph2] at hrel <;> exact absurd hrel (by omega)
    · obtain ⟨d1, hrest1⟩ := hf1d
      obtain ⟨d2, hrest2⟩ := hf2d
      have hev1 := hrest1.1
      have hd1 := hrest1.2.1
      have hev2 := hrest2.1
      have hd2 := hrest2.2.1
      simp only [Ev.tick.injEq] at hev1 hev2
      obtain ⟨-, hd_eq1⟩ := hev1
      obtain ⟨-, hd_eq2⟩ := hev2
      rw [hd_eq1, hd1, hd_eq2, hd2, uarchAt_eq_of_event_eq hEv N le_rfl (hw.timingCell 0)]
  · have hf1 := thread_head_form hc hDom h1 ht hpair hmin (hmem_e rfl)
    have hf2 := thread_head_form hc hDom' h2 ht2 hpair' hmin' (hmem_e' rfl)
    rcases hf1 with hf1d | hf1d | hf1d | hf1d | hf1d | hf1d | hf1d | hf1d <;>
    rcases hf2 with hf2d | hf2d | hf2d | hf2d | hf2d | hf2d | hf2d | hf2d <;>
    first
      | simp only [↓reduceCtorEq, false_and, exists_false] at hf1d; done
      | simp only [↓reduceCtorEq, false_and, exists_false] at hf2d; done
      | skip
    · obtain ⟨cell1, w1, hrest1⟩ := hf1d
      obtain ⟨cell2, w2, hrest2⟩ := hf2d
      have hev1 := hrest1.1
      have hcell := hrest1.2.1
      have hw2 := hrest1.2.2.1
      have hev2 := hrest2.1
      have hcell' := hrest2.2.1
      have hw2' := hrest2.2.2.1
      simp only [Ev.touch.injEq] at hev1 hev2
      obtain ⟨-, hcell1, hw1⟩ := hev1
      obtain ⟨-, hcell2, hw3⟩ := hev2
      rw [hcell1, hw1, hcell2, hw3, hcell, hw2, hcell', hw2',
        uarchAt_eq_of_event_eq hEv N le_rfl (hw.timingCell 0)]
    · obtain ⟨-, -, -, -, -, hph1⟩ := hf1d
      obtain ⟨-, -, -, -, -, hph2⟩ := hf2d
      simp only [BRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · obtain ⟨-, -, -, -, -, hph1⟩ := hf1d
      obtain ⟨-, -, -, -, -, hph2⟩ := hf2d
      simp only [BRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · obtain ⟨cell1, w1, hrest1⟩ := hf1d
      obtain ⟨cell2, w2, hrest2⟩ := hf2d
      have hev1 := hrest1.1
      have hcell := hrest1.2.1
      have hw2 := hrest1.2.2.1
      have hev2 := hrest2.1
      have hcell' := hrest2.2.1
      have hw2' := hrest2.2.2.1
      simp only [Ev.touch.injEq] at hev1 hev2
      obtain ⟨-, hcell1, hw1⟩ := hev1
      obtain ⟨-, hcell2, hw3⟩ := hev2
      rw [hcell1, hw1, hcell2, hw3, hcell, hw2, hcell', hw2',
        uarchAt_eq_of_event_eq hEv N le_rfl (hw.timingCell 0)]
  · have hpickeq := hpick (progCtx_p0_touch cell w)
    rw [pickB_touch_p0] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_touch cell w)
    rw [pickB_touch_p0] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_touch cell w)
    rw [pickB_touch_p0] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_touch cell w)
    rw [pickB_touch_p0] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_touch cell w)
    rw [pickB_touch_p0] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_recv m)
    rw [pickB_touch_p0] at hpickeq
    simp only [pickB, hl, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_recv m)
    simp only [pickB, hl, hl', Flows, Nat.zero_and, ↓reduceIte] at hpickeq
    cases hpickeq
    rfl
  · have hpickeq := hpick (progCtx_p0_recv m)
    simp only [pickB, hl, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_recv m)
    simp only [pickB, hl, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_recv m)
    simp only [pickB, hl, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_recv m)
    simp only [pickB, hl, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick progCtx_p0_crash
    rw [pickB_touch_p0] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick progCtx_p0_crash
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · rfl
  · have hpickeq := hpick progCtx_p0_crash
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick progCtx_p0_crash
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick progCtx_p0_crash
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_spec pc n cell w sc ds)
    rw [pickB_touch_p0] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_spec pc n cell w sc ds)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_spec pc n cell w sc ds)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hf1 := thread_head_form hc hDom h1 ht hpair hmin (hmem_e rfl)
    have hf2 := thread_head_form hc hDom' h2 ht2 hpair' hmin' (hmem_e' rfl)
    rcases hf1 with hf1d | hf1d | hf1d | hf1d | hf1d | hf1d | hf1d | hf1d <;>
    rcases hf2 with hf2d | hf2d | hf2d | hf2d | hf2d | hf2d | hf2d | hf2d <;>
    first
      | simp only [↓reduceCtorEq, false_and, exists_false] at hf1d; done
      | simp only [↓reduceCtorEq, false_and, exists_false] at hf2d; done
      | skip
    obtain ⟨pc1, n1, w1, sc1, ds1, hrest1⟩ := hf1d
    obtain ⟨pc2, n2, w2, sc2, ds2, hrest2⟩ := hf2d
    have hev1 := hrest1.1
    have hpc1 := hrest1.2.1
    have hph1 := hrest1.2.2.1
    have htr1 := hrest1.2.2.2
    have hev2 := hrest2.1
    have hpc2 := hrest2.2.1
    have hph2 := hrest2.2.2.1
    have htr2 := hrest2.2.2.2
    simp only [Ev.spec.injEq] at hev1 hev2
    obtain ⟨-, hpcEq1, hn1, hcell1, hw1, hsc1, hd1⟩ := hev1
    obtain ⟨-, hpcEq2, hn2, hcell2, hw3, hsc2, hd2⟩ := hev2
    subst hpcEq1
    subst hn1
    subst hcell1
    subst hw1
    subst hsc1
    subst hd1
    subst hpcEq2
    subst hn2
    subst hcell2
    subst hw3
    subst hsc2
    subst hd2
    have hpcEq : pc = pc' := by
      rw [hpc1, hpc2]
      rcases hph1 with hph1 | hph1 <;> rcases hph2 with hph2 | hph2
      · rw [pc_eq_zero_of_bPhase_zero ht hph1, pc_eq_zero_of_bPhase_zero ht2 hph2]
      · simp only [BRel, hph1, hph2] at hrel
        exact absurd hrel (by omega)
      · simp only [BRel, hph1, hph2] at hrel
        exact absurd hrel (by omega)
      · rw [pc_eq_one_of_bPhase_one ht hph1, pc_eq_one_of_bPhase_one ht2 hph2]
    have hpickeq := hpick (progCtx_p0_spec pc n (hw.timingCell 0) w sc ds)
    simp only [pickB] at hpickeq
    simp only [Ev.spec.injEq] at hpickeq
    obtain ⟨-, -, -, -, -, hscdet, -⟩ := hpickeq
    subst hscdet
    rw [← uarchAt_eq_of_event_eq hEv N le_rfl (hw.timingCell 0)] at htr2
    obtain ⟨hn, hwdet, hddet⟩ := transientB_det_p0 htr1 htr2 hpcEq ht.1.1 ht2.1.1
      ht.1.2.2.2.2.2.2.2.1 ht2.1.2.2.2.2.2.2.2.1
    rw [hpcEq, hn, hwdet, hddet]
  · have hpickeq := hpick (progCtx_p0_spec pc n cell w sc ds)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_spec pc n cell w sc ds)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_noise cell w)
    rw [pickB_touch_p0] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_noise cell w)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_noise cell w)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_noise cell w)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_noise cell w)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
    rfl
  · have hpickeq := hpick (progCtx_p0_noise cell w)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_writeBack l)
    rw [pickB_touch_p0] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_writeBack l)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_writeBack l)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_writeBack l)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_writeBack l)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_p0_writeBack l)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, p0_declAt.1, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
    rfl

end Gabbro.Core.Goal

