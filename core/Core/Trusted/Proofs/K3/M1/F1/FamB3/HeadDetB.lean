module

public import Core.Trusted.Proofs.K3.M1.F1.FamB3.HeadFormF1B
public import Core.Trusted.Proofs.K3.M1.F1.FamB.PartnerZeroB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB3

open Gabbro.Core.Ref
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Axiomatic

/-!
  Determinacy of the next event at `p0` (assignment K3-B4): from phase-related controls, the
  events the two threads produce at a common index agree whenever their picks at that index
  match, since every classified event's content is forced by the phase, the timeline state
  before it, and (for a transient run) its script.
-/

/-- Two coupled threads at `p0` produce the same event at their common index whenever their
    picks there match: program events by phase and timeline state, the rest by their pick. -/
theorem head_det_f1 {C : Code} {head lbl ch : Nat} {qlab : Nat → Nat}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, C.entry c = head) {decl : Decl} (hout : decl.outside 0 = false)
    {hw : Hw} (hc : hw.cpuFaults = false) {z z' : Execution} {N : Nat}
    (hDom : ∀ i d, z.DomainAt 0 i d → d = 0) (hDom' : ∀ i d, z'.DomainAt 0 i d → d = 0)
    (hEv : ∀ i, i < N → z.event i = z'.event i)
    {t t2 : TCtl} {eh eh' : List (Nat × Ev)}
    (h1 : Thread z C hw 0 t eh) (h2 : Thread z' C hw 0 t2 eh')
    (ht : BInvD head lbl ch hw t) (ht2 : BInvD head lbl ch hw t2) (hrel : BRel head t t2)
    (hpair : eh.Pairwise (fun p q => p.1 < q.1))
    (hpair' : eh'.Pairwise (fun p q => p.1 < q.1))
    (hmin : ∀ p ∈ eh, N ≤ p.1) (hmin' : ∀ p ∈ eh', N ≤ p.1)
    {e e' : Ev} (he : z.event N = some e) (he' : z'.event N = some e')
    (hform : f1BEventForm head lbl ch qlab e) (hform' : f1BEventForm head lbl ch qlab e')
    (hmem : (N, e) ∈ eh ∨ e.ofHw = true) (hmem' : (N, e') ∈ eh' ∨ e'.ofHw = true)
    (hprog : progCtx decl e = progCtx decl e') {ℓ : Nat}
    (hpick : progCtx decl e = none →
      pickB decl ℓ z e = pickB decl ℓ z' e') :
    zeroEv ℓ e = zeroEv ℓ e' := by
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
  rcases hform with heq | ⟨d, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, hl, hpl⟩ | heq |
    ⟨pc, n, cell, w, sc, ds, heq, hpc01⟩ | ⟨l, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;>
  rcases hform' with heq' | ⟨d', _rd', heq'⟩ | ⟨cell', w', heq'⟩ | ⟨m', heq', hl', hpl'⟩ | heq' |
    ⟨pc', n', cell', w', sc', ds', heq', hpc01'⟩ | ⟨l', v', heq'⟩ | ⟨cell', w', heq'⟩ |
    ⟨l', heq'⟩ | ⟨l', heq'⟩ <;>
  subst_vars <;>
  simp only [progCtx_f1_send hout, progCtx_f1_tick hout, progCtx_f1_touch hout,
    progCtx_f1_spec hout, progCtx_f1_recv hout, progCtx_f1_crash hout,
    progCtx_f1_fault hout, progCtx_f1_noise hout, progCtx_f1_writeBack hout,
    progCtx_f1_drainDev hout,
    ↓reduceCtorEq] at hprog
  · rfl
  · have hf1 := thread_head_form hInstr hentry hc hDom h1 ht hpair hmin (hmem_e rfl)
    have hf2 := thread_head_form hInstr hentry hc hDom' h2 ht2 hpair' hmin' (hmem_e' rfl)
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
  · have hf1 := thread_head_form hInstr hentry hc hDom h1 ht hpair hmin (hmem_e rfl)
    have hf2 := thread_head_form hInstr hentry hc hDom' h2 ht2 hpair' hmin' (hmem_e' rfl)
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
  · have hf1 := thread_head_form hInstr hentry hc hDom h1 ht hpair hmin (hmem_e rfl)
    have hf2 := thread_head_form hInstr hentry hc hDom' h2 ht2 hpair' hmin' (hmem_e' rfl)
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
      obtain ⟨_, hd_eq1, hrd1⟩ := hev1
      obtain ⟨_, hd_eq2, hrd2⟩ := hev2
      rw [hd_eq1, hd1, hd_eq2, hd2, hrd1, hrd2, uarchAt_eq_of_event_eq hEv N le_rfl (hw.timingCell 0)]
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
      obtain ⟨_, hd_eq1, hrd1⟩ := hev1
      obtain ⟨_, hd_eq2, hrd2⟩ := hev2
      rw [hd_eq1, hd1, hd_eq2, hd2, hrd1, hrd2, uarchAt_eq_of_event_eq hEv N le_rfl (hw.timingCell 0)]
  · have hf1 := thread_head_form hInstr hentry hc hDom h1 ht hpair hmin (hmem_e rfl)
    have hf2 := thread_head_form hInstr hentry hc hDom' h2 ht2 hpair' hmin' (hmem_e' rfl)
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
  · have hpickeq := hpick (progCtx_f1_touch hout cell w)
    rw [pickB_touch_f1 hout] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_touch hout cell w)
    rw [pickB_touch_f1 hout] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_touch hout cell w)
    rw [pickB_touch_f1 hout] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_touch hout cell w)
    rw [pickB_touch_f1 hout] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_touch hout cell w)
    rw [pickB_touch_f1 hout] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_touch hout cell w)
    rw [pickB_touch_f1 hout] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_touch hout cell w)
    rw [pickB_touch_f1 hout] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_recv hout m)
    rw [pickB_touch_f1 hout] at hpickeq
    simp only [pickB, hl, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_recv hout m)
    by_cases hfl : Flows m.label ℓ <;> by_cases hfl' : Flows m'.label ℓ
    · simp only [pickB, hfl, hfl', ↓reduceIte] at hpickeq
      simp only [zeroEv, hfl, hfl', ↓reduceIte]
      exact hpickeq
    · rw [pickB_recv_of_flows hfl, pickB_recv_of_not_flows hfl'] at hpickeq
      simp only [Ev.recv.injEq] at hpickeq
      obtain ⟨-, hm⟩ := hpickeq
      have hlab : m'.label = m.label := (congrArg Message.label hm).symm
      exact (hfl' (by rw [hlab]; exact hfl)).elim
    · rw [pickB_recv_of_not_flows hfl, pickB_recv_of_flows hfl'] at hpickeq
      simp only [Ev.recv.injEq] at hpickeq
      obtain ⟨-, hm⟩ := hpickeq
      have hlab : m.label = m'.label := by rw [← hm]
      rw [← hlab] at hfl'
      exact (hfl hfl').elim
    · simp only [pickB, hfl, hfl', ↓reduceIte, Ev.recv.injEq] at hpickeq
      obtain ⟨-, hm⟩ := hpickeq
      simp only [zeroEv, hfl, hfl', ↓reduceIte]
      rw [hm]
  · have hpickeq := hpick (progCtx_f1_recv hout m)
    simp only [pickB, hl, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_recv hout m)
    simp only [pickB, hl, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_recv hout m)
    simp only [pickB, hl, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_recv hout m)
    simp only [pickB, hl, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_recv hout m)
    simp only [pickB, hl, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_recv hout m)
    simp only [pickB, hl, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_crash hout)
    rw [pickB_touch_f1 hout] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_crash hout)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · rfl
  · have hpickeq := hpick (progCtx_f1_crash hout)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_crash hout)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_crash hout)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_crash hout)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_crash hout)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_spec hout pc n cell w sc ds)
    rw [pickB_touch_f1 hout] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_spec hout pc n cell w sc ds)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_spec hout pc n cell w sc ds)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hf1 := thread_head_form hInstr hentry hc hDom h1 ht hpair hmin (hmem_e rfl)
    have hf2 := thread_head_form hInstr hentry hc hDom' h2 ht2 hpair' hmin' (hmem_e' rfl)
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
      · rw [pc_eq_head_of_bPhase_zero ht hph1, pc_eq_head_of_bPhase_zero ht2 hph2]
      · simp only [BRel, hph1, hph2] at hrel
        exact absurd hrel (by omega)
      · simp only [BRel, hph1, hph2] at hrel
        exact absurd hrel (by omega)
      · rw [pc_eq_head1_of_bPhase_one ht hph1, pc_eq_head1_of_bPhase_one ht2 hph2]
    have hpickeq := hpick (progCtx_f1_spec hout pc n (hw.timingCell 0) w sc ds)
    simp only [pickB] at hpickeq
    simp only [Ev.spec.injEq] at hpickeq
    obtain ⟨-, -, -, -, -, hscdet, -⟩ := hpickeq
    subst hscdet
    rw [← uarchAt_eq_of_event_eq hEv N le_rfl (hw.timingCell 0)] at htr2
    obtain ⟨hn, hwdet, hddet⟩ := transientB_det_f1 hInstr htr1 htr2 hpcEq ht.1.1 ht2.1.1
      ht.1.2.2.2.2.2.2.2.1 ht2.1.2.2.2.2.2.2.2.1
    rw [hpcEq, hn, hwdet, hddet]
  · have hpickeq := hpick (progCtx_f1_spec hout pc n cell w sc ds)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_spec hout pc n cell w sc ds)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_spec hout pc n cell w sc ds)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_spec hout pc n cell w sc ds)
    simp only [pickB] at hpickeq
    cases hpickeq
  · have hpickeq := hpick (progCtx_f1_fault hout l v)
    rw [pickB_touch_f1 hout] at hpickeq
    simp only [pickB] at hpickeq
    cases hpickeq
  · have hpickeq := hpick (progCtx_f1_fault hout l v)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_fault hout l v)
    simp only [pickB] at hpickeq
    cases hpickeq
  · have hpickeq := hpick (progCtx_f1_fault hout l v)
    simp only [pickB] at hpickeq
    cases hpickeq
  · have hpickeq := hpick (progCtx_f1_fault hout l v)
    simp only [pickB] at hpickeq
    cases hpickeq
    rfl
  · have hpickeq := hpick (progCtx_f1_fault hout l v)
    simp only [pickB] at hpickeq
    cases hpickeq
  · have hpickeq := hpick (progCtx_f1_fault hout l v)
    simp only [pickB] at hpickeq
    cases hpickeq
  · have hpickeq := hpick (progCtx_f1_fault hout l v)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_noise hout cell w)
    rw [pickB_touch_f1 hout] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_noise hout cell w)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_noise hout cell w)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_noise hout cell w)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_noise hout cell w)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_noise hout cell w)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
    rfl
  · have hpickeq := hpick (progCtx_f1_noise hout cell w)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_noise hout cell w)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_noise hout cell w)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_writeBack hout l)
    rw [pickB_touch_f1 hout] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_writeBack hout l)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_writeBack hout l)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_writeBack hout l)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_writeBack hout l)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_writeBack hout l)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_writeBack hout l)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
    rfl
  · have hpickeq := hpick (progCtx_f1_writeBack hout l)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_drainDev hout l)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_drainDev hout l)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_drainDev hout l)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_drainDev hout l)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_drainDev hout l)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_f1_drainDev hout l)
    simp only [pickB] at hpickeq
    obtain rfl : l = l' := by
      simpa only [Ev.drainDev.injEq] using hpickeq
    rfl

end Gabbro.Core.Goal.M1.FamB3

