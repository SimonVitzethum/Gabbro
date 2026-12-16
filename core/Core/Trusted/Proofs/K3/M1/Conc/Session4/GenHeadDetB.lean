module

public import Core.Trusted.Proofs.K3.M1.Conc.Session4.GenHeadTouchDetB
public import Core.Trusted.Proofs.K3.M1.Conc.Session4.GenHeadTickDetB
public import Core.Trusted.Proofs.K3.M1.Conc.Session4.GenHeadSpecB
public import Core.Trusted.Proofs.K3.M1.Conc.Session4.GenHeadEmitB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.Session2
open Gabbro.Core.Goal.M1.Session
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB3

/-!
  Determinacy of the next event at the coupling bound for the generalised
  session body over B (`head_det_sessGen`): two coupled threads producing
  events at a common index `N` with matching picks produce the same event.
  Program events are forced by their head forms, transient runs by script
  determinacy, and every other event by its pick.
-/

/-- Two coupled threads at the generalised session body produce the same
    event at their common index whenever their picks there match. -/
theorem head_det_sessGen {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {decl : Decl} (hout : decl.outside 0 = false)
    {hw : Hw} (hc : hw.cpuFaults = false) {z z' : Execution} {N : Nat}
    (hDom : ∀ i d, z.DomainAt 0 i d → d = 0) (hDom' : ∀ i d, z'.DomainAt 0 i d → d = 0)
    (hNoRecv : ∀ j c m, z.event j ≠ some (.recv c m))
    (hNoRecv' : ∀ j c m, z'.event j ≠ some (.recv c m))
    (hEv : ∀ i, i < N → z.event i = z'.event i)
    {t t2 : TCtl} {eh eh' : List (Nat × Ev)}
    (h1 : Thread z (M.code txt) hw 0 t eh) (h2 : Thread z' (M.code txt) hw 0 t2 eh')
    (ht : SessGenBInvD outFirst hw t) (ht2 : SessGenBInvD outFirst hw t2)
    (hrel : SessGenBRel t t2)
    (hpair : eh.Pairwise (fun p q => p.1 < q.1))
    (hpair' : eh'.Pairwise (fun p q => p.1 < q.1))
    (hmin : ∀ p ∈ eh, N ≤ p.1) (hmin' : ∀ p ∈ eh', N ≤ p.1)
    {e e' : Ev} (he : z.event N = some e) (he' : z'.event N = some e')
    (hform : SessBEventForm e) (hform' : SessBEventForm e')
    (hmem : (N, e) ∈ eh ∨ e.ofHw = true) (hmem' : (N, e') ∈ eh' ∨ e'.ofHw = true)
    (hprog : progCtx decl e = progCtx decl e')
    {ℓ : Nat} (hpick : progCtx decl e = none → pickB decl ℓ z e = pickB decl ℓ z' e') :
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
  rcases hform with rfl | ⟨v, rfl, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, hl, -⟩ |
    rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;>
    rcases hform' with rfl | ⟨v', rfl, -⟩ | ⟨d', rd', rfl⟩ | ⟨cell', w', rfl⟩ |
    ⟨m', rfl, hl', -⟩ | rfl | ⟨pc', n', cell', w', sc', ds', rfl, -⟩ | ⟨l', v', rfl⟩ |
    ⟨cell', w', rfl⟩ | ⟨l', rfl⟩ <;>
    simp only [progCtx_sessGen_ask hout, progCtx_sessGen_send hout, progCtx_sessGen_tick hout,
      progCtx_sessGen_touch hout, progCtx_sessGen_spec hout, progCtx_sessGen_recv hout,
      progCtx_sessGen_crash hout, progCtx_sessGen_fault hout, progCtx_sessGen_noise hout,
      progCtx_sessGen_writeBack hout, ↓reduceCtorEq] at hprog
  · rfl
  · have hf1 := thread_head_ask_sessGen F hc hNoRecv h1 ht hpair hmin (hmem_e rfl)
    have hf2 := thread_head_sendLoop_sessGen F hc hNoRecv' h2 ht2 hpair' hmin' (hmem_e' rfl)
    rcases hf2 with hph2 | ⟨hph2, hf2⟩
    · simp only [SessGenBRel, hf1.1, hph2] at hrel
      exact absurd hrel (by omega)
    · rw [hf1.2] at hf2
      cases hf2
  · have hf1 := thread_head_ask_sessGen F hc hNoRecv h1 ht hpair hmin (hmem_e rfl)
    have hf2 := thread_head_tick_sessGen F hc hDom' hNoRecv' h2 ht2 hpair' hmin' (hmem_e' rfl)
    rcases hf2 with ⟨-, -, hph2, -⟩ | ⟨-, -, hph2, -⟩ | ⟨-, -, hph2 | hph2⟩ |
      ⟨-, -, hph2 | hph2⟩ | ⟨-, -, hph2⟩ | ⟨-, -, hph2 | hph2⟩ <;>
      simp only [SessGenBRel, hf1.1, hph2] at hrel <;>
      exact absurd hrel (by omega)
  · have hf1 := thread_head_sendLoop_sessGen F hc hNoRecv h1 ht hpair hmin (hmem_e rfl)
    have hf2 := thread_head_ask_sessGen F hc hNoRecv' h2 ht2 hpair' hmin' (hmem_e' rfl)
    rcases hf1 with hph1 | ⟨hph1, hf1⟩
    · simp only [SessGenBRel, hph1, hf2.1] at hrel
      exact absurd hrel (by omega)
    · rw [hf2.2] at hf1
      cases hf1
  · have hf1 := thread_head_sendLoop_sessGen F hc hNoRecv h1 ht hpair hmin (hmem_e rfl)
    have hf2 := thread_head_sendLoop_sessGen F hc hNoRecv' h2 ht2 hpair' hmin' (hmem_e' rfl)
    rcases hf1 with hph1 | ⟨hph1, hf1⟩ <;> rcases hf2 with hph2 | ⟨hph2, hf2⟩
    · rfl
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · simp only [SessGenBRel, hph1, hph2] at hrel
      exact absurd hrel (by omega)
    · rfl
  · have hf1 := thread_head_sendLoop_sessGen F hc hNoRecv h1 ht hpair hmin (hmem_e rfl)
    have hf2 := thread_head_tick_sessGen F hc hDom' hNoRecv' h2 ht2 hpair' hmin' (hmem_e' rfl)
    rcases hf1 with hph1 | ⟨hph1, -⟩ <;>
      rcases hf2 with ⟨-, -, hph2, -⟩ | ⟨-, -, hph2, -⟩ | ⟨-, -, hph2 | hph2⟩ |
        ⟨-, -, hph2 | hph2⟩ | ⟨-, -, hph2⟩ | ⟨-, -, hph2 | hph2⟩ <;>
      simp only [SessGenBRel, hph1, hph2] at hrel <;>
      exact absurd hrel (by omega)
  · have hf1 := thread_head_tick_sessGen F hc hDom hNoRecv h1 ht hpair hmin (hmem_e rfl)
    have hf2 := thread_head_ask_sessGen F hc hNoRecv' h2 ht2 hpair' hmin' (hmem_e' rfl)
    rcases hf1 with ⟨-, -, hph1, -⟩ | ⟨-, -, hph1, -⟩ | ⟨-, -, hph1 | hph1⟩ |
      ⟨-, -, hph1 | hph1⟩ | ⟨-, -, hph1⟩ | ⟨-, -, hph1 | hph1⟩ <;>
      simp only [SessGenBRel, hph1, hf2.1] at hrel <;>
      exact absurd hrel (by omega)
  · have hf1 := thread_head_tick_sessGen F hc hDom hNoRecv h1 ht hpair hmin (hmem_e rfl)
    have hf2 := thread_head_sendLoop_sessGen F hc hNoRecv' h2 ht2 hpair' hmin' (hmem_e' rfl)
    rcases hf2 with hph2 | ⟨hph2, -⟩ <;>
      rcases hf1 with ⟨-, -, hph1, -⟩ | ⟨-, -, hph1, -⟩ | ⟨-, -, hph1 | hph1⟩ |
        ⟨-, -, hph1 | hph1⟩ | ⟨-, -, hph1⟩ | ⟨-, -, hph1 | hph1⟩ <;>
      simp only [SessGenBRel, hph1, hph2] at hrel <;>
      exact absurd hrel (by omega)
  · obtain ⟨hd, hrd⟩ := thread_head_tick_det_sessGen F hc hDom hDom' hNoRecv hNoRecv' hEv
      h1 h2 ht ht2 hrel hpair hpair' hmin hmin' (hmem_e rfl) (hmem_e' rfl)
    rw [hd, hrd]
  · obtain ⟨hcell, hw⟩ := thread_head_touch_det_sessGen F hc hDom hDom' hNoRecv hNoRecv' hEv
      h1 h2 ht ht2 hrel hpair hpair' hmin hmin' (hmem_e rfl) (hmem_e' rfl)
    rw [hcell, hw]
  · have hpickeq := hpick (progCtx_sessGen_touch hout _ _)
    rw [pickB_touch_sessGen hout] at hpickeq
    simp only [pickB, hl', Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_recv hout _)
    simp only [pickB, hl, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_touch hout _ _)
    rw [pickB_touch_sessGen hout] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_touch hout _ _)
    rw [pickB_touch_sessGen hout] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_touch hout _ _)
    rw [pickB_touch_sessGen hout] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_touch hout _ _)
    rw [pickB_touch_sessGen hout] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_touch hout _ _)
    rw [pickB_touch_sessGen hout] at hpickeq
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_recv hout _)
    simp only [pickB, hl, hl', Flows, Nat.zero_and] at hpickeq
    exact hpickeq
  · have hpickeq := hpick (progCtx_sessGen_recv hout _)
    simp only [pickB, hl, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_recv hout _)
    simp only [pickB, hl, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_recv hout _)
    simp only [pickB, hl, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_recv hout _)
    simp only [pickB, hl, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_recv hout _)
    simp only [pickB, hl, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_crash hout)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_crash hout)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · rfl
  · have hpickeq := hpick (progCtx_sessGen_crash hout)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_crash hout)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_crash hout)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_crash hout)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_spec hout _ _ _ _ _ _)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_spec hout _ _ _ _ _ _)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_spec hout _ _ _ _ _ _)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hf1 := thread_head_spec_sessGen F hc hDom hNoRecv h1 ht hpair hmin (hmem_e rfl)
    have hf2 := thread_head_spec_sessGen F hc hDom' hNoRecv' h2 ht2 hpair' hmin' (hmem_e' rfl)
    obtain ⟨hcell1, hpc1, hown1, hph1, htr1⟩ := hf1
    obtain ⟨hcell2, hpc2, hown2, hph2, htr2⟩ := hf2
    have hpickeq := hpick (progCtx_sessGen_spec hout _ _ _ _ _ _)
    simp only [pickB] at hpickeq
    simp only [Ev.spec.injEq] at hpickeq
    obtain ⟨-, -, -, -, -, hsc, -⟩ := hpickeq
    subst hsc
    have hu : z.uarchAt N cell = z'.uarchAt N cell' := by
      rw [hcell1, hcell2]
      exact uarchAt_eq_of_event_eq hEv N le_rfl (hw.timingCell 0)
    rw [← hu] at htr2
    rcases sessGenPhase_none_pre ht hown1 with ⟨hph1n, hpcn1⟩ | ⟨hph1n, hpcn1⟩ |
      ⟨hph1n, hpcn1⟩ | ⟨hph1n, hpcn1⟩ | ⟨hph1n, hpcn1⟩
      · rcases sessGenPhase_none_pre ht2 hown2 with ⟨hph2, hpcn2⟩ | ⟨hph2, hpcn2⟩ |
          ⟨hph2, hpcn2⟩ | ⟨hph2, hpcn2⟩ | ⟨hph2, hpcn2⟩
· have hpcEq : pc = pc' := by rw [hpc1, hpcn1, ← hpcn2, ← hpc2]
            obtain ⟨hn, hw_eq, hds⟩ := transientB_det_sessGen F.instrCases hNoRecv hNoRecv'
              htr1 htr2 hpcEq (sessGenBInvD_reg_zero ht) (sessGenBInvD_reg_zero ht2)
              ht.2.2.1 ht2.2.2.1 ht.1.2.2.2.2.1 ht2.1.2.2.2.2.1
            rw [hcell1, hcell2, hpcEq, hn, hw_eq, hds]
· simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
· simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
· simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
· simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
      · rcases sessGenPhase_none_pre ht2 hown2 with ⟨hph2, hpcn2⟩ | ⟨hph2, hpcn2⟩ |
          ⟨hph2, hpcn2⟩ | ⟨hph2, hpcn2⟩ | ⟨hph2, hpcn2⟩
· simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
· have hpcEq : pc = pc' := by rw [hpc1, hpcn1, ← hpcn2, ← hpc2]
            obtain ⟨hn, hw_eq, hds⟩ := transientB_det_sessGen F.instrCases hNoRecv hNoRecv'
              htr1 htr2 hpcEq (sessGenBInvD_reg_zero ht) (sessGenBInvD_reg_zero ht2)
              ht.2.2.1 ht2.2.2.1 ht.1.2.2.2.2.1 ht2.1.2.2.2.2.1
            rw [hcell1, hcell2, hpcEq, hn, hw_eq, hds]
· simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
· simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
· simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
      · rcases sessGenPhase_none_pre ht2 hown2 with ⟨hph2, hpcn2⟩ | ⟨hph2, hpcn2⟩ |
          ⟨hph2, hpcn2⟩ | ⟨hph2, hpcn2⟩ | ⟨hph2, hpcn2⟩
· simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
· simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
· have hpcEq : pc = pc' := by rw [hpc1, hpcn1, ← hpcn2, ← hpc2]
            obtain ⟨hn, hw_eq, hds⟩ := transientB_det_sessGen F.instrCases hNoRecv hNoRecv'
              htr1 htr2 hpcEq (sessGenBInvD_reg_zero ht) (sessGenBInvD_reg_zero ht2)
              ht.2.2.1 ht2.2.2.1 ht.1.2.2.2.2.1 ht2.1.2.2.2.2.1
            rw [hcell1, hcell2, hpcEq, hn, hw_eq, hds]
· simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
· simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
      · rcases sessGenPhase_none_pre ht2 hown2 with ⟨hph2, hpcn2⟩ | ⟨hph2, hpcn2⟩ |
          ⟨hph2, hpcn2⟩ | ⟨hph2, hpcn2⟩ | ⟨hph2, hpcn2⟩
· simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
· simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
· simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
· have hpcEq : pc = pc' := by rw [hpc1, hpcn1, ← hpcn2, ← hpc2]
            obtain ⟨hn, hw_eq, hds⟩ := transientB_det_sessGen F.instrCases hNoRecv hNoRecv'
              htr1 htr2 hpcEq (sessGenBInvD_reg_zero ht) (sessGenBInvD_reg_zero ht2)
              ht.2.2.1 ht2.2.2.1 ht.1.2.2.2.2.1 ht2.1.2.2.2.2.1
            rw [hcell1, hcell2, hpcEq, hn, hw_eq, hds]
· simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
      · rcases sessGenPhase_none_pre ht2 hown2 with ⟨hph2, hpcn2⟩ | ⟨hph2, hpcn2⟩ |
          ⟨hph2, hpcn2⟩ | ⟨hph2, hpcn2⟩ | ⟨hph2, hpcn2⟩
· simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
· simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
· simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
· simp only [SessGenBRel, hph1, hph2] at hrel
            exact absurd hrel (by omega)
· have hpcEq : pc = pc' := by rw [hpc1, hpcn1, ← hpcn2, ← hpc2]
            obtain ⟨hn, hw_eq, hds⟩ := transientB_det_sessGen F.instrCases hNoRecv hNoRecv'
              htr1 htr2 hpcEq (sessGenBInvD_reg_zero ht) (sessGenBInvD_reg_zero ht2)
              ht.2.2.1 ht2.2.2.1 ht.1.2.2.2.2.1 ht2.1.2.2.2.2.1
            rw [hcell1, hcell2, hpcEq, hn, hw_eq, hds]
  · have hpickeq := hpick (progCtx_sessGen_spec hout _ _ _ _ _ _)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_spec hout _ _ _ _ _ _)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_spec hout _ _ _ _ _ _)
    simp only [pickB, Flows, Nat.zero_and, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_fault hout _ _)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_fault hout _ _)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_fault hout _ _)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_fault hout _ _)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_fault hout _ _)
    simp only [pickB, Ev.fault.injEq] at hpickeq
    obtain ⟨rfl, rfl⟩ := hpickeq
  · have hpickeq := hpick (progCtx_sessGen_fault hout _ _)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_fault hout _ _)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_noise hout _ _)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_noise hout _ _)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_noise hout _ _)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_noise hout _ _)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_noise hout _ _)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_noise hout _ _)
    simp only [pickB, Ev.noise.injEq] at hpickeq
    obtain ⟨rfl, rfl⟩ := hpickeq
  · have hpickeq := hpick (progCtx_sessGen_noise hout _ _)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_writeBack hout _)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_writeBack hout _)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_writeBack hout _)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_writeBack hout _)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_writeBack hout _)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_writeBack hout _)
    simp only [pickB, Ev.ctx, hout, ↓reduceIte] at hpickeq
    try split at hpickeq
    all_goals cases hpickeq
  · have hpickeq := hpick (progCtx_sessGen_writeBack hout _)
    simp only [pickB, Ev.writeBack.injEq] at hpickeq
    obtain rfl := hpickeq

end Gabbro.Core.Goal.M1.Session4
