module

public import Core.Trusted.Proofs.K3.M1.Inout2.MemStepsActA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Step classification for `p_mem` over machine A (assignment K3-W2b): from an invariant
  state, an acting step is classified in `MemStepsActA.lean` and `MemActPrologA.lean`;
  an environment step is a receive at label `0`, a crash restarting every context at
  its entry with all cells freed, or a write-back; a transient run stands at a body
  address; noise changes only the timing state.
-/

/-- Step classification for `p_mem` over machine A. -/
theorem cstep_mem_class {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) {e : Option CEv} {v : CSys}
    (hstep : CStep (M.code txt) (M.decl txt) h u e v) :
    MemInv base v ∧ @MemEvForm base u e ∧ (∀ st ∈ CEv.emit e, AllowedStepMem st) := by
  have hu0 := hu
  obtain ⟨href, hpcInv, hpcOther, hctlInv, hpcbase, hreg0, hreg2a, hreg2b, hreg3a,
    hreg3b, hreg3c, hfreed, hcellInv⟩ := hu
  have hrefFull : MemRefInv u.ref := href
  have hctlInvFull : MemCtlInv (u.ctl 0) := hctlInv
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := mem_ctx_eq_zero hu0 hstarted
    subst hc0
    exact cstep_mem_act F hf hc hu0 hout hstarted hended hinstr hexec
  | env houtStep =>
    rcases outsideStep_mem_class F hf hrefFull houtStep with
      (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩)
    · subst hc0
      refine ⟨⟨memRefInv_recv hrefFull hl hp, hpcInv, hpcOther, hctlInvFull, hpcbase,
        hreg0, hreg2a, hreg2b, hreg3a, hreg3b, hreg3c, hfreed, ?_⟩, ?_,
        allowed_emit_mem (base := base) (u := u) ?_⟩
      · exact ⟨hcellInv.1, hcellInv.2⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨m, rfl, hl, hp⟩)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨m, rfl, hl, hp⟩)))))))))
    · refine ⟨⟨memRefInv_crash hrefFull, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_⟩, ?_, allowed_emit_mem (base := base) (u := u) ?_⟩
      · refine Or.inl ?_
        show (Ctl.init (M.code txt) 0).pc = base
        simp only [Ctl.init, F.entryEq 0]
      · intro c _
        refine ⟨?_, ctlZeroInv_init⟩
        show (Ctl.init (M.code txt) c).pc = base
        simp only [Ctl.init, F.entryEq c]
      · exact ⟨fun r => rfl, fun r => rfl, fun r => rfl, fun r => rfl, fun r => rfl,
          fun e he => (List.not_mem_nil he).elim, fun r _ => rfl, fun r => rfl, rfl, rfl,
          ⟨fun r _ _ _ _ _ _ => rfl, Or.inl rfl⟩⟩
      · intro _
        exact ⟨rfl, rfl, rfl, rfl⟩
      · intro hle
        change base + 1 ≤ (Ctl.init (M.code txt) 0).pc at hle
        have hpcv : (Ctl.init (M.code txt) 0).pc = base := by
          simp only [Ctl.init, F.entryEq 0]
        omega
      · intro _
        rfl
      · intro hle
        obtain ⟨hle1, -⟩ := hle
        change base + 5 ≤ (Ctl.init (M.code txt) 0).pc at hle1
        have hpcv : (Ctl.init (M.code txt) 0).pc = base := by
          simp only [Ctl.init, F.entryEq 0]
        omega
      · intro _
        rfl
      · intro hbad
        change (Ctl.init (M.code txt) 0).pc = base + 8 at hbad
        have hpcv : (Ctl.init (M.code txt) 0).pc = base := by
          simp only [Ctl.init, F.entryEq 0]
        omega
      · intro hle
        change base + 9 ≤ (Ctl.init (M.code txt) 0).pc at hle
        have hpcv : (Ctl.init (M.code txt) 0).pc = base := by
          simp only [Ctl.init, F.entryEq 0]
        omega
      · intro _ l cell hl
        change (u.ref.cells l).map (fun cell => { cell with state := CellState.freed }) =
          some cell at hl
        cases hcl : u.ref.cells l with
        | none =>
          simp only [hcl, Option.map_none] at hl
          cases hl
        | some cell0 =>
          simp only [hcl, Option.map_some, Option.some_inj] at hl
          subst hl
          rfl
      · refine ⟨hcellInv.1, fun hle => ?_⟩
        change base + 2 ≤ (Ctl.init (M.code txt) 0).pc at hle
        have hpcv : (Ctl.init (M.code txt) 0).pc = base := by
          simp only [Ctl.init, F.entryEq 0]
        omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl rfl))))))))))
    · refine ⟨⟨memRefInv_writeBack hrefFull l, hpcInv, hpcOther, hctlInvFull, hpcbase,
        hreg0, hreg2a, hreg2b, hreg3a, hreg3b, hreg3c, hfreed, ?_⟩, ?_,
        allowed_emit_mem (base := base) (u := u) ?_⟩
      · exact ⟨hcellInv.1, hcellInv.2⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))))))))
    · refine ⟨⟨memRefInv_drainDev hrefFull l, hpcInv, hpcOther, hctlInvFull, hpcbase,
        hreg0, hreg2a, hreg2b, hreg3a, hreg3b, hreg3c, hfreed, ?_⟩, ?_,
        allowed_emit_mem (base := base) (u := u) ?_⟩
      · refine ⟨hcellInv.1, fun hle => ?_⟩
        have hword : ∀ x, (Step.apply u.ref (.drainDev l)).word x = u.ref.word x := by
          intro x
          show (if x = l then ((u.ref.devPending.find? fun p => p.2.loc = l).elim
            (u.ref.word x) (fun p => p.2.value)) else u.ref.word x) = u.ref.word x
          rw [href.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
          simp only [List.find?_nil, Option.elim_none]
          split <;> rfl
        rcases hcellInv.2 hle with hs | hf
        · obtain ⟨b, g, hcap1, hcellb, hheld, hb512, hreg8, hpcne, hw0, hw7, hr3⟩ := hs
          exact Or.inl ⟨b, g, hcap1, hcellb, hheld, hb512, hreg8, hpcne,
            fun hle2 => by rw [hword]; exact hw0 hle2,
            fun hle2 => by rw [hword]; exact hw7 hle2, hr3⟩
        · exact Or.inr hf
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨l, rfl⟩)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨l, rfl⟩)))))))))))))))))
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := mem_ctx_eq_zero hu0 hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    refine ⟨⟨memRefInv_spec hrefFull 0 pcS nS (h.timingCell (u.ref.dom 0)) wS scS dsS,
      hpcInv, hpcOther, hctlInvFull, hpcbase, hreg0, hreg2a, hreg2b, hreg3a, hreg3b,
      hreg3c, hfreed, ?_⟩, ?_, allowed_emit_mem (base := base) (u := u) ?_⟩
    · exact ⟨hcellInv.1, hcellInv.2⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨pcS, nS, h.timingCell (u.ref.dom 0), wS, scS,
          dsS, rfl, ?_⟩))))))))))))
      rw [hpcEq]
      exact hpcInv
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨pcS, nS, h.timingCell (u.ref.dom 0), wS, scS,
          dsS, rfl, ?_⟩))))))))))))
      rw [hpcEq]
      exact hpcInv
  | noise htouches =>
    refine ⟨hu0, ?_, allowed_emit_mem (base := base) (u := u) ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))))))))))))
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

end Gabbro.Core.Goal.M1.Inout
