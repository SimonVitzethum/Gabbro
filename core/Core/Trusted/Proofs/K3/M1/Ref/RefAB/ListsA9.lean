module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.ListsA8

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Two more allocation refuters over machine A (NV:228 indices 2 and 18): ending a
  context that still holds its live allocation (`LeakFree`), and granting a
  label-`1` cell to an outside party of clearance `0` (`OutsideCleared`). Both
  bodies allocate `512` words at base `0` through the factored allocation step.
-/

/-- The body of the leak refuter: allocate `512` words, then stop. -/
def r2S : List Stmt := [.const (.num 0) 512, .alloc (.num 1) (.num 0) 0 0 0 false, .stop]

/-- The leak refuter text. -/
def r2 : String := printTextOf [] r2S

theorem r2_ne : ([] : List DeclLine).length + r2S.length ≠ 0 := by
  simp only [r2S, List.length_cons, List.length_nil]; omega

theorem r2_textOk : ∀ s ∈ r2S, StmtTextOk s := by
  intro s hs
  have h2 := List.mem_cons.mp hs
  rcases h2 with h | h
  · subst h
    exact stmtTextOk_const
  · have h3 := List.mem_cons.mp h
    rcases h3 with h | h
    · subst h
      exact stmtTextOk_alloc
    · have h4 := List.mem_singleton.mp h
      subst h4
      exact stmtTextOk_stop

theorem r2_wellFormed : WellFormedText r2 :=
  wellFormed_printNil r2_textOk r2_ne rfl (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    have h2 := List.mem_cons.mp hs
    rcases h2 with h | h
    · subst h
      rcases hst with h | ⟨r, h⟩ <;> cases h
    · have h3 := List.mem_cons.mp h
      rcases h3 with h | h
      · subst h
        rcases hst with h | ⟨r, h⟩ <;> cases h
      · have h4 := List.mem_singleton.mp h
        subst h4
        rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- NV:228 index `2` (`LeakFree`): context `0` ends holding its live allocation. -/
theorem k3m1_nv228_j2 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r2 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 2 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  refine ⟨r2, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r2_wellFormed, rowsHold_printNil hE r2_textOk r2_ne hplat hblind hholds, ?_⟩
  have hcode : M.code r2 = elaborateText r2 :=
    code_eq_elaborate hE (devices_printNil r2_textOk r2_ne)
  have hpc0 : ((M.init r2).ctl 0).pc = 0 := by
    have h1 : ((M.init r2).ctl 0).pc = (M.code r2).entry 0 := rfl
    rw [h1, hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r2_textOk r2_ne 0 (by rfl)
  have hinstr0 : (M.code r2).instr 0 = some (.const 0 512) := by
    rw [hcode]
    have h0 := elaborateText_printTextOf_instr r2_textOk r2_ne (i := 0)
      (s := .const (.num 0) 512) (by simp only [r2S, List.getElem?_cons_zero])
    simpa only [r2, elaborateStmt, elaborateOperand, List.length_nil] using h0
  obtain ⟨v1, cell1, w1, hstep1, hpc1, hreg1, hcap1, -, -, hctl1, href1⟩ :=
    const_act_from_init (M := M) (p := r2) (h := h)
      (not_codeFinal_of rfl rfl (outside_zero_printNil r2_textOk r2_ne))
      (outside_zero_printNil r2_textOk r2_ne) hpc0 hinstr0
  have hpc1' : (v1.ctl 0).pc = 1 := by
    simpa only [show (0 : Nat) + 1 = 1 from rfl] using hpc1
  have hinstr1 : (M.code r2).instr (v1.ctl 0).pc =
      some (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) := by
    rw [hpc1', hcode]
    have h0 := elaborateText_printTextOf_instr r2_textOk r2_ne (i := 1)
      (s := .alloc (.num 1) (.num 0) 0 0 0 false)
      (by simp only [r2S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r2, elaborateStmt, elaborateOperand, List.length_nil,
      show (0 : Nat) + 1 = 1 from rfl] using h0
  have hstart1 : v1.ref.started 0 = true := by
    rw [href1, (apply_tick_fields _ 0 _ _).2.2.1]
    rfl
  have hend1 : v1.ref.ended 0 = false := by
    rw [href1, (apply_tick_fields _ 0 _ _).2.2.2.1]
    rfl
  have hreg01 : ((v1.ctl 0).atJoin (M.code r2)).reg 0 = 512 :=
    (ctl_atJoin_fields hctl1 (M.code r2)).2.1 0 |>.trans (by
      have h1 := hreg1 0
      simpa only [↓reduceIte,
        show (512 : Nat) % 2 ^ 64 = 512 from Nat.mod_eq_of_lt (by omega)] using h1)
  have hcells1 : v1.ref.cells = fun _ => none := by
    rw [href1, (apply_tick_fields _ 0 _ _).1]
    rfl
  have hdurn : (M.init r2).ref.durRegion = none := by
    show durableOfText (printTextOf [] r2S) = none
    rw [durableOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil)
      r2_textOk r2_ne]
    rfl
  have hdurR1 : v1.ref.durRegion = none := by
    rw [href1]
    exact hdurn
  set d2 := h.dur (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false)
      (v1.uarch (h.timingCell (v1.ref.dom 0)))
      (ctlView (v1.ctl 0) (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false)) with hd2def
  obtain ⟨v2, cell2, w2, hstep2, hcap2, hpc2, hctl2, -, -, -, href2⟩ :=
    alloc_act (M := M) (p := r2) (h := h) (u := v1) (entry := 1) (label := 0)
      (outside_zero_printNil r2_textOk r2_ne)
      (not_codeFinal_of hstart1 hend1 (outside_zero_printNil r2_textOk r2_ne))
      hstart1 hend1 hpc1' hctl1 (by have h := hinstr1; rw [hpc1'] at h; exact h) hreg01 hpage
      hcells1 hdurR1
  have hinstr2 : (M.code r2).instr (v2.ctl 0).pc = some (.stop) := by
    have hpc2' : (v2.ctl 0).pc = 2 := by
      simpa only [show (1 : Nat) + 1 = 2 from rfl] using hpc2
    rw [hpc2', hcode]
    have h0 := elaborateText_printTextOf_instr r2_textOk r2_ne (i := 2)
      (s := .stop)
      (by simp only [r2S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [r2, elaborateStmt, elaborateOperand, List.length_nil,
      show (0 : Nat) + 2 = 2 from rfl] using h0
  have hexec2 : Exec h v2.ref 0 ((v2.ctl 0).atJoin (M.code r2))
      (h.dur (.stop) (v2.uarch (h.timingCell (v2.ref.dom 0)))
        (ctlView (v2.ctl 0) (.stop)))
      v2.wallTimeline (.stop) (some (.endCtx 0)) ((v2.ctl 0).atJoin (M.code r2)) :=
    Exec.stop
  have hstart2 : v2.ref.started 0 = true := by
    rw [href2]
    show (Step.apply (Step.apply v1.ref
      (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false)) (.tick 0 _ _)).started 0 =
      true
    rw [(apply_tick_fields _ 0 _ _).2.2.1]
    exact hstart1
  have hend2 : v2.ref.ended 0 = false := by
    rw [href2]
    show (Step.apply (Step.apply v1.ref
      (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false)) (.tick 0 _ _)).ended 0 =
      false
    rw [(apply_tick_fields _ 0 _ _).2.2.2.1]
    exact hend1
  obtain ⟨v3, hstep3, -, -, href3⟩ := act_from (M := M) (p := r2) (h := h)
    (u := v2) (c := 0) (instr := .stop) (r := some (.endCtx 0))
    (l := ((v2.ctl 0).atJoin (M.code r2)))
    (not_codeFinal_of hstart2 hend2 (outside_zero_printNil r2_textOk r2_ne))
    (outside_zero_printNil r2_textOk r2_ne) hstart2 hend2 hinstr2 hexec2
  refine ⟨_, v3,
    ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2
      (ReachesBy.cons _ hstep3 (ReachesBy.refl v3))), ?_⟩
  intro hg
  have h2g : LeakFree (M.start r2) (emitted CEv.emit _) := hg
  have href1' : v1.ref = Step.apply (M.start r2)
      (.tick 0 (h.dur (.const 0 512) ((M.init r2).uarch (h.timingCell ((M.init r2).ref.dom 0)))
        (ctlView ((M.init r2).ctl 0) (.const 0 512))) false) := href1
  have hstate1 : (M.start r2).after
      [.tick 0 (h.dur (.const 0 512) ((M.init r2).uarch (h.timingCell ((M.init r2).ref.dom 0)))
          (ctlView ((M.init r2).ctl 0) (.const 0 512))) false,
        .touch 0 cell1 w1] = v1.ref := by
    rw [after_tick_touch]
    exact href1'.symm
  have hstate2 : (M.start r2).after
      [.tick 0 (h.dur (.const 0 512) ((M.init r2).uarch (h.timingCell ((M.init r2).ref.dom 0)))
          (ctlView ((M.init r2).ctl 0) (.const 0 512))) false,
        .touch 0 cell1 w1,
        .alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false,
        .tick 0 d2 (Instr.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false).readsArrival,
        .touch 0 cell2 w2] = v2.ref := by
    show Step.apply (Step.apply (Step.apply (Step.apply (Step.apply (M.start r2)
        (.tick 0 (h.dur (.const 0 512) ((M.init r2).uarch (h.timingCell ((M.init r2).ref.dom 0)))
          (ctlView ((M.init r2).ctl 0) (.const 0 512))) false))
        (.touch 0 cell1 w1))
        (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false))
        (.tick 0 d2 (Instr.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false).readsArrival))
        (.touch 0 cell2 w2) = v2.ref
    repeat (rw [apply_touch])
    rw [hd2def, ← href1', ← href2]
  have h0 : ∀ cap ∈ v2.ref.held 0, ∀ cell, v2.ref.cells cap.loc = some cell →
      cap.gen = cell.gen → v2.ref.started (v2.ref.creator cap.loc cap.gen) = true →
      cell.state ≠ .live := by
    have h0list : ∀ cap ∈ ((M.start r2).after
        [.tick 0 (h.dur (.const 0 512) ((M.init r2).uarch (h.timingCell ((M.init r2).ref.dom 0)))
            (ctlView ((M.init r2).ctl 0) (.const 0 512))) false,
          .touch 0 cell1 w1,
          .alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false,
          .tick 0 d2 (Instr.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false).readsArrival,
          .touch 0 cell2 w2]).held 0, ∀ cell,
        ((M.start r2).after
          [.tick 0 (h.dur (.const 0 512) ((M.init r2).uarch (h.timingCell ((M.init r2).ref.dom 0)))
              (ctlView ((M.init r2).ctl 0) (.const 0 512))) false,
            .touch 0 cell1 w1,
            .alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false,
            .tick 0 d2 (Instr.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false).readsArrival,
            .touch 0 cell2 w2]).cells cap.loc = some cell →
        cap.gen = cell.gen →
        ((M.start r2).after
          [.tick 0 (h.dur (.const 0 512) ((M.init r2).uarch (h.timingCell ((M.init r2).ref.dom 0)))
              (ctlView ((M.init r2).ctl 0) (.const 0 512))) false,
            .touch 0 cell1 w1,
            .alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false,
            .tick 0 d2 (Instr.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false).readsArrival,
            .touch 0 cell2 w2]).started
          (((M.start r2).after
            [.tick 0 (h.dur (.const 0 512) ((M.init r2).uarch (h.timingCell ((M.init r2).ref.dom 0)))
                (ctlView ((M.init r2).ctl 0) (.const 0 512))) false,
              .touch 0 cell1 w1,
              .alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false,
              .tick 0 d2 (Instr.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false).readsArrival,
              .touch 0 cell2 w2]).creator cap.loc cap.gen) = true →
        cell.state ≠ .live :=
      (h2g 5 (.endCtx 0) (by rfl)).1
    rw [hstate2] at h0list
    exact h0list
  have hmem : (⟨0, 0, true⟩ : Cap) ∈ v2.ref.held 0 := by
    have e1 : v2.ref.held 0 = (⟨0, 0, true⟩ : Cap) :: v1.ref.held 0 := by
      rw [href2, (apply_tick_fields _ 0 _ _).2.1,
        (apply_alloc_fields v1.ref 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false).2.1]
      show upd v1.ref.held 0 (⟨0, (v1.ref.cells 0).elim 0 fun c => c.gen + 1, true⟩ ::
        v1.ref.held 0) 0 = _
      rw [updAtSelf, hcells1]
      rfl
    rw [e1]
    exact List.mem_cons_self
  have hcell : v2.ref.cells 0 = some ⟨512, v1.ref.dom 0,
      (v1.ref.cells 0).elim 0 (fun c => c.gen + 1), 0, .data, 0, .live,
      (fun _ => some (0, 1)), false⟩ := by
    rw [href2, (apply_tick_fields _ 0 _ _).1,
      (apply_alloc_fields v1.ref 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false).1]
    exact updAtSelf _ _ _
  have hgen : (⟨0, 0, true⟩ : Cap).gen =
      (⟨512, v1.ref.dom 0, (v1.ref.cells 0).elim 0 (fun c => c.gen + 1), 0, .data, 0,
        .live, (fun _ => some (0, 1)), false⟩ : Cell).gen := by
    rw [hcells1]
    rfl
  have hcreator : v2.ref.creator 0 0 = 0 := by
    rw [href2]
    show (Step.apply v1.ref
      (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false)).creator 0 0 = 0
    rw [(apply_alloc_fields v1.ref 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false).2.2.2]
    show (if (0 : Nat) = 0 ∧ (0 : Nat) = (v1.ref.cells 0).elim 0 (fun c => c.gen + 1)
      then 0 else v1.ref.creator 0 0) = 0
    rw [hcells1]
    rfl
  have hleak := h0 ⟨0, 0, true⟩ hmem ⟨512, v1.ref.dom 0,
      (v1.ref.cells 0).elim 0 (fun c => c.gen + 1), 0, .data, 0, .live,
      (fun _ => some (0, 1)), false⟩ hcell hgen
      (show v2.ref.started (v2.ref.creator 0 0) = true from by rw [hcreator]; exact hstart2)
  exact hleak rfl

end Gabbro.Core.Goal.M1.RefAB
