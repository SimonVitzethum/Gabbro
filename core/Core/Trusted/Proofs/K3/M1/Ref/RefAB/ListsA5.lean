module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.ListsA4

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The bad-load refuters over machine A (NV:228 indices 0, 21 and 30): a `const`
  putting `99999` in register `1`, then a `load` through the empty handle register
  `0` at that offset - an access naming no cell, in no layout slot, through a base
  allocated in no start. The two-step run is factored out.
-/

/-- The body of the bad-load refuter: offset `99999`, load through the empty handle. -/
def r0S : List Stmt := [.const (.num 1) 99999, .load (.num 2) (.num 0) (.num 1) .sc 0 1, .stop]

/-- The bad-load refuter text. -/
def r0 : String := printTextOf [] r0S

theorem r0_ne : ([] : List DeclLine).length + r0S.length ≠ 0 := by
  simp only [r0S, List.length_cons, List.length_nil]; omega

theorem r0_textOk : ∀ s ∈ r0S, StmtTextOk s := by
  intro s hs
  have h2 := List.mem_cons.mp hs
  rcases h2 with h | h
  · subst h
    exact stmtTextOk_const
  · have h3 := List.mem_cons.mp h
    rcases h3 with rfl | h3
    · exact stmtTextOk_load
    · have hStop := List.mem_singleton.mp h3
      subst hStop
      exact stmtTextOk_stop

theorem r0_wellFormed : WellFormedText r0 :=
  wellFormed_printNil r0_textOk r0_ne rfl (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    have h2 := List.mem_cons.mp hs
    rcases h2 with h | h
    · subst h
      rcases hst with h | ⟨r, h⟩ <;> cases h
    · have h3 := List.mem_cons.mp h
      rcases h3 with rfl | h3
      · rcases hst with h | ⟨r, h⟩ <;> cases h
      · have hStop := List.mem_singleton.mp h3
        subst hStop
        rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- The bad-load step of the refuter text. -/
def r0LoadStep (d : Nat) : Step :=
  .access 0 noCap ⟨0, .read, 99999, .sc, 0, none, 1, 0, 0⟩ none d

/-- The const-then-load run from the start state of the bad-load refuter text, with
    the reference fields after the const's tick and touch: no cell, no handle, no
    base allocated in this start. -/
theorem r0_run {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw} :
    ∃ d1 cell1 w1 d2 cell2 w2 vis2 rd2 u,
      ReachesBy (M.step r0 h) (M.init r0)
        [some (.act 0 none false d1 cell1 w1 false),
          some (.act 0 (some (r0LoadStep d2)) vis2 d2 cell2 w2 rd2)] u ∧
      ((M.start r0).after [.tick 0 (h.dur (.const 1 99999) ((M.init r0).uarch (h.timingCell ((M.init r0).ref.dom 0)))
        (ctlView ((M.init r0).ctl 0) (.const 1 99999))) false, .touch 0 cell1 w1]).cells =
        (fun _ => none) ∧
      ((M.start r0).after [.tick 0 (h.dur (.const 1 99999) ((M.init r0).uarch (h.timingCell ((M.init r0).ref.dom 0)))
        (ctlView ((M.init r0).ctl 0) (.const 1 99999))) false, .touch 0 cell1 w1]).held = (fun _ => []) ∧
      ((M.start r0).after [.tick 0 (h.dur (.const 1 99999) ((M.init r0).uarch (h.timingCell ((M.init r0).ref.dom 0)))
        (ctlView ((M.init r0).ctl 0) (.const 1 99999))) false, .touch 0 cell1 w1]).sinceStart = [] := by
  have hcode : M.code r0 = elaborateText r0 :=
    code_eq_elaborate hE (devices_printNil r0_textOk r0_ne)
  have hpc0 : ((M.init r0).ctl 0).pc = 0 := by
    have h1 : ((M.init r0).ctl 0).pc = (M.code r0).entry 0 := rfl
    rw [h1, hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r0_textOk r0_ne 0 (by rfl)
  have hinstr0 : (M.code r0).instr 0 = some (.const 1 99999) := by
    rw [hcode]
    have h0 := elaborateText_printTextOf_instr r0_textOk r0_ne (i := 0)
      (s := .const (.num 1) 99999) (by simp only [r0S, List.getElem?_cons_zero])
    simpa only [r0, elaborateStmt, elaborateOperand, List.length_nil] using h0
  obtain ⟨v1, cell1, w1, hstep1, hpc1, hreg1, hcap1, -, -, hctl1, href1⟩ :=
    const_act_from_init (M := M) (p := r0) (h := h)
      (not_codeFinal_of rfl rfl (outside_zero_printNil r0_textOk r0_ne))
      (outside_zero_printNil r0_textOk r0_ne) hpc0 hinstr0
  have hinstr1 : (M.code r0).instr (v1.ctl 0).pc = some (.load 2 0 1 .sc 0 1) := by
    have hpc1' : (v1.ctl 0).pc = 1 := by
      have h := hpc1
      simpa only [Nat.zero_add] using h
    rw [hpc1', hcode]
    have h0 := elaborateText_printTextOf_instr r0_textOk r0_ne (i := 1)
      (s := .load (.num 2) (.num 0) (.num 1) .sc 0 1)
      (by simp only [r0S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r0, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hreg1' : (v1.ctl 0).reg 1 = 99999 := by
    have h1 := hreg1 1
    simpa only [↓reduceIte,
      show (99999 : Nat) % 2 ^ 64 = 99999 from Nat.mod_eq_of_lt (by omega)] using h1
  have hstart1 : v1.ref.started 0 = true := by
    rw [href1, (apply_tick_fields _ 0 _ _).2.2.1]
    rfl
  have hend1 : v1.ref.ended 0 = false := by
    rw [href1, (apply_tick_fields _ 0 _ _).2.2.2.1]
    rfl
  have hexec1 : ∃ l, Exec h v1.ref 0 ((v1.ctl 0).atJoin (M.code r0))
      (h.dur (.load 2 0 1 .sc 0 1) (v1.uarch (h.timingCell (v1.ref.dom 0)))
        (ctlView (v1.ctl 0) (.load 2 0 1 .sc 0 1)))
      v1.wallTimeline (.load 2 0 1 .sc 0 1)
      (some (r0LoadStep (h.dur (.load 2 0 1 .sc 0 1)
        (v1.uarch (h.timingCell (v1.ref.dom 0)))
        (ctlView (v1.ctl 0) (.load 2 0 1 .sc 0 1))))) l := by
    have h0 := Exec.load (hw := h) (s := v1.ref) (c := 0)
      (l := (v1.ctl 0).atJoin (M.code r0))
      (d := h.dur (.load 2 0 1 .sc 0 1) (v1.uarch (h.timingCell (v1.ref.dom 0)))
        (ctlView (v1.ctl 0) (.load 2 0 1 .sc 0 1)))
      (tl := v1.wallTimeline) 2 0 1 .sc 0 1
    have hcapL : ((v1.ctl 0).atJoin (M.code r0)).cap 0 = noCap :=
      (ctl_atJoin_fields hctl1 (M.code r0)).2.2.2.1 0 |>.trans (hcap1 0)
    have hregL : ((v1.ctl 0).atJoin (M.code r0)).reg 1 = 99999 :=
      (ctl_atJoin_fields hctl1 (M.code r0)).2.1 1 |>.trans hreg1'
    have hword : v1.ref.word 99999 = 0 := by
      rw [href1, (apply_tick_fields _ 0 _ _).2.2.2.2.2.1]
      rfl
    have hevents : v1.ref.events = [] := by
      rw [href1, (apply_tick_fields _ 0 _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      rfl
    have hrdf : readsFrom v1.ref 99999 = none := by
      simp only [readsFrom, lastWriteAt, hevents, List.length_nil, List.range_zero,
        List.reverse_nil, List.find?_nil]
    simp only [Ctl.addr, wrapLoc, cellLabel, hcapL, hregL, noCap, Nat.zero_add,
      show (99999 : Nat) % 2 ^ 64 = 99999 from Nat.mod_eq_of_lt (by omega),
      hword, hrdf, r0LoadStep] at h0
    exact ⟨_, h0⟩
  obtain ⟨l2, hexec1⟩ := hexec1
  obtain ⟨v2, hstep2, -, -, -⟩ := act_from (M := M) (p := r0) (h := h)
    (u := v1) (c := 0) (instr := .load 2 0 1 .sc 0 1) (r := some (r0LoadStep (h.dur (.load 2 0 1 .sc 0 1)
      (v1.uarch (h.timingCell (v1.ref.dom 0)))
      (ctlView (v1.ctl 0) (.load 2 0 1 .sc 0 1)))))
    (l := l2)
    (not_codeFinal_of hstart1 hend1 (outside_zero_printNil r0_textOk r0_ne))
    (outside_zero_printNil r0_textOk r0_ne) hstart1 hend1 hinstr1 hexec1
  have hcells : ((M.start r0).after [.tick 0 (h.dur (.const 1 99999) ((M.init r0).uarch (h.timingCell ((M.init
    r0).ref.dom 0))) (ctlView ((M.init r0).ctl 0) (.const 1 99999))) false, .touch 0 cell1 w1]).cells =
      (fun _ => none) := by
    rw [after_tick_touch, (apply_tick_fields _ 0 _ _).1]
    rfl
  have hheld : ((M.start r0).after [.tick 0 (h.dur (.const 1 99999) ((M.init r0).uarch (h.timingCell ((M.init
    r0).ref.dom 0))) (ctlView ((M.init r0).ctl 0) (.const 1 99999))) false, .touch 0 cell1 w1]).held =
      (fun _ => []) := by
    rw [after_tick_touch, (apply_tick_fields _ 0 _ _).2.1]
    rfl
  have hsince : ((M.start r0).after [.tick 0 (h.dur (.const 1 99999) ((M.init r0).uarch (h.timingCell ((M.init
    r0).ref.dom 0))) (ctlView ((M.init r0).ctl 0) (.const 1 99999))) false, .touch 0 cell1 w1]).sinceStart =
      [] := by
    rw [after_tick_touch, (apply_tick_fields _ 0 _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rfl
  exact ⟨h.dur (.const 1 99999) ((M.init r0).uarch (h.timingCell ((M.init r0).ref.dom 0)))
      (ctlView ((M.init r0).ctl 0) (.const 1 99999)), cell1, w1, h.dur (.load 2 0 1 .sc 0 1)
      (v1.uarch (h.timingCell (v1.ref.dom 0)))
      (ctlView (v1.ctl 0) (.load 2 0 1 .sc 0 1)), h.timingCell (v1.ref.dom 0),
    h.touch (v1.uarch (h.timingCell (v1.ref.dom 0))) (.load 2 0 1 .sc 0 1)
      (touchOf (v1.ctl 0) l2 (.load 2 0 1 .sc 0 1)),
    visibleTo v1.ref (some (r0LoadStep (h.dur (.load 2 0 1 .sc 0 1)
        (v1.uarch (h.timingCell (v1.ref.dom 0)))
        (ctlView (v1.ctl 0) (.load 2 0 1 .sc 0 1))))), (Instr.load 2 0 1 .sc 0 1).readsArrival, v2,
    ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2 (ReachesBy.refl v2)),
    hcells, hheld, hsince⟩

/-- NV:228 index `0` (`MemorySafe`): the load names no cell at all. -/
theorem k3m1_nv228_j0 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r0 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 0 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  refine ⟨r0, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r0_wellFormed, rowsHold_printNil hE r0_textOk r0_ne hplat hblind hholds, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), ?_⟩
  obtain ⟨d1, cell1, w1, d2, cell2, w2, vis2, rd2, u, hreach, hcells, hheld, -⟩ :=
    r0_run hE (h := h)
  refine ⟨_, u, hreach, ?_⟩
  intro hg
  have h0 : MemorySafe (M.start r0) (emitted CEv.emit _) := hg
  have h1 : Usable ((M.start r0).after [.tick 0 (h.dur (.const 1 99999) ((M.init r0).uarch (h.timingCell ((M.init
    r0).ref.dom 0))) (ctlView ((M.init r0).ctl 0) (.const 1 99999))) false, .touch 0 cell1 w1]) 0 noCap :=
    (h0 2 (r0LoadStep d2) (by rfl)).1
  obtain ⟨hmem, -⟩ := h1
  rw [hheld] at hmem
  exact absurd hmem List.not_mem_nil

/-- NV:228 index `21` (`TypedRun`): the load's cell does not exist. -/
theorem k3m1_nv228_j21 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r0 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 21 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  refine ⟨r0, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r0_wellFormed, rowsHold_printNil hE r0_textOk r0_ne hplat hblind hholds, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), ?_⟩
  obtain ⟨d1, cell1, w1, d2, cell2, w2, vis2, rd2, u, hreach, hcells, -, -⟩ :=
    r0_run hE (h := h)
  refine ⟨_, u, hreach, ?_⟩
  intro hg
  have h21 : TypedRun (M.start r0) (emitted CEv.emit _) := hg
  have h0 : ∃ cell, ((M.start r0).after [.tick 0 (h.dur (.const 1 99999) ((M.init r0).uarch (h.timingCell ((M.init
    r0).ref.dom 0))) (ctlView ((M.init r0).ctl 0) (.const 1 99999))) false,
        .touch 0 cell1 w1]).cells noCap.loc = some cell ∧
      noCap.loc ≤ 99999 ∧
      cell.layout (99999 - noCap.loc) = some (0, 1) ∧ (false = true → cell.exec = false) ∧
        0 < 1 ∧ 99999 - noCap.loc + 1 ≤ cell.size :=
    h21 2 (r0LoadStep d2) (by rfl)
  obtain ⟨cell, hcell, -, -, -, -, -⟩ := h0
  rw [hcells] at hcell
  have hnone : (none : Option Cell) = some cell := hcell
  cases hnone

/-- NV:228 index `30` (`CrashScoped`): the load's base was allocated in no start. -/
theorem k3m1_nv228_j30 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r0 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 30 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  refine ⟨r0, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r0_wellFormed, rowsHold_printNil hE r0_textOk r0_ne hplat hblind hholds, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), ?_⟩
  obtain ⟨d1, cell1, w1, d2, cell2, w2, vis2, rd2, u, hreach, -, -, hsince⟩ :=
    r0_run hE (h := h)
  refine ⟨_, u, hreach, ?_⟩
  intro hg
  have h30 : CrashScoped (durableOfText r0) (M.decl r0).outside (M.start r0)
      (emitted CEv.emit _) := hg
  have h0 : (M.decl r0).outside 0 = false →
      ∀ cap, Step.capUsed (r0LoadStep d2) = some cap →
        cap.loc ∈ ((M.start r0).after [.tick 0 (h.dur (.const 1 99999) ((M.init r0).uarch (h.timingCell ((M.init
          r0).ref.dom 0))) (ctlView ((M.init r0).ctl 0) (.const 1 99999))) false,
          .touch 0 cell1 w1]).sinceStart ∧
        ∃ cell, ((M.start r0).after [.tick 0 (h.dur (.const 1 99999) ((M.init r0).uarch (h.timingCell ((M.init
          r0).ref.dom 0))) (ctlView ((M.init r0).ctl 0) (.const 1 99999))) false,
          .touch 0 cell1 w1]).cells cap.loc = some cell ∧ cell.gen = cap.gen :=
    (h30 2 (r0LoadStep d2) (by rfl)).1
  obtain ⟨hmem, -⟩ := h0 (outside_zero_printNil r0_textOk r0_ne) noCap rfl
  rw [hsince] at hmem
  exact absurd hmem List.not_mem_nil

end Gabbro.Core.Goal.M1.RefAB
