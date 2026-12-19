module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.ListsA10

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Three declaration refuters over machine A (NV:228 indices 27, 28, 29): a send
  marked released with no `release` line (released by a `mac` result), a send
  against the declared protocol on channel `0`, and a send on channel `0` outside
  the declared reach of context `0`.
-/

/-- The body of the release refuter: `mac` into register `1`, then send it as a
    declared release on channel `0`. -/
def r27S : List Stmt := [.mac (.num 1) (.num 0) (.num 0) 0,
  .send (.num 0) (.num 1) 0 0 true none, .stop]

/-- The release refuter text. -/
def r27 : String := printTextOf [] r27S

theorem r27_ne : ([] : List DeclLine).length + r27S.length ≠ 0 := by
  simp only [r27S, List.length_cons, List.length_nil]; omega

theorem r27_textOk : ∀ s ∈ r27S, StmtTextOk s := by
  intro s hs
  have h2 := List.mem_cons.mp hs
  rcases h2 with h | h
  · subst h
    exact stmtTextOk_mac
  · have h3 := List.mem_cons.mp h
    rcases h3 with rfl | h3
    · exact stmtTextOk_send_none
    · have hStop := List.mem_singleton.mp h3
      subst hStop
      exact stmtTextOk_stop

theorem r27_wellFormed : WellFormedText r27 :=
  wellFormed_printNil r27_textOk r27_ne (by rfl) (fun t ht => by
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

/-- NV:228 index `27` (`ReleasesDeclared`): the `mac` result sent as a release on a
    channel no `release` line declares. -/
theorem k3m1_nv228_j27 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r27 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 27 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  refine ⟨r27, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r27_wellFormed, rowsHold_printNil hE r27_textOk r27_ne hplat hblind hholds, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), ?_⟩
  have hcode : M.code r27 = elaborateText r27 :=
    code_eq_elaborate hE (devices_printNil r27_textOk r27_ne)
  have hpc0 : ((M.init r27).ctl 0).pc = 0 := by
    have h1 : ((M.init r27).ctl 0).pc = (M.code r27).entry 0 := rfl
    rw [h1, hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r27_textOk r27_ne 0 (by rfl)
  have hinstr0 : (M.code r27).instr ((M.init r27).ctl 0).pc = some (.mac 1 0 0 0) := by
    rw [hpc0, hcode]
    have h0 := elaborateText_printTextOf_instr r27_textOk r27_ne (i := 0)
      (s := .mac (.num 1) (.num 0) (.num 0) 0)
      (by simp only [r27S, List.getElem?_cons_zero])
    simpa only [r27, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hexec0 : ∃ l, Exec h (M.init r27).ref 0 (((M.init r27).ctl 0).atJoin (M.code r27))
      (h.dur (.mac 1 0 0 0) ((M.init r27).uarch (h.timingCell ((M.init r27).ref.dom 0)))
        (ctlView ((M.init r27).ctl 0) (.mac 1 0 0 0)))
      (M.init r27).wallTimeline (.mac 1 0 0 0)
      (some (.crypto 0 noCap none 0 none
        (h.dur (.mac 1 0 0 0) ((M.init r27).uarch (h.timingCell ((M.init r27).ref.dom 0)))
          (ctlView ((M.init r27).ctl 0) (.mac 1 0 0 0))))) l := by
    have h0 := Exec.mac (hw := h) (s := (M.init r27).ref) (c := 0)
      (l := ((M.init r27).ctl 0).atJoin (M.code r27))
      (d := h.dur (.mac 1 0 0 0) ((M.init r27).uarch (h.timingCell ((M.init r27).ref.dom 0)))
        (ctlView ((M.init r27).ctl 0) (.mac 1 0 0 0)))
      (tl := (M.init r27).wallTimeline) 1 0 0 0
    simp only [(init_atJoin_fields (M := M) (p := r27) 0).2.2.1] at h0
    exact ⟨_, h0⟩
  obtain ⟨l1, hexec0⟩ := hexec0
  have hexec0' := hexec0
  cases hexec0' with
  | mac r key data purpose =>
    obtain ⟨v1, hstep1, hvctl1, -, href1⟩ := act_from (M := M) (p := r27) (h := h)
      (u := M.init r27) (c := 0) (instr := .mac 1 0 0 0)
      (r := some (.crypto 0 noCap none 0 none
        (h.dur (.mac 1 0 0 0) ((M.init r27).uarch (h.timingCell ((M.init r27).ref.dom 0)))
          (ctlView ((M.init r27).ctl 0) (.mac 1 0 0 0)))))
      (not_codeFinal_of rfl rfl (outside_zero_printNil r27_textOk r27_ne))
      (outside_zero_printNil r27_textOk r27_ne) rfl rfl hinstr0 hexec0
    have hrel1 : (v1.ctl 0).rel 1 = true := by
      rw [hvctl1]
      show upd (((M.init r27).ctl 0).atJoin (M.code r27)).rel 1 true 1 = true
      exact updAtSelf _ _ _
    have hpc1 : (v1.ctl 0).pc = 1 := by
      rw [hvctl1]
      show (((M.init r27).ctl 0).atJoin (M.code r27)).pc + 1 = 1
      rw [(init_atJoin_fields (M := M) (p := r27) 0).1]
      exact congrArg (· + 1) hpc0
    have hctl1 : (v1.ctl 0).ctl = [] := by
      rw [hvctl1]
      exact (init_atJoin_fields (M := M) (p := r27) 0).2.2.2.2.2.2.2.2.2
    have hinstr1 : (M.code r27).instr (v1.ctl 0).pc = some (.send 0 1 0 0 true none) := by
      rw [hpc1, hcode]
      have h0 := elaborateText_printTextOf_instr r27_textOk r27_ne (i := 1)
        (s := .send (.num 0) (.num 1) 0 0 true none)
        (by simp only [r27S, List.getElem?_cons_succ, List.getElem?_cons_zero])
      simpa only [r27, elaborateStmt, elaborateOperand, List.length_nil, Option.map_none,
        show (0 : Nat) + 1 = 1 from rfl] using h0
    have hexec1 : ∃ l, Exec h v1.ref 0 ((v1.ctl 0).atJoin (M.code r27))
        (h.dur (.send 0 1 0 0 true none) (v1.uarch (h.timingCell (v1.ref.dom 0)))
          (ctlView (v1.ctl 0) (.send 0 1 0 0 true none)))
        v1.wallTimeline (.send 0 1 0 0 true none)
        (some (.send 0
          ⟨(((v1.ctl 0).atJoin (M.code r27)).reg 0),
            joinLabel (joinLabel (joinLabel 0 (((v1.ctl 0).atJoin (M.code r27)).lab 0))
              0)
              (((v1.ctl 0).atJoin (M.code r27)).ctlLab),
            (((v1.ctl 0).atJoin (M.code r27)).reg 1)⟩ 0 true none)) l := by
      have h0 := Exec.send (hw := h) (s := v1.ref) (c := 0)
        (l := (v1.ctl 0).atJoin (M.code r27))
        (d := h.dur (.send 0 1 0 0 true none) (v1.uarch (h.timingCell (v1.ref.dom 0)))
          (ctlView (v1.ctl 0) (.send 0 1 0 0 true none)))
        (tl := v1.wallTimeline) 0 1 0 0 true none
      have hrelL : ((v1.ctl 0).atJoin (M.code r27)).rel 1 = true :=
        (ctl_atJoin_fields hctl1 (M.code r27)).2.2.2.2.2.1 1 |>.trans hrel1
      simp only [hrelL, Bool.true_and, ↓reduceIte, authMsg] at h0
      exact ⟨_, h0⟩
    obtain ⟨l2, hexec1⟩ := hexec1
    have hstart1 : v1.ref.started 0 = true := by
      rw [href1]
      show (Step.apply (Step.apply (M.init r27).ref
        (.crypto 0 noCap none 0 none
          (h.dur (.mac 1 0 0 0) ((M.init r27).uarch (h.timingCell ((M.init r27).ref.dom 0)))
            (ctlView ((M.init r27).ctl 0) (.mac 1 0 0 0))))) (.tick 0 _ _)).started 0 = true
      rw [(apply_tick_fields _ 0 _ _).2.2.1]
      rfl
    have hend1 : v1.ref.ended 0 = false := by
      rw [href1]
      show (Step.apply (Step.apply (M.init r27).ref
        (.crypto 0 noCap none 0 none
          (h.dur (.mac 1 0 0 0) ((M.init r27).uarch (h.timingCell ((M.init r27).ref.dom 0)))
            (ctlView ((M.init r27).ctl 0) (.mac 1 0 0 0))))) (.tick 0 _ _)).ended 0 = false
      rw [(apply_tick_fields _ 0 _ _).2.2.2.1]
      rfl
    obtain ⟨v2, hstep2, -, -, -⟩ := act_from (M := M) (p := r27) (h := h)
      (u := v1) (c := 0) (instr := .send 0 1 0 0 true none)
      (r := some (.send 0
        ⟨(((v1.ctl 0).atJoin (M.code r27)).reg 0),
          joinLabel (joinLabel (joinLabel 0 (((v1.ctl 0).atJoin (M.code r27)).lab 0))
            0)
            (((v1.ctl 0).atJoin (M.code r27)).ctlLab),
          (((v1.ctl 0).atJoin (M.code r27)).reg 1)⟩ 0 true none))
      (l := l2)
      (not_codeFinal_of hstart1 hend1 (outside_zero_printNil r27_textOk r27_ne))
      (outside_zero_printNil r27_textOk r27_ne) hstart1 hend1 hinstr1 hexec1
    refine ⟨_, v2,
      ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2 (ReachesBy.refl v2)), ?_⟩
    intro hg
    have h27 : ReleasesDeclared (M.decl r27) (M.start r27) (emitted CEv.emit _) := hg
    have h0app := h27 3 (.send 0
      ⟨(((v1.ctl 0).atJoin (M.code r27)).reg 0),
        joinLabel (joinLabel (joinLabel 0 (((v1.ctl 0).atJoin (M.code r27)).lab 0))
          0)
          (((v1.ctl 0).atJoin (M.code r27)).ctlLab),
        (((v1.ctl 0).atJoin (M.code r27)).reg 1)⟩ 0 true none) (by rfl)
    have hrelL : ((v1.ctl 0).atJoin (M.code r27)).rel 1 = true :=
      (ctl_atJoin_fields hctl1 (M.code r27)).2.2.2.2.2.1 1 |>.trans hrel1
    have h0 : (M.decl r27).release 0 0 = true := h0app rfl
    have hrel0 : (M.decl r27).release 0 0 = false := by
      show (Decl.ofText (printTextOf [] r27S)).release 0 0 = false
      rw [decl_release_printTextOf (fun d hd => absurd hd List.not_mem_nil)
        r27_textOk r27_ne]
      rfl
    rw [hrel0] at h0
    cases h0

end Gabbro.Core.Goal.M1.RefAB
