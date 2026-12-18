module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.ListsA2

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Two more list refuters over machine A (NV:228), each one instruction from the
  start: shares confined (index 25, a `share` of the empty handle register) and
  TOCTOU freedom (index 1, a `store` citing an answer that never arrived; the
  authority the instruction takes is the phantom answer).
-/

/-- The body of the share refuter: share handle register `0`, initially empty. -/
def r25S : List Stmt := [.share (.num 0) (.num 0)]

/-- The share refuter text. -/
def r25 : String := printTextOf [] r25S

theorem r25_ne : ([] : List DeclLine).length + r25S.length ≠ 0 := by
  simp only [r25S, List.length_cons, List.length_nil]; omega

theorem r25_textOk : ∀ s ∈ r25S, StmtTextOk s := by
  intro s hs
  simp only [r25S, List.mem_singleton] at hs
  subst hs
  exact stmtTextOk_share

theorem r25_wellFormed : WellFormedText r25 :=
  wellFormed_printNil r25_textOk r25_ne rfl (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r25S, List.mem_singleton] at hs
    subst hs
    rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- NV:228 index `25` (`SharesConfinedRun`): the shared handle is not usable. -/
theorem k3m1_nv228_j25 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r25 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 25 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  refine ⟨r25, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r25_wellFormed, rowsHold_printNil hE r25_textOk r25_ne hplat hblind hholds, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), ?_⟩
  have hcode : M.code r25 = elaborateText r25 :=
    code_eq_elaborate hE (devices_printNil r25_textOk r25_ne)
  have hpc0 : ((M.init r25).ctl 0).pc = 0 := by
    have h1 : ((M.init r25).ctl 0).pc = (M.code r25).entry 0 := rfl
    rw [h1, hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r25_textOk r25_ne 0 (by rfl)
  have hinstr : (M.code r25).instr ((M.init r25).ctl 0).pc =
      some (.share 0 0) := by
    rw [hpc0, hcode]
    have h0 := elaborateText_printTextOf_instr r25_textOk r25_ne (i := 0)
      (s := .share (.num 0) (.num 0)) (by simp only [r25S, List.getElem?_cons_zero])
    simpa only [r25, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hexec : Exec h (M.init r25).ref 0 (((M.init r25).ctl 0).atJoin (M.code r25))
      (h.dur (.share 0 0) ((M.init r25).uarch (h.timingCell ((M.init r25).ref.dom 0)))
        (ctlView ((M.init r25).ctl 0) (.share 0 0)))
      (M.init r25).wallTimeline (.share 0 0) (some (.share 0 0 noCap (joinLabel (joinLabel (cellLabel (M.init r25).ref ((((M.init r25).ctl 0).atJoin (M.code r25)).cap 0)) (((M.init r25).ctl 0).atJoin (M.code r25)).capLab 0) (((M.init r25).ctl 0).atJoin (M.code r25)).ctlLab)))
      ((((M.init r25).ctl 0).atJoin (M.code r25)).next) := by
    have h0 := Exec.share (hw := h) (s := (M.init r25).ref) (c := 0)
      (l := ((M.init r25).ctl 0).atJoin (M.code r25))
      (d := h.dur (.share 0 0) ((M.init r25).uarch (h.timingCell ((M.init r25).ref.dom 0)))
        (ctlView ((M.init r25).ctl 0) (.share 0 0)))
      (tl := (M.init r25).wallTimeline) 0 0
    simp only [(init_atJoin_fields (M := M) (p := r25) 0).2.1,
      (init_atJoin_fields (M := M) (p := r25) 0).2.2.1] at h0
    exact h0
  obtain ⟨v, hstep, -, -, -⟩ := act_from (M := M) (p := r25) (h := h)
    (u := M.init r25) (c := 0) (instr := .share 0 0) (r := some (.share 0 0 noCap (joinLabel (joinLabel (cellLabel (M.init r25).ref ((((M.init r25).ctl 0).atJoin (M.code r25)).cap 0)) (((M.init r25).ctl 0).atJoin (M.code r25)).capLab 0) (((M.init r25).ctl 0).atJoin (M.code r25)).ctlLab)))
    (l := (((M.init r25).ctl 0).atJoin (M.code r25)).next)
    (not_codeFinal_of rfl rfl (outside_zero_printNil r25_textOk r25_ne))
    (outside_zero_printNil r25_textOk r25_ne) rfl rfl hinstr hexec
  refine ⟨_, v, ReachesBy.cons _ hstep (ReachesBy.refl v), ?_⟩
  intro hg
  have h25 : SharesConfinedRun (M.start r25) (emitted CEv.emit _) := hg
  have h0 : Usable (M.start r25) 0 noCap :=
    h25 0 (.share 0 0 noCap (joinLabel (joinLabel (cellLabel (M.init r25).ref ((((M.init r25).ctl 0).atJoin (M.code r25)).cap 0)) (((M.init r25).ctl 0).atJoin (M.code r25)).capLab 0) (((M.init r25).ctl 0).atJoin (M.code r25)).ctlLab)) (by rfl)
  obtain ⟨hmem, -⟩ := h0
  have hh : (M.start r25).held 0 = [] := rfl
  rw [hh] at hmem
  exact absurd hmem List.not_mem_nil

/-- The body of the TOCTOU refuter: a `store` citing question `0`, never answered. -/
def r1S : List Stmt := [.store (.num 0) (.num 0) (.num 0) .sc 0 1 (some (.num 0))]

/-- The TOCTOU refuter text. -/
def r1 : String := printTextOf [] r1S

theorem r1_ne : ([] : List DeclLine).length + r1S.length ≠ 0 := by
  simp only [r1S, List.length_cons, List.length_nil]; omega

theorem r1_textOk : ∀ s ∈ r1S, StmtTextOk s := by
  intro s hs
  simp only [r1S, List.mem_singleton] at hs
  subst hs
  refine ⟨⟨True.intro, True.intro, True.intro, optPrintable_num 0⟩, ?_⟩
  intro w hw
  simp only [printStmt, printOperand, optSuffix, List.mem_cons, List.not_mem_nil,
    or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wordOk_store_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_wordOfOrder .sc
  · exact wordOk_numWord 0
  · exact wordOk_numWord 1
  · exact wordOk_numWord 0

theorem r1_wellFormed : WellFormedText r1 :=
  wellFormed_printNil r1_textOk r1_ne rfl (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r1S, List.mem_singleton] at hs
    subst hs
    rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- NV:228 index `1` (`ToctouFree`): the store's authority is the phantom answer to
    question `0`, which context `0` never received. -/
theorem k3m1_nv228_j1 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r1 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 1 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  refine ⟨r1, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r1_wellFormed, rowsHold_printNil hE r1_textOk r1_ne hplat hblind hholds, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), ?_⟩
  have hcode : M.code r1 = elaborateText r1 :=
    code_eq_elaborate hE (devices_printNil r1_textOk r1_ne)
  have hpc0 : ((M.init r1).ctl 0).pc = 0 := by
    have h1 : ((M.init r1).ctl 0).pc = (M.code r1).entry 0 := rfl
    rw [h1, hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r1_textOk r1_ne 0 (by rfl)
  have hinstr : (M.code r1).instr ((M.init r1).ctl 0).pc =
      some (.store 0 0 0 .sc 0 1 (some 0)) := by
    rw [hpc0, hcode]
    have h0 := elaborateText_printTextOf_instr r1_textOk r1_ne (i := 0)
      (s := .store (.num 0) (.num 0) (.num 0) .sc 0 1 (some (.num 0)))
      (by simp only [r1S, List.getElem?_cons_zero])
    simpa only [r1, elaborateStmt, elaborateOperand, List.length_nil, Option.map_some]
      using h0
  have hexec : ∃ d, Exec h (M.init r1).ref 0 (((M.init r1).ctl 0).atJoin (M.code r1))
      (h.dur (.store 0 0 0 .sc 0 1 (some 0))
        ((M.init r1).uarch (h.timingCell ((M.init r1).ref.dom 0)))
        (ctlView ((M.init r1).ctl 0) (.store 0 0 0 .sc 0 1 (some 0))))
      (M.init r1).wallTimeline (.store 0 0 0 .sc 0 1 (some 0))
      (some (Step.access 0 noCap ⟨0, .write, 0, .sc, 0, none, 1, 0, 0⟩
        (some ⟨0, 0, 2 ^ 64⟩) d))
      ((((M.init r1).ctl 0).atJoin (M.code r1)).next) := by
    refine ⟨h.dur (.store 0 0 0 .sc 0 1 (some 0))
      ((M.init r1).uarch (h.timingCell ((M.init r1).ref.dom 0)))
      (ctlView ((M.init r1).ctl 0) (.store 0 0 0 .sc 0 1 (some 0))), ?_⟩
    have h0 := Exec.store (hw := h) (s := (M.init r1).ref) (c := 0)
      (l := ((M.init r1).ctl 0).atJoin (M.code r1))
      (d := h.dur (.store 0 0 0 .sc 0 1 (some 0))
        ((M.init r1).uarch (h.timingCell ((M.init r1).ref.dom 0)))
        (ctlView ((M.init r1).ctl 0) (.store 0 0 0 .sc 0 1 (some 0))))
      (tl := (M.init r1).wallTimeline) 0 0 0 .sc 0 1 (some 0)
    have hrecv : (M.init r1).ref.received = [] := rfl
    obtain ⟨-, hreg, -, -, hlab, -, hcapLab, -, hctlLab, -⟩ :=
      init_atJoin_fields (M := M) (p := r1) 0
    have hauth : authMsg (M.init r1).ref 0 (((M.init r1).ctl 0).atJoin (M.code r1))
        (some 0) = some ⟨0, 0, 2 ^ 64⟩ := by
      simp only [authMsg, hreg, newestReceived, hrecv]
      rfl
    simp only [hreg, hlab, hcapLab, hctlLab, Ctl.addr, wrapLoc,
      (init_atJoin_fields (M := M) (p := r1) 0).2.2.1, hauth,
      joinLabel_zero_right, joinLabel_zero_left, Nat.zero_mod] at h0
    exact h0
  obtain ⟨d, hexec⟩ := hexec
  obtain ⟨v, hstep, -, -, -⟩ := act_from (M := M) (p := r1) (h := h)
    (u := M.init r1) (c := 0) (instr := .store 0 0 0 .sc 0 1 (some 0))
    (r := some (Step.access 0 noCap ⟨0, .write, 0, .sc, 0, none, 1, 0, 0⟩
      (some ⟨0, 0, 2 ^ 64⟩) d))
    (l := (((M.init r1).ctl 0).atJoin (M.code r1)).next)
    (not_codeFinal_of rfl rfl (outside_zero_printNil r1_textOk r1_ne))
    (outside_zero_printNil r1_textOk r1_ne) rfl rfl hinstr hexec
  refine ⟨_, v, ReachesBy.cons _ hstep (ReachesBy.refl v), ?_⟩
  intro hg
  have h1 : ToctouFree (M.start r1) (emitted CEv.emit _) := hg
  have h0 : (0, (⟨0, 0, 2 ^ 64⟩ : Msg)) ∈ (M.start r1).received :=
    (h1 0 (Step.access 0 noCap ⟨0, .write, 0, .sc, 0, none, 1, 0, 0⟩
      (some ⟨0, 0, 2 ^ 64⟩) d) (by rfl)).2
  have hh : (M.start r1).received = [] := rfl
  rw [hh] at h0
  exact absurd h0 List.not_mem_nil

end Gabbro.Core.Goal.M1.RefAB
