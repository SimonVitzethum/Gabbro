module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.StepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The first list refuters over machine A (NV:228): declared clauses (index 15, an
  `assert` of the initially zero register), downward flow (index 3, a send at label
  `1` on channel `0`), order obligations (index 12, a `require` never marked) and
  declared switches (index 31, a switch to domain `1` with no `switch` line). Each
  body is one instruction from the start state; the refused text itself is the
  assumption `M.accepts r = false` the brief allows (W16 keeps it out of `L`).
-/

/-- The body of the clause refuter: assert register `0`, initially `0`. -/
def r15S : List Stmt := [.assert (.num 0), .stop]

/-- The clause refuter text. -/
def r15 : String := printTextOf [] r15S

theorem r15_ne : ([] : List DeclLine).length + r15S.length ≠ 0 := by
  simp only [r15S, List.length_cons, List.length_nil]; omega

theorem r15_textOk : ∀ s ∈ r15S, StmtTextOk s := by
  intro s hs
  simp only [r15S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_assert
  · exact stmtTextOk_stop

theorem r15_wellFormed : WellFormedText r15 :=
  wellFormed_printNil r15_textOk r15_ne rfl (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r15S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;> cases h
    · rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- NV:228 index `15` (`ClausesHold`): the assert of register `0` at the start is a
    clause step that does not hold. -/
theorem k3m1_nv228_j15 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r15 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 15 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  refine ⟨r15, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r15_wellFormed, rowsHold_printNil hE r15_textOk r15_ne hplat hblind hholds, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), ?_⟩
  have hcode : M.code r15 = elaborateText r15 :=
    code_eq_elaborate hE (devices_printNil r15_textOk r15_ne)
  have hpc0 : ((M.init r15).ctl 0).pc = 0 := by
    have h1 : ((M.init r15).ctl 0).pc = (M.code r15).entry 0 := rfl
    rw [h1, hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r15_textOk r15_ne 0 (by rfl)
  have hinstr : (M.code r15).instr ((M.init r15).ctl 0).pc = some (.assert 0) := by
    rw [hpc0, hcode]
    have h0 := elaborateText_printTextOf_instr r15_textOk r15_ne (i := 0)
      (s := .assert (.num 0)) (by simp only [r15S, List.getElem?_cons_zero])
    simpa only [r15, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hexec : Exec h (M.init r15).ref 0 (((M.init r15).ctl 0).atJoin (M.code r15))
      (h.dur (.assert 0) ((M.init r15).uarch (h.timingCell ((M.init r15).ref.dom 0)))
        (ctlView ((M.init r15).ctl 0) (.assert 0)))
      (M.init r15).wallTimeline (.assert 0) (some (.clause 0 false))
      ((((M.init r15).ctl 0).atJoin (M.code r15)).next) := by
    have h0 : Exec h (M.init r15).ref 0 (((M.init r15).ctl 0).atJoin (M.code r15))
        (h.dur (.assert 0) ((M.init r15).uarch (h.timingCell ((M.init r15).ref.dom 0)))
          (ctlView ((M.init r15).ctl 0) (.assert 0)))
        (M.init r15).wallTimeline (.assert 0)
        (some (.clause 0
          (decide ((((M.init r15).ctl 0).atJoin (M.code r15)).reg 0 ≠ 0))))
        ((((M.init r15).ctl 0).atJoin (M.code r15)).next) := Exec.assert 0
    rw [(init_atJoin_fields 0).2.1] at h0
    exact h0
  obtain ⟨v, hstep, -, -, -⟩ := act_from (M := M) (p := r15) (h := h)
    (u := M.init r15) (c := 0) (instr := .assert 0) (r := some (.clause 0 false))
    (l := (((M.init r15).ctl 0).atJoin (M.code r15)).next)
    (not_codeFinal_of rfl rfl (outside_zero_printNil r15_textOk r15_ne))
    (outside_zero_printNil r15_textOk r15_ne) rfl rfl hinstr hexec
  refine ⟨_, v, ReachesBy.cons _ hstep (ReachesBy.refl v), ?_⟩
  intro hg
  have h15 : ClausesHold (M.start r15) (emitted CEv.emit _) := hg
  have h0 := h15 0 (.clause 0 false) (by rfl)
  exact Bool.noConfusion h0

/-- The body of the flow refuter: one send at label `1` on channel `0`. -/
def r3S : List Stmt := [.send (.num 0) (.num 0) 1 0 false none, .stop]

/-- The downward-flow refuter text. -/
def r3 : String := printTextOf [] r3S

theorem r3_ne : ([] : List DeclLine).length + r3S.length ≠ 0 := by
  simp only [r3S, List.length_cons, List.length_nil]; omega

theorem r3_textOk : ∀ s ∈ r3S, StmtTextOk s := by
  intro s hs
  simp only [r3S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_send_none
  · exact stmtTextOk_stop

theorem r3_wellFormed : WellFormedText r3 :=
  wellFormed_printNil r3_textOk r3_ne rfl (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r3S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;> cases h
    · rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- NV:228 index `3` (`NoDownFlow`): the send's label `1` does not flow to channel `0`. -/
theorem k3m1_nv228_j3 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r3 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 3 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  refine ⟨r3, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r3_wellFormed, rowsHold_printNil hE r3_textOk r3_ne hplat hblind hholds, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), ?_⟩
  have hcode : M.code r3 = elaborateText r3 :=
    code_eq_elaborate hE (devices_printNil r3_textOk r3_ne)
  have hpc0 : ((M.init r3).ctl 0).pc = 0 := by
    have h1 : ((M.init r3).ctl 0).pc = (M.code r3).entry 0 := rfl
    rw [h1, hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r3_textOk r3_ne 0 (by rfl)
  have hinstr : (M.code r3).instr ((M.init r3).ctl 0).pc =
      some (.send 0 0 1 0 false none) := by
    rw [hpc0, hcode]
    have h0 := elaborateText_printTextOf_instr r3_textOk r3_ne (i := 0)
      (s := .send (.num 0) (.num 0) 1 0 false none)
      (by simp only [r3S, List.getElem?_cons_zero])
    simpa only [r3, elaborateStmt, elaborateOperand, List.length_nil, Option.map_none] using h0
  have hexec : Exec h (M.init r3).ref 0 (((M.init r3).ctl 0).atJoin (M.code r3))
      (h.dur (.send 0 0 1 0 false none)
        ((M.init r3).uarch (h.timingCell ((M.init r3).ref.dom 0)))
        (ctlView ((M.init r3).ctl 0) (.send 0 0 1 0 false none)))
      (M.init r3).wallTimeline (.send 0 0 1 0 false none)
      (some (.send 0 ⟨0, 1, 0⟩ 0 false none))
      ((((M.init r3).ctl 0).atJoin (M.code r3)).next) := by
    have h0 := Exec.send (hw := h) (s := (M.init r3).ref) (c := 0)
      (l := ((M.init r3).ctl 0).atJoin (M.code r3))
      (d := h.dur (.send 0 0 1 0 false none)
        ((M.init r3).uarch (h.timingCell ((M.init r3).ref.dom 0)))
        (ctlView ((M.init r3).ctl 0) (.send 0 0 1 0 false none)))
      (tl := (M.init r3).wallTimeline) 0 0 1 0 false none
    obtain ⟨-, hreg, -, -, hlab, hrel, -, -, hctlLab, -⟩ := init_atJoin_fields (M := M) (p := r3) 0
    simp only [hreg, hlab, hrel, hctlLab, Bool.false_and, ↓reduceIte, authMsg,
      joinLabel_zero_right, joinLabel_zero_left] at h0
    exact h0
  obtain ⟨v, hstep, -, -, -⟩ := act_from (M := M) (p := r3) (h := h)
    (u := M.init r3) (c := 0) (instr := .send 0 0 1 0 false none)
    (r := some (.send 0 ⟨0, 1, 0⟩ 0 false none))
    (l := (((M.init r3).ctl 0).atJoin (M.code r3)).next)
    (not_codeFinal_of rfl rfl (outside_zero_printNil r3_textOk r3_ne))
    (outside_zero_printNil r3_textOk r3_ne) rfl rfl hinstr hexec
  refine ⟨_, v, ReachesBy.cons _ hstep (ReachesBy.refl v), ?_⟩
  intro hg
  have h3 : NoDownFlow (M.start r3) (emitted CEv.emit _) := hg
  have h0 := h3 0 (.send 0 ⟨0, 1, 0⟩ 0 false none) (by rfl)
  exact (by decide : ¬ ((1 : Nat) &&& 0 = 1)) h0

/-- The body of the requirement refuter: require point `7`, never marked. -/
def r12S : List Stmt := [.require 7, .stop]

/-- The requirement refuter text. -/
def r12 : String := printTextOf [] r12S

theorem r12_ne : ([] : List DeclLine).length + r12S.length ≠ 0 := by
  simp only [r12S, List.length_cons, List.length_nil]; omega

theorem r12_textOk : ∀ s ∈ r12S, StmtTextOk s := by
  intro s hs
  simp only [r12S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_require
  · exact stmtTextOk_stop

theorem r12_wellFormed : WellFormedText r12 :=
  wellFormed_printNil r12_textOk r12_ne rfl (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r12S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;> cases h
    · rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- NV:228 index `12` (`Required`): point `7` was never marked. -/
theorem k3m1_nv228_j12 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r12 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 12 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  refine ⟨r12, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r12_wellFormed, rowsHold_printNil hE r12_textOk r12_ne hplat hblind hholds, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), ?_⟩
  have hcode : M.code r12 = elaborateText r12 :=
    code_eq_elaborate hE (devices_printNil r12_textOk r12_ne)
  have hpc0 : ((M.init r12).ctl 0).pc = 0 := by
    have h1 : ((M.init r12).ctl 0).pc = (M.code r12).entry 0 := rfl
    rw [h1, hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r12_textOk r12_ne 0 (by rfl)
  have hinstr : (M.code r12).instr ((M.init r12).ctl 0).pc =
      some (.require 7) := by
    rw [hpc0, hcode]
    have h0 := elaborateText_printTextOf_instr r12_textOk r12_ne (i := 0)
      (s := .require 7) (by simp only [r12S, List.getElem?_cons_zero])
    simpa only [r12, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hexec : Exec h (M.init r12).ref 0 (((M.init r12).ctl 0).atJoin (M.code r12))
      (h.dur (.require 7) ((M.init r12).uarch (h.timingCell ((M.init r12).ref.dom 0)))
        (ctlView ((M.init r12).ctl 0) (.require 7)))
      (M.init r12).wallTimeline (.require 7) (some (.require 0 7))
      ((((M.init r12).ctl 0).atJoin (M.code r12)).next) :=
    Exec.require 7
  obtain ⟨v, hstep, -, -, -⟩ := act_from (M := M) (p := r12) (h := h)
    (u := M.init r12) (c := 0) (instr := .require 7) (r := some (.require 0 7))
    (l := (((M.init r12).ctl 0).atJoin (M.code r12)).next)
    (not_codeFinal_of rfl rfl (outside_zero_printNil r12_textOk r12_ne))
    (outside_zero_printNil r12_textOk r12_ne) rfl rfl hinstr hexec
  refine ⟨_, v, ReachesBy.cons _ hstep (ReachesBy.refl v), ?_⟩
  intro hg
  have h12 : Required (M.start r12) (emitted CEv.emit _) := hg
  have h0 := h12.1 0 (.require 0 7) (by rfl)
  exact absurd h0 List.not_mem_nil

/-- The body of the switch refuter: switch to domain `1`, undeclared. -/
def r31S : List Stmt := [.switchDomain 1, .stop]

/-- The switch refuter text. -/
def r31 : String := printTextOf [] r31S

theorem r31_ne : ([] : List DeclLine).length + r31S.length ≠ 0 := by
  simp only [r31S, List.length_cons, List.length_nil]; omega

theorem r31_textOk : ∀ s ∈ r31S, StmtTextOk s := by
  intro s hs
  simp only [r31S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_switchDomain
  · exact stmtTextOk_stop

theorem r31_wellFormed : WellFormedText r31 :=
  wellFormed_printNil r31_textOk r31_ne rfl (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r31S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;> cases h
    · rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- NV:228 index `31` (`SwitchesDeclared`): no `switch` line declares `0` to `1`. -/
theorem k3m1_nv228_j31 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r31 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 31 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  refine ⟨r31, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r31_wellFormed, rowsHold_printNil hE r31_textOk r31_ne hplat hblind hholds, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), ?_⟩
  have hcode : M.code r31 = elaborateText r31 :=
    code_eq_elaborate hE (devices_printNil r31_textOk r31_ne)
  have hpc0 : ((M.init r31).ctl 0).pc = 0 := by
    have h1 : ((M.init r31).ctl 0).pc = (M.code r31).entry 0 := rfl
    rw [h1, hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r31_textOk r31_ne 0 (by rfl)
  have hinstr : (M.code r31).instr ((M.init r31).ctl 0).pc =
      some (.switchDomain 1) := by
    rw [hpc0, hcode]
    have h0 := elaborateText_printTextOf_instr r31_textOk r31_ne (i := 0)
      (s := .switchDomain 1) (by simp only [r31S, List.getElem?_cons_zero])
    simpa only [r31, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hexec : Exec h (M.init r31).ref 0 (((M.init r31).ctl 0).atJoin (M.code r31))
      (h.dur (.switchDomain 1)
        ((M.init r31).uarch (h.timingCell ((M.init r31).ref.dom 0)))
        (ctlView ((M.init r31).ctl 0) (.switchDomain 1)))
      (M.init r31).wallTimeline (.switchDomain 1) (some (.switchDomain 0 1))
      ((((M.init r31).ctl 0).atJoin (M.code r31)).cleared) :=
    Exec.switchDomain 1
  obtain ⟨v, hstep, -, -, -⟩ := act_from (M := M) (p := r31) (h := h)
    (u := M.init r31) (c := 0) (instr := .switchDomain 1)
    (r := some (.switchDomain 0 1))
    (l := (((M.init r31).ctl 0).atJoin (M.code r31)).cleared)
    (not_codeFinal_of rfl rfl (outside_zero_printNil r31_textOk r31_ne))
    (outside_zero_printNil r31_textOk r31_ne) rfl rfl hinstr hexec
  refine ⟨_, v, ReachesBy.cons _ hstep (ReachesBy.refl v), ?_⟩
  intro hg
  have h31 : SwitchesDeclared (M.decl r31) (M.start r31) (emitted CEv.emit _) := hg
  have h0 : (M.decl r31).switches ((M.start r31).dom 0) 1 = true :=
    h31 0 (.switchDomain 0 1) (by rfl)
  have hdom0 : (M.start r31).dom 0 = 0 := by
    have h1 : domainsOfText r31 0 = 0 := by
      show domainsOfText (printTextOf [] r31S) 0 = 0
      rw [domainsOfText_printTextOf (fun d hd => absurd hd List.not_mem_nil)
        r31_textOk r31_ne]
      rfl
    exact h1
  have hsw : (M.decl r31).switches 0 1 = false := by
    simp only [r31, CodeModel.decl,
      decl_switches_printTextOf (fun d hd => absurd hd List.not_mem_nil)
        r31_textOk r31_ne, List.any_nil, Bool.false_or,
      show decide ((0 : Nat) = 1) = false from rfl]
  rw [hdom0, hsw] at h0
  cases h0

end Gabbro.Core.Goal.M1.RefAB
