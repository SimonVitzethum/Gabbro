module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.ListsA3

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The ask-twice refuters over machine A (NV:228 indices 8 and 22): asking question
  `0` twice with no answer in between breaks answer provenance and ask-once alike.
  The two-step run is factored out: the second `ask` stands at emitted index `3`
  over a state that has asked once and received nothing.
-/

/-- The body of the ask-twice refuter: ask question `0` twice. -/
def r8S : List Stmt := [.ask (.num 0), .ask (.num 0), .stop]

/-- The ask-twice refuter text. -/
def r8 : String := printTextOf [] r8S

theorem r8_ne : ([] : List DeclLine).length + r8S.length ≠ 0 := by
  simp only [r8S, List.length_cons, List.length_nil]; omega

theorem r8_textOk : ∀ s ∈ r8S, StmtTextOk s := by
  intro s hs
  have h1 : s = .ask (.num 0) ∨ s = .ask (.num 0) ∨ s = .stop := by
    have h2 := List.mem_cons.mp hs
    rcases h2 with h | h
    · exact Or.inl h
    · have h3 := List.mem_cons.mp h
      rcases h3 with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (List.mem_singleton.mp h))
  rcases h1 with h | h | h <;> subst h <;>
    first | exact stmtTextOk_ask | exact stmtTextOk_stop

theorem r8_wellFormed : WellFormedText r8 :=
  wellFormed_printNil r8_textOk r8_ne rfl (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    have h1 : s = .ask (.num 0) ∨ s = .ask (.num 0) ∨ s = .stop := by
      have h2 := List.mem_cons.mp hs
      rcases h2 with h | h
      · exact Or.inl h
      · have h3 := List.mem_cons.mp h
        rcases h3 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (List.mem_singleton.mp h))
    rcases h1 with h | h | h <;> subst h <;> rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- The two `ask` steps from the start state of the ask-twice refuter text. -/
theorem r8_run {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw} :
    ∃ d1 cell1 w1 vis2 d2 cell2 w2 rd2 u,
      ReachesBy (M.step r8 h) (M.init r8)
        [some (.act 0 (some (.ask 0 0))
            (visibleTo (M.init r8).ref (some (.ask 0 0))) d1 cell1 w1
            (Instr.ask 0).readsArrival),
          some (.act 0 (some (.ask 0 0)) vis2 d2 cell2 w2 rd2)] u ∧
      ((M.start r8).after [.ask 0 0, .tick 0 d1 (Instr.ask 0).readsArrival,
        .touch 0 cell1 w1]).askedBy = [(0, 0)] ∧
      ((M.start r8).after [.ask 0 0, .tick 0 d1 (Instr.ask 0).readsArrival,
        .touch 0 cell1 w1]).received = [] := by
  have hcode : M.code r8 = elaborateText r8 :=
    code_eq_elaborate hE (devices_printNil r8_textOk r8_ne)
  have hpc0 : ((M.init r8).ctl 0).pc = 0 := by
    have h1 : ((M.init r8).ctl 0).pc = (M.code r8).entry 0 := rfl
    rw [h1, hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r8_textOk r8_ne 0 (by rfl)
  have hinstr0 : (M.code r8).instr ((M.init r8).ctl 0).pc = some (.ask 0) := by
    rw [hpc0, hcode]
    have h0 := elaborateText_printTextOf_instr r8_textOk r8_ne (i := 0)
      (s := .ask (.num 0)) (by simp only [r8S, List.getElem?_cons_zero])
    simpa only [r8, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hexec0 : Exec h (M.init r8).ref 0 (((M.init r8).ctl 0).atJoin (M.code r8))
      (h.dur (.ask 0) ((M.init r8).uarch (h.timingCell ((M.init r8).ref.dom 0)))
        (ctlView ((M.init r8).ctl 0) (.ask 0)))
      (M.init r8).wallTimeline (.ask 0) (some (.ask 0 0))
      ((((M.init r8).ctl 0).atJoin (M.code r8)).next) := by
    have h0 : Exec h (M.init r8).ref 0 (((M.init r8).ctl 0).atJoin (M.code r8))
        (h.dur (.ask 0) ((M.init r8).uarch (h.timingCell ((M.init r8).ref.dom 0)))
          (ctlView ((M.init r8).ctl 0) (.ask 0)))
        (M.init r8).wallTimeline (.ask 0)
        (some (.ask 0 ((((M.init r8).ctl 0).atJoin (M.code r8)).reg 0)))
        ((((M.init r8).ctl 0).atJoin (M.code r8)).next) := Exec.ask 0
    rw [(init_atJoin_fields (M := M) (p := r8) 0).2.1] at h0
    exact h0
  obtain ⟨v1, hstep1, hvctl1, -, href1⟩ := act_from (M := M) (p := r8) (h := h)
    (u := M.init r8) (c := 0) (instr := .ask 0) (r := some (.ask 0 0))
    (l := (((M.init r8).ctl 0).atJoin (M.code r8)).next)
    (not_codeFinal_of rfl rfl (outside_zero_printNil r8_textOk r8_ne))
    (outside_zero_printNil r8_textOk r8_ne) rfl rfl hinstr0 hexec0
  have hpc1 : (v1.ctl 0).pc = 1 := by
    rw [hvctl1]
    show (((M.init r8).ctl 0).atJoin (M.code r8)).pc + 1 = 1
    rw [(init_atJoin_fields (M := M) (p := r8) 0).1]
    exact congrArg (· + 1) hpc0
  have hctl1 : (v1.ctl 0).ctl = [] := by
    rw [hvctl1]
    exact (init_atJoin_fields (M := M) (p := r8) 0).2.2.2.2.2.2.2.2.2
  have hreg1 : ((v1.ctl 0).atJoin (M.code r8)).reg 0 = 0 := by
    have h1 := (ctl_atJoin_fields hctl1 (M.code r8)).2.1 0
    rw [hvctl1] at h1 ⊢
    exact h1.trans (init_atJoin_fields (M := M) (p := r8) 0).2.1
  have hinstr1 : (M.code r8).instr (v1.ctl 0).pc = some (.ask 0) := by
    rw [hpc1, hcode]
    have h0 := elaborateText_printTextOf_instr r8_textOk r8_ne (i := 1)
      (s := .ask (.num 0))
      (by simp only [r8S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r8, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hexec1 : Exec h v1.ref 0 ((v1.ctl 0).atJoin (M.code r8))
      (h.dur (.ask 0) (v1.uarch (h.timingCell (v1.ref.dom 0)))
        (ctlView (v1.ctl 0) (.ask 0)))
      v1.wallTimeline (.ask 0) (some (.ask 0 0))
      (((v1.ctl 0).atJoin (M.code r8)).next) := by
    have h0 : Exec h v1.ref 0 ((v1.ctl 0).atJoin (M.code r8))
        (h.dur (.ask 0) (v1.uarch (h.timingCell (v1.ref.dom 0)))
          (ctlView (v1.ctl 0) (.ask 0)))
        v1.wallTimeline (.ask 0)
        (some (.ask 0 (((v1.ctl 0).atJoin (M.code r8)).reg 0)))
        (((v1.ctl 0).atJoin (M.code r8)).next) := Exec.ask 0
    rw [hreg1] at h0
    exact h0
  have hstart1 : v1.ref.started 0 = true := by
    rw [href1]
    show (Step.apply (Step.apply (M.init r8).ref (.ask 0 0))
      (.tick 0 _ _)).started 0 = true
    rw [(apply_tick_fields _ 0 _ _).2.2.1]
    rfl
  have hend1 : v1.ref.ended 0 = false := by
    rw [href1]
    show (Step.apply (Step.apply (M.init r8).ref (.ask 0 0))
      (.tick 0 _ _)).ended 0 = false
    rw [(apply_tick_fields _ 0 _ _).2.2.2.1]
    rfl
  obtain ⟨v2, hstep2, -, -, -⟩ := act_from (M := M) (p := r8) (h := h)
    (u := v1) (c := 0) (instr := .ask 0) (r := some (.ask 0 0))
    (l := ((v1.ctl 0).atJoin (M.code r8)).next)
    (not_codeFinal_of hstart1 hend1 (outside_zero_printNil r8_textOk r8_ne))
    (outside_zero_printNil r8_textOk r8_ne) hstart1 hend1 hinstr1 hexec1
  have hasked : ((M.start r8).after [.ask 0 0,
      .tick 0 (h.dur (.ask 0) ((M.init r8).uarch (h.timingCell ((M.init r8).ref.dom 0)))
        (ctlView ((M.init r8).ctl 0) (.ask 0))) (Instr.ask 0).readsArrival,
      .touch 0 (h.timingCell ((M.init r8).ref.dom 0))
        (h.touch ((M.init r8).uarch (h.timingCell ((M.init r8).ref.dom 0))) (.ask 0)
          (touchOf ((M.init r8).ctl 0) ((((M.init r8).ctl 0).atJoin (M.code r8)).next)
            (.ask 0)))]).askedBy = [(0, 0)] := by
    show (((M.start r8).after [.ask 0 0]).after
      [.tick 0 (h.dur (.ask 0) ((M.init r8).uarch (h.timingCell ((M.init r8).ref.dom 0)))
          (ctlView ((M.init r8).ctl 0) (.ask 0))) (Instr.ask 0).readsArrival,
        .touch 0 (h.timingCell ((M.init r8).ref.dom 0))
          (h.touch ((M.init r8).uarch (h.timingCell ((M.init r8).ref.dom 0))) (.ask 0)
            (touchOf ((M.init r8).ctl 0) ((((M.init r8).ctl 0).atJoin (M.code r8)).next)
              (.ask 0)))]).askedBy = [(0, 0)]
    rw [after_tick_touch,
      (apply_tick_fields _ 0 _ _).2.2.2.2.2.2.2.1,
      show (M.start r8).after [.ask 0 0] = Step.apply (M.start r8) (.ask 0 0) from rfl,
      (apply_ask_fields (M.start r8) 0 0).1]
    rfl
  have hrecv : ((M.start r8).after [.ask 0 0,
      .tick 0 (h.dur (.ask 0) ((M.init r8).uarch (h.timingCell ((M.init r8).ref.dom 0)))
        (ctlView ((M.init r8).ctl 0) (.ask 0))) (Instr.ask 0).readsArrival,
      .touch 0 (h.timingCell ((M.init r8).ref.dom 0))
        (h.touch ((M.init r8).uarch (h.timingCell ((M.init r8).ref.dom 0))) (.ask 0)
          (touchOf ((M.init r8).ctl 0) ((((M.init r8).ctl 0).atJoin (M.code r8)).next)
            (.ask 0)))]).received = [] := by
    show (((M.start r8).after [.ask 0 0]).after
      [.tick 0 (h.dur (.ask 0) ((M.init r8).uarch (h.timingCell ((M.init r8).ref.dom 0)))
          (ctlView ((M.init r8).ctl 0) (.ask 0))) (Instr.ask 0).readsArrival,
        .touch 0 (h.timingCell ((M.init r8).ref.dom 0))
          (h.touch ((M.init r8).uarch (h.timingCell ((M.init r8).ref.dom 0))) (.ask 0)
            (touchOf ((M.init r8).ctl 0) ((((M.init r8).ctl 0).atJoin (M.code r8)).next)
              (.ask 0)))]).received = []
    rw [after_tick_touch,
      (apply_tick_fields _ 0 _ _).2.2.2.2.2.2.2.2.1,
      show (M.start r8).after [.ask 0 0] = Step.apply (M.start r8) (.ask 0 0) from rfl]
    rfl
  exact ⟨_, _, _, _, _, _, _, _, v2,
    ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2 (ReachesBy.refl v2)),
    hasked, hrecv⟩

/-- NV:228 index `8` (`AskProvenance`): the second ask still has the first
    unanswered. -/
theorem k3m1_nv228_j8 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r8 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 8 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  refine ⟨r8, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r8_wellFormed, rowsHold_printNil hE r8_textOk r8_ne hplat hblind hholds, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), ?_⟩
  obtain ⟨d1, cell1, w1, vis2, d2, cell2, w2, rd2, u, hreach, hasked, hrecv⟩ :=
    r8_run hE (h := h)
  refine ⟨_, u, hreach, ?_⟩
  intro hg
  have h8 : AskProvenance (M.start r8) (emitted CEv.emit _) := hg
  have h0 : ((M.start r8).after [.ask 0 0, .tick 0 d1 (Instr.ask 0).readsArrival,
        .touch 0 cell1 w1]).askedBy.count (0, 0) ≤
      ((M.start r8).after [.ask 0 0, .tick 0 d1 (Instr.ask 0).readsArrival,
        .touch 0 cell1 w1]).received.countP (fun p => p.1 == 0 && p.2.qid == 0) :=
    h8 3 (.ask 0 0) (by rfl)
  rw [hasked, hrecv] at h0
  exact absurd h0 (show ¬ ((1 : Nat) ≤ 0) from by omega)

/-- NV:228 index `22` (`AskOnceRun`): the second ask still has the first
    unanswered. -/
theorem k3m1_nv228_j22 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r8 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 22 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  refine ⟨r8, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r8_wellFormed, rowsHold_printNil hE r8_textOk r8_ne hplat hblind hholds, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), ?_⟩
  obtain ⟨d1, cell1, w1, vis2, d2, cell2, w2, rd2, u, hreach, hasked, hrecv⟩ :=
    r8_run hE (h := h)
  refine ⟨_, u, hreach, ?_⟩
  intro hg
  have h22 : AskOnceRun (M.start r8) (emitted CEv.emit _) := hg
  have h0 : ((M.start r8).after [.ask 0 0, .tick 0 d1 (Instr.ask 0).readsArrival,
        .touch 0 cell1 w1]).askedBy.count (0, 0) ≤
      ((M.start r8).after [.ask 0 0, .tick 0 d1 (Instr.ask 0).readsArrival,
        .touch 0 cell1 w1]).received.countP (fun p => p.1 == 0 && p.2.qid == 0) :=
    h22 3 (.ask 0 0) (by rfl)
  rw [hasked, hrecv] at h0
  exact absurd h0 (show ¬ ((1 : Nat) ≤ 0) from by omega)

end Gabbro.Core.Goal.M1.RefAB
