module

public import Core.Trusted.Proofs.K3.M1.Inout.ContinuesA
public import Core.Trusted.Proofs.K3.M1.Inout.SecureProbA
public import Core.Trusted.Proofs.K3.HardwareChoice

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Occurrences over machines A and B for `p_inout` (assignment K3-W2, the NV lines of
  this program over A and B): the ask, receive and send steps occur from the start,
  and the corresponding events occur in the B execution read from the same A trace
  (`k3m1_inout_execsAB`). The hardware witness is the `p0` witness, whose rows are
  also those of `p_inout`. The statements copy the literal forms of NV:483-490
  (`Goal/StatementNonVacuous.lean`): at NV:483 the step is `M.step p h s (some e') t`
  with `e' : CEv` and `e'.ctorIdx = e.ctorIdx` over `CEv` constructors; at NV:485 the
  emitted step `r' ∈ CEv.emit e` compares `Step` constructors; at NV:488 the B event
  `x.event i = some e'` compares `Ev` constructors.
-/

/-- Some hardware choice satisfies the selected rows of `p_inout`. -/
theorem rowsHold_inout_witness {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∃ h, M.rowsHold p_inout h := by
  obtain ⟨h0, hh0⟩ := p0_rowsHold_witness
  have hrows : M.rowsOf p_inout = [7, 3, 18] ++ m1Rows := by
    show rowsOfText p_inout = [7, 3, 18] ++ m1Rows
    rw [pInout_text.2.1]
  have hblind : h0.blindHost =
      ((S.osCatalogue (osOfText p_inout)).map fun c => c.io.blind).getD false := by
    have h0b := hh0.2.2
    rw [p0_selections.2.1] at h0b
    rw [pInout_text.2.2.1]
    exact h0b
  refine ⟨h0, ⟨fun i hi => ?_, hh0.2.1, hblind⟩⟩
  rw [hrows] at hi
  simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | hi
  · exact hh0.1 7 (by rw [p0_rowsOf]; exact List.mem_cons_self)
  · exact hh0.1 3 (by rw [p0_rowsOf]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  · exact hh0.1 18 (by rw [p0_rowsOf]; exact List.mem_cons_of_mem 7 (List.mem_cons_of_mem 3 List.mem_cons_self))
  · apply hh0.1 i
    rw [p0_rowsOf]
    simp only [m1Rows, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi ⊢
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-- An event read from an allowed step occurs in the read run. -/
theorem mem_readRun_inout {s : State} {rs : Run} (hallow : ∀ r ∈ rs, AllowedStepInout r)
    {ev : Ev} (h : ∃ r ∈ rs, AB.readStep s [] r = ev) : ev ∈ AB.readRun s [] rs := by
  induction rs generalizing s with
  | nil =>
    obtain ⟨r, hr, -⟩ := h
    cases hr
  | cons r rs ih =>
    have hrA : AllowedStepInout r := hallow r List.mem_cons_self
    have htail : ∀ st ∈ rs, AllowedStepInout st :=
      fun st hst => hallow st (List.mem_cons_of_mem _ hst)
    have hsplit : AB.readRun s [] (r :: rs) =
        [AB.readStep s [] r] ++ AB.readRun (r.apply s) [] rs :=
      readRun_append_allowed_inout htail
    rw [hsplit]
    obtain ⟨r', hr', hev⟩ := h
    simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hr' ⊢
    rcases hr' with rfl | hr'
    · exact Or.inl (Or.inl hev.symm)
    · refine Or.inr (ih htail ⟨r', hr', ?_⟩)
      rw [← readStep_eq_of_allowed_inout (hallow r' (List.mem_cons_of_mem _ hr')) s
        (r.apply s) [] []]
      exact hev

/-- NV:483 instance for `p_inout`, in the literal form of `StatementNonVacuous.lean:483`:
    the step event is `some e'` with `e' : CEv`, and `e'.ctorIdx` compares `CEv`
    constructors. An environment receive step occurs. -/
theorem k3m1_nv483_env {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_inout) :
    ∃ h, M.accepts p_inout ∧ M.rowsHold p_inout h ∧ ∃ s t e',
      Reaches (M.step p_inout h) (M.init p_inout) s ∧ M.step p_inout h s (some e') t ∧
      e'.ctorIdx = (CEv.env (.recv 0 ⟨0, 0, 7⟩)).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_inout_witness hE
  have F := inoutFacts_p_inout hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_inout).ctl 0).pc = pInoutD.length := F.entryEq 0
  obtain ⟨d, cell, w, v, hstep, hinv, -⟩ := ask_step_inout F hf hc (inoutInv_init F) hpc0
  obtain ⟨v2, hstep2, -, -⟩ :=
    recv_step_inout F hf hc hinv (m := ⟨0, 0, 7⟩) rfl (by show (7 : Nat) < 2 ^ 64; omega)
  exact ⟨h, hacc, hrows, v, v2, .env (.recv 0 ⟨0, 0, 7⟩),
    Reaches.cons _ hstep (Reaches.refl _), hstep2, by simp only [CEv.ctorIdx]⟩

/-- NV:483 instance for `p_inout`, in the literal form of `StatementNonVacuous.lean:483`:
    an ask step of `p_inout` is an `.act` event. -/
theorem k3m1_nv483_act_ask {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_inout) :
    ∃ h, M.accepts p_inout ∧ M.rowsHold p_inout h ∧ ∃ s t e',
      Reaches (M.step p_inout h) (M.init p_inout) s ∧ M.step p_inout h s (some e') t ∧
      e'.ctorIdx = (CEv.act 0 (some (.ask 0 0)) true 0 0 0 false).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_inout_witness hE
  have F := inoutFacts_p_inout hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_inout).ctl 0).pc = pInoutD.length := F.entryEq 0
  obtain ⟨d, cell, w, v, hstep, -, -⟩ :=
    ask_step_inout F hf hc (inoutInv_init F) hpc0
  exact ⟨h, hacc, hrows, M.init p_inout, v,
    .act 0 (some (.ask 0 0)) true d cell w false,
    Reaches.refl _, hstep, by simp only [CEv.ctorIdx]⟩

/-- NV:483 instance for `p_inout`, in the literal form of `StatementNonVacuous.lean:483`:
    a send step of `p_inout` is an `.act` event. -/
theorem k3m1_nv483_act_send {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_inout) :
    ∃ h, M.accepts p_inout ∧ M.rowsHold p_inout h ∧ ∃ s t e',
      Reaches (M.step p_inout h) (M.init p_inout) s ∧ M.step p_inout h s (some e') t ∧
      e'.ctorIdx = (CEv.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true 0 0 0 false).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_inout_witness hE
  have F := inoutFacts_p_inout hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_inout).ctl 0).pc = pInoutD.length := F.entryEq 0
  obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
    ask_step_inout F hf hc (inoutInv_init F) hpc0
  obtain ⟨v2, hstep2, hinv2, hpc2⟩ :=
    recv_step_inout F hf hc hinv1 (m := ⟨0, 0, 7⟩) rfl (by show (7 : Nat) < 2 ^ 64; omega)
  obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
    take_step_inout F hf hc hinv2 (by rw [hpc2]; exact hpc1)
  obtain ⟨d4, cell4, w4, v4, hstep4, hinv4, hpc4⟩ :=
    msgPayload_step_inout F hf hc hinv3 hpc3
  obtain ⟨vv, d5, cell5, w5, v5, hstep5, -, -, -⟩ :=
    send_step_inout F hf hc hinv4 hpc4
  exact ⟨h, hacc, hrows, v4, v5,
    .act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true d5 cell5 w5 false,
    Reaches.cons _ hstep1 (Reaches.cons _ hstep2 (Reaches.cons _ hstep3
      (Reaches.cons _ hstep4 (Reaches.refl _)))),
    hstep5, by simp only [CEv.ctorIdx]⟩

/-- NV:485 instance for `p_inout`: an ask step occurs. -/
theorem k3m1_nv485_ask {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_inout) :
    ∃ h, M.accepts p_inout ∧ M.rowsHold p_inout h ∧ ∃ s e t r',
      Reaches (M.step p_inout h) (M.init p_inout) s ∧ M.step p_inout h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.ask 0 0).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_inout_witness hE
  have F := inoutFacts_p_inout hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_inout).ctl 0).pc = pInoutD.length := F.entryEq 0
  obtain ⟨d, cell, w, v, hstep, -, -⟩ :=
    ask_step_inout F hf hc (inoutInv_init F) hpc0
  exact ⟨h, hacc, hrows, M.init p_inout,
    some (.act 0 (some (.ask 0 0)) true d cell w false), v, .ask 0 0,
    Reaches.refl _, hstep, List.mem_cons_self, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_inout`: a receive step occurs. -/
theorem k3m1_nv485_recv {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_inout) :
    ∃ h, M.accepts p_inout ∧ M.rowsHold p_inout h ∧ ∃ s e t r',
      Reaches (M.step p_inout h) (M.init p_inout) s ∧ M.step p_inout h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.recv 0 ⟨0, 0, 7⟩).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_inout_witness hE
  have F := inoutFacts_p_inout hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_inout).ctl 0).pc = pInoutD.length := F.entryEq 0
  obtain ⟨d, cell, w, v, hstep, hinv, -⟩ :=
    ask_step_inout F hf hc (inoutInv_init F) hpc0
  obtain ⟨v2, hstep2, -, -⟩ :=
    recv_step_inout F hf hc hinv (m := ⟨0, 0, 7⟩) rfl (by show (7 : Nat) < 2 ^ 64; omega)
  exact ⟨h, hacc, hrows, v, some (.env (.recv 0 ⟨0, 0, 7⟩)), v2,
    .recv 0 ⟨0, 0, 7⟩, Reaches.cons _ hstep (Reaches.refl _), hstep2,
    List.mem_cons_self, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_inout`: a send step occurs. -/
theorem k3m1_nv485_send {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_inout) :
    ∃ h, M.accepts p_inout ∧ M.rowsHold p_inout h ∧ ∃ s e t r',
      Reaches (M.step p_inout h) (M.init p_inout) s ∧ M.step p_inout h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.send 0 ⟨0, 0, 0⟩ 0 false none).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_inout_witness hE
  have F := inoutFacts_p_inout hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_inout).ctl 0).pc = pInoutD.length := F.entryEq 0
  obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
    ask_step_inout F hf hc (inoutInv_init F) hpc0
  obtain ⟨v2, hstep2, hinv2, hpc2⟩ :=
    recv_step_inout F hf hc hinv1 (m := ⟨0, 0, 7⟩) rfl (by show (7 : Nat) < 2 ^ 64; omega)
  obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
    take_step_inout F hf hc hinv2 (by rw [hpc2]; exact hpc1)
  obtain ⟨d4, cell4, w4, v4, hstep4, hinv4, hpc4⟩ :=
    msgPayload_step_inout F hf hc hinv3 hpc3
  obtain ⟨vv, d5, cell5, w5, v5, hstep5, -, -, -⟩ :=
    send_step_inout F hf hc hinv4 hpc4
  exact ⟨h, hacc, hrows, v4,
    some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true d5 cell5 w5 false), v5,
    .send 0 ⟨0, 0, vv⟩ 0 false none,
    Reaches.cons _ hstep1 (Reaches.cons _ hstep2 (Reaches.cons _ hstep3
      (Reaches.cons _ hstep4 (Reaches.refl _)))),
    hstep5, List.mem_cons_self, by simp only [Step.ctorIdx]⟩

/-- NV:488 instance for `p_inout`: an ask event occurs in B. -/
theorem k3m1_nv488_ask {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_inout) :
    ∃ h, M.accepts p_inout ∧ M.rowsHold p_inout h ∧ ∃ x i e',
      M.execsB p_inout h x ∧ x.event i = some e' ∧
      e'.ctorIdx = (Ev.ask 0 0).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_inout_witness hE
  have F := inoutFacts_p_inout hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_inout).ctl 0).pc = pInoutD.length := F.entryEq 0
  obtain ⟨d, cell, w, v, hstep, -, -⟩ :=
    ask_step_inout F hf hc (inoutInv_init F) hpc0
  have hr : ReachesBy (M.step p_inout h) (M.init p_inout)
      [some (.act 0 (some (.ask 0 0)) true d cell w false)] v :=
    ReachesBy.cons _ hstep (ReachesBy.refl _)
  have hxA : M.execsA p_inout h
      (Execution.ofList (AB.readRun (M.start p_inout) [] (emitted CEv.emit
        [some (.act 0 (some (.ask 0 0)) true d cell w false)])) (M.initDom p_inout)
        (durableOfText p_inout)) :=
    ⟨_, _, hr, rfl⟩
  have hxB := k3m1_inout_execsAB hE h hrows _ hxA
  obtain ⟨-, -, hallowed⟩ := a_class_inout F hf hc (inoutInv_init F) hr
  have hmem : Ev.ask 0 0 ∈ AB.readRun (M.start p_inout) []
      (emitted CEv.emit [some (.act 0 (some (.ask 0 0)) true d cell w false)]) := by
    apply mem_readRun_inout hallowed
    exact ⟨.ask 0 0, List.mem_cons_self, by simp only [AB.readStep, AB.toMessage]⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  exact ⟨h, hacc, hrows, _, i, .ask 0 0, hxB, hi, by simp only [Ev.ctorIdx]⟩

/-- NV:488 instance for `p_inout`: a receive event occurs in B. -/
theorem k3m1_nv488_recv {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_inout) :
    ∃ h, M.accepts p_inout ∧ M.rowsHold p_inout h ∧ ∃ x i e',
      M.execsB p_inout h x ∧ x.event i = some e' ∧
      e'.ctorIdx = (Ev.recv 0 ⟨0, 0, 7⟩).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_inout_witness hE
  have F := inoutFacts_p_inout hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_inout).ctl 0).pc = pInoutD.length := F.entryEq 0
  obtain ⟨d, cell, w, v, hstep, hinv, -⟩ :=
    ask_step_inout F hf hc (inoutInv_init F) hpc0
  obtain ⟨v2, hstep2, -, -⟩ :=
    recv_step_inout F hf hc hinv (m := ⟨0, 0, 7⟩) rfl (by show (7 : Nat) < 2 ^ 64; omega)
  have hr : ReachesBy (M.step p_inout h) (M.init p_inout)
      [some (.act 0 (some (.ask 0 0)) true d cell w false),
        some (.env (.recv 0 ⟨0, 0, 7⟩))] v2 :=
    ReachesBy.cons _ hstep (ReachesBy.cons _ hstep2 (ReachesBy.refl _))
  have hxA : M.execsA p_inout h
      (Execution.ofList (AB.readRun (M.start p_inout) [] (emitted CEv.emit
        [some (.act 0 (some (.ask 0 0)) true d cell w false),
          some (.env (.recv 0 ⟨0, 0, 7⟩))])) (M.initDom p_inout)
        (durableOfText p_inout)) :=
    ⟨_, _, hr, rfl⟩
  have hxB := k3m1_inout_execsAB hE h hrows _ hxA
  obtain ⟨-, -, hallowed⟩ := a_class_inout F hf hc (inoutInv_init F) hr
  have hmem : Ev.recv 0 ⟨0, 0, 7⟩ ∈ AB.readRun (M.start p_inout) []
      (emitted CEv.emit [some (.act 0 (some (.ask 0 0)) true d cell w false),
        some (.env (.recv 0 ⟨0, 0, 7⟩))]) := by
    apply mem_readRun_inout hallowed
    exact ⟨.recv 0 ⟨0, 0, 7⟩, List.mem_append_right _ List.mem_cons_self, by
      simp only [AB.readStep, AB.toMessage]⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  exact ⟨h, hacc, hrows, _, i, .recv 0 ⟨0, 0, 7⟩, hxB, hi, by simp only [Ev.ctorIdx]⟩

/-- NV:488 instance for `p_inout`: a send event occurs in B. -/
theorem k3m1_nv488_send {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_inout) :
    ∃ h, M.accepts p_inout ∧ M.rowsHold p_inout h ∧ ∃ x i e',
      M.execsB p_inout h x ∧ x.event i = some e' ∧
      e'.ctorIdx = (Ev.send 0 ⟨0, 0, 0⟩ 0 false none).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_inout_witness hE
  have F := inoutFacts_p_inout hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_inout).ctl 0).pc = pInoutD.length := F.entryEq 0
  obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
    ask_step_inout F hf hc (inoutInv_init F) hpc0
  obtain ⟨v2, hstep2, hinv2, hpc2⟩ :=
    recv_step_inout F hf hc hinv1 (m := ⟨0, 0, 7⟩) rfl (by show (7 : Nat) < 2 ^ 64; omega)
  obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
    take_step_inout F hf hc hinv2 (by rw [hpc2]; exact hpc1)
  obtain ⟨d4, cell4, w4, v4, hstep4, hinv4, hpc4⟩ :=
    msgPayload_step_inout F hf hc hinv3 hpc3
  obtain ⟨vv, d5, cell5, w5, v5, hstep5, -, -, -⟩ :=
    send_step_inout F hf hc hinv4 hpc4
  have hr : ReachesBy (M.step p_inout h) (M.init p_inout)
      [some (.act 0 (some (.ask 0 0)) true d1 cell1 w1 false),
        some (.env (.recv 0 ⟨0, 0, 7⟩)),
        some (.act 0 none false d3 cell3 w3 true),
        some (.act 0 none false d4 cell4 w4 false),
        some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true d5 cell5 w5 false)] v5 :=
    ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2 (ReachesBy.cons _ hstep3
      (ReachesBy.cons _ hstep4 (ReachesBy.cons _ hstep5 (ReachesBy.refl _)))))
  have hxA : M.execsA p_inout h
      (Execution.ofList (AB.readRun (M.start p_inout) [] (emitted CEv.emit
        [some (.act 0 (some (.ask 0 0)) true d1 cell1 w1 false),
          some (.env (.recv 0 ⟨0, 0, 7⟩)),
          some (.act 0 none false d3 cell3 w3 true),
          some (.act 0 none false d4 cell4 w4 false),
          some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true d5 cell5 w5 false)]))
        (M.initDom p_inout) (durableOfText p_inout)) :=
    ⟨_, _, hr, rfl⟩
  have hxB := k3m1_inout_execsAB hE h hrows _ hxA
  obtain ⟨-, -, hallowed⟩ := a_class_inout F hf hc (inoutInv_init F) hr
  have hmem : Ev.send 0 ⟨0, 0, vv⟩ 0 false none ∈ AB.readRun (M.start p_inout) []
      (emitted CEv.emit
        [some (.act 0 (some (.ask 0 0)) true d1 cell1 w1 false),
          some (.env (.recv 0 ⟨0, 0, 7⟩)),
          some (.act 0 none false d3 cell3 w3 true),
          some (.act 0 none false d4 cell4 w4 false),
          some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true d5 cell5 w5 false)]) := by
    apply mem_readRun_inout hallowed
    refine ⟨.send 0 ⟨0, 0, vv⟩ 0 false none, ?_, ?_⟩
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ List.mem_cons_self)))
    · simp only [AB.readStep, AB.toMessage, authMsg, Option.bind]
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  exact ⟨h, hacc, hrows, _, i, .send 0 ⟨0, 0, vv⟩ 0 false none, hxB, hi, by simp only [Ev.ctorIdx]⟩

end Gabbro.Core.Goal.M1.Inout
