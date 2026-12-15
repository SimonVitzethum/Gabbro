module

public import Core.Trusted.Proofs.K3.M1.Inout2.MemProgressA
public import Core.Trusted.Proofs.K3.HardwareChoice

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Occurrences over machines A and B for `p_mem` (assignment K3-W2b): the alloc,
  store and load steps occur from the start, and the corresponding events occur
  in the B execution read from the same A trace (`k3m1_mem_execsAB`). The
  hardware witness is the `p0` witness, whose rows are also those of `p_mem`.
  The statements copy the literal forms of NV:483-490
  (`Goal/StatementNonVacuous.lean`).
-/

/-- The selected rows of `p_mem` are `7` and `3`. -/
theorem rowsOf_mem {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_mem = [7, 3] := by
  have F := memFacts_p_mem hE
  have hno : ¬ ((∃ pc r k d pu, (M.code p_mem).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p_mem).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p_mem).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p_mem).instr pc =
        some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p_mem).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hi⟩ | ⟨pc, k, n, pu, al, hi⟩ | ⟨pc, k, d, pu, hi⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hi⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hi⟩) <;>
      rcases F.instrCases pc _ hi with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ |
        ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
  have hnoct : ¬ ∃ pc r a b, (M.code p_mem).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hi⟩
    rcases F.instrCases pc _ hi with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ |
      ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
  have hblind : ((S.osCatalogue (osOfText p_mem)).map
      fun c => c.io.blind).getD false = false := by
    rw [pMem_text.2.2.1]
    rfl
  simp only [CodeModel.rowsOf, pMem_text.2.1, hno, hnoct, hblind, F.faultsF,
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
  rfl

/-- Some hardware choice satisfies the selected rows of `p_mem`. -/
theorem rowsHold_mem_witness {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∃ h, M.rowsHold p_mem h := by
  obtain ⟨h0, hh0⟩ := p0_rowsHold_witness
  have hrows : M.rowsOf p_mem = [7, 3] := rowsOf_mem hE
  have hblind : h0.blindHost =
      ((S.osCatalogue (osOfText p_mem)).map fun c => c.io.blind).getD false := by
    have h0b := hh0.2.2
    rw [p0_selections.2.1] at h0b
    rw [pMem_text.2.2.1]
    exact h0b
  refine ⟨h0, ⟨fun i hi => ?_, hh0.2.1, hblind⟩⟩
  rw [hrows] at hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact hh0.1 7 (by rw [p0_rowsOf]; exact List.mem_cons_self)
  · exact hh0.1 3 (by rw [p0_rowsOf]; exact List.mem_cons_of_mem _ List.mem_cons_self)

/-- Reading an allowed step does not depend on the state or on the events read
    so far. -/
theorem readStep_eq_of_allowed_mem {r : Step} (hr : AllowedStepMem r)
    (σ σ' : State) (evs evs' : List Ev) :
    AB.readStep σ evs r = AB.readStep σ' evs' r := by
  rcases hr with ⟨b, d, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
    ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> rfl

/-- Reading a run after events already read appends those events. -/
theorem readRun_append_allowed_mem {σ : State} {acc : List Ev} {rs : List Step}
    (hallow : ∀ st ∈ rs, AllowedStepMem st) :
    AB.readRun σ acc rs = acc ++ AB.readRun σ [] rs := by
  induction rs generalizing σ acc with
  | nil =>
    simp only [AB.readRun, List.append_nil]
  | cons r rs ih =>
    have hr : AllowedStepMem r := hallow r List.mem_cons_self
    have htail : ∀ st ∈ rs, AllowedStepMem st :=
      fun st hst => hallow st (List.mem_cons_of_mem _ hst)
    calc AB.readRun σ acc (r :: rs) =
          AB.readRun (r.apply σ) (acc ++ [AB.readStep σ acc r]) rs := rfl
      _ = (acc ++ [AB.readStep σ acc r]) ++ AB.readRun (r.apply σ) [] rs := ih htail
      _ = acc ++ ([AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs) := by
          rw [readStep_eq_of_allowed_mem hr σ σ acc [], List.append_assoc]
      _ = acc ++ AB.readRun σ [] (r :: rs) := by
          simp only [AB.readRun, List.nil_append]
          rw [show AB.readRun (r.apply σ) [AB.readStep σ [] r] rs =
            [AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs from ih htail]

/-- An event read from an allowed step occurs in the read run. -/
theorem mem_readRun_mem {s : State} {rs : Run} (hallow : ∀ r ∈ rs, AllowedStepMem r)
    {ev : Ev} (h : ∃ r ∈ rs, AB.readStep s [] r = ev) : ev ∈ AB.readRun s [] rs := by
  induction rs generalizing s with
  | nil =>
    obtain ⟨r, hr, -⟩ := h
    cases hr
  | cons r rs ih =>
    have htail : ∀ st ∈ rs, AllowedStepMem st :=
      fun st hst => hallow st (List.mem_cons_of_mem _ hst)
    have hsplit : AB.readRun s [] (r :: rs) =
        [AB.readStep s [] r] ++ AB.readRun (r.apply s) [] rs :=
      readRun_append_allowed_mem htail
    rw [hsplit]
    obtain ⟨r', hr', hev⟩ := h
    simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hr' ⊢
    rcases hr' with rfl | hr'
    · exact Or.inl (Or.inl hev.symm)
    · refine Or.inr (ih htail ⟨r', hr', ?_⟩)
      rw [← readStep_eq_of_allowed_mem (hallow r' (List.mem_cons_of_mem _ hr')) s
        (r.apply s) [] []]
      exact hev

/-- NV:483 instance for `p_mem`: an allocation step is an `.act` event. -/
theorem k3m1_nv483_act_alloc {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_mem) :
    ∃ h, M.accepts p_mem ∧ M.rowsHold p_mem h ∧ ∃ s t e',
      Reaches (M.step p_mem h) (M.init p_mem) s ∧ M.step p_mem h s (some e') t ∧
      e'.ctorIdx = (CEv.act 0 (some (.alloc 0 0 512 0 .data 0 0
        (fun _ => some (0, 1)) false)) true 0 0 0 false).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_mem_witness hE
  have F := memFacts_p_mem hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_mem).ctl 0).pc = 0 := F.entryEq 0
  obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
    const0_step_mem F hf hc (memInv_init F) hpc0
  obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2⟩ :=
    alloc_step_mem F hf hc hinv1 hpc1
  exact ⟨h, hacc, hrows, v1, v2,
    .act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false))
      (visibleTo v1.ref (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false)))
      d2 cell2 w2 false,
    Reaches.cons _ hstep1 (Reaches.refl _), hstep2, by simp only [CEv.ctorIdx]⟩

/-- NV:483 instance for `p_mem`: a store step is an `.act` event. -/
theorem k3m1_nv483_act_store {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_mem) :
    ∃ h, M.accepts p_mem ∧ M.rowsHold p_mem h ∧ ∃ s t e',
      Reaches (M.step p_mem h) (M.init p_mem) s ∧ M.step p_mem h s (some e') t ∧
      e'.ctorIdx = (CEv.act 0 (some (.access ⟨0, 0, true⟩
        ⟨0, .write, 0, .sc, 0, none, 1, 0, 0⟩ none 0)) true 0 0 0 false).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_mem_witness hE
  have F := memFacts_p_mem hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_mem).ctl 0).pc = 0 := F.entryEq 0
  obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
    const0_step_mem F hf hc (memInv_init F) hpc0
  obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2⟩ :=
    alloc_step_mem F hf hc hinv1 hpc1
  obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
    const2_step_mem F hf hc hinv2 hpc2
  obtain ⟨d4, cell4, w4, v4, hstep4, hinv4, hpc4⟩ :=
    const4_step_mem F hf hc hinv3 hpc3
  obtain ⟨hh5, ea5, au5, dd5, cell5, w5, v5, hstep5, hinv5, hpc5⟩ :=
    store_step_mem F hf hc hinv4 hpc4
  exact ⟨h, hacc, hrows, v4, v5,
    .act 0 (some (.access 0 hh5 ea5 au5 dd5))
      (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false,
    Reaches.cons _ hstep1 (Reaches.cons _ hstep2 (Reaches.cons _ hstep3
      (Reaches.cons _ hstep4 (Reaches.refl _)))),
    hstep5, by simp only [CEv.ctorIdx]⟩

/-- NV:485 instance for `p_mem`: an allocation step occurs. -/
theorem k3m1_nv485_alloc {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_mem) :
    ∃ h, M.accepts p_mem ∧ M.rowsHold p_mem h ∧ ∃ s e t r',
      Reaches (M.step p_mem h) (M.init p_mem) s ∧ M.step p_mem h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx =
        (Step.alloc 0 0 512 0 .data 0 0 (fun _ => some (0, 1)) false).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_mem_witness hE
  have F := memFacts_p_mem hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_mem).ctl 0).pc = 0 := F.entryEq 0
  obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
    const0_step_mem F hf hc (memInv_init F) hpc0
  obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2⟩ :=
    alloc_step_mem F hf hc hinv1 hpc1
  exact ⟨h, hacc, hrows, v1,
    some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false))
      (visibleTo v1.ref (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false)))
      d2 cell2 w2 false), v2,
    .alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false,
    Reaches.cons _ hstep1 (Reaches.refl _), hstep2, List.mem_cons_self,
    by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_mem`: a store step occurs. -/
theorem k3m1_nv485_store {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_mem) :
    ∃ h, M.accepts p_mem ∧ M.rowsHold p_mem h ∧ ∃ s e t r',
      Reaches (M.step p_mem h) (M.init p_mem) s ∧ M.step p_mem h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx =
        (Step.access 0 ⟨0, 0, true⟩ ⟨0, .write, 0, .sc, 0, none, 1, 0, 0⟩ none 0).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_mem_witness hE
  have F := memFacts_p_mem hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_mem).ctl 0).pc = 0 := F.entryEq 0
  obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
    const0_step_mem F hf hc (memInv_init F) hpc0
  obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2⟩ :=
    alloc_step_mem F hf hc hinv1 hpc1
  obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
    const2_step_mem F hf hc hinv2 hpc2
  obtain ⟨d4, cell4, w4, v4, hstep4, hinv4, hpc4⟩ :=
    const4_step_mem F hf hc hinv3 hpc3
  obtain ⟨hh5, ea5, au5, dd5, cell5, w5, v5, hstep5, hinv5, hpc5⟩ :=
    store_step_mem F hf hc hinv4 hpc4
  exact ⟨h, hacc, hrows, v4,
    some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
      (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false), v5,
    .access 0 hh5 ea5 au5 dd5,
    Reaches.cons _ hstep1 (Reaches.cons _ hstep2 (Reaches.cons _ hstep3
      (Reaches.cons _ hstep4 (Reaches.refl _)))),
    hstep5, List.mem_cons_self, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_mem`: a load step occurs. -/
theorem k3m1_nv485_load {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_mem) :
    ∃ h, M.accepts p_mem ∧ M.rowsHold p_mem h ∧ ∃ s e t r',
      Reaches (M.step p_mem h) (M.init p_mem) s ∧ M.step p_mem h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx =
        (Step.access 0 ⟨0, 0, true⟩ ⟨0, .read, 0, .sc, 0, none, 1, 0, 0⟩ none 0).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_mem_witness hE
  have F := memFacts_p_mem hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_mem).ctl 0).pc = 0 := F.entryEq 0
  obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
    const0_step_mem F hf hc (memInv_init F) hpc0
  obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2⟩ :=
    alloc_step_mem F hf hc hinv1 hpc1
  obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
    const2_step_mem F hf hc hinv2 hpc2
  obtain ⟨d4, cell4, w4, v4, hstep4, hinv4, hpc4⟩ :=
    const4_step_mem F hf hc hinv3 hpc3
  obtain ⟨hh5, ea5, au5, dd5, cell5, w5, v5, hstep5, hinv5, hpc5⟩ :=
    store_step_mem F hf hc hinv4 hpc4
  obtain ⟨hh6, ea6, au6, dd6, cell6, w6, v6, hstep6, hinv6, hpc6⟩ :=
    load_step_mem F hf hc hinv5 hpc5
  exact ⟨h, hacc, hrows, v5,
    some (.act 0 (some (.access 0 hh6 ea6 au6 dd6))
      (visibleTo v5.ref (some (.access 0 hh6 ea6 au6 dd6))) dd6 cell6 w6 false), v6,
    .access 0 hh6 ea6 au6 dd6,
    Reaches.cons _ hstep1 (Reaches.cons _ hstep2 (Reaches.cons _ hstep3
      (Reaches.cons _ hstep4 (Reaches.cons _ hstep5 (Reaches.refl _))))),
    hstep6, List.mem_cons_self, by simp only [Step.ctorIdx]⟩

/-- NV:488 instance for `p_mem`: an allocation event occurs in B. -/
theorem k3m1_nv488_alloc {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_mem) :
    ∃ h, M.accepts p_mem ∧ M.rowsHold p_mem h ∧ ∃ x i e',
      M.execsB p_mem h x ∧ x.event i = some e' ∧
      e'.ctorIdx = (Ev.alloc 0 0 512 0 0 .data 0 0 (fun _ => some (0, 1)) false).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_mem_witness hE
  have F := memFacts_p_mem hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_mem).ctl 0).pc = 0 := F.entryEq 0
  obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
    const0_step_mem F hf hc (memInv_init F) hpc0
  obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2⟩ :=
    alloc_step_mem F hf hc hinv1 hpc1
  have hr : ReachesBy (M.step p_mem h) (M.init p_mem)
      [some (.act 0 none false d1 cell1 w1 false),
        some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false))
          (visibleTo v1.ref (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false)))
          d2 cell2 w2 false)] v2 :=
    ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2 (ReachesBy.refl _))
  have hxA : M.execsA p_mem h
      (Execution.ofList (AB.readRun (M.start p_mem) [] (emitted CEv.emit
        [some (.act 0 none false d1 cell1 w1 false),
          some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false))
            (visibleTo v1.ref
              (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false)))
            d2 cell2 w2 false)])) (M.initDom p_mem) (durableOfText p_mem)) :=
    ⟨_, _, hr, rfl⟩
  have hxB := k3m1_mem_execsAB hE h hrows _ hxA
  obtain ⟨-, -, hallowed⟩ := a_class_mem F hf hc (memInv_init F) hr
  have hmem : AB.readStep v1.ref []
        (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false) ∈
      AB.readRun (M.start p_mem) [] (emitted CEv.emit
        [some (.act 0 none false d1 cell1 w1 false),
          some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false))
            (visibleTo v1.ref
              (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false)))
            d2 cell2 w2 false)]) := by
    apply mem_readRun_mem hallowed
    exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  exact ⟨h, hacc, hrows, _, i, _, hxB, hi, by simp only [AB.readStep, Ev.ctorIdx]⟩

/-- NV:488 instance for `p_mem`: a store event occurs in B. -/
theorem k3m1_nv488_store {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_mem) :
    ∃ h, M.accepts p_mem ∧ M.rowsHold p_mem h ∧ ∃ x i e',
      M.execsB p_mem h x ∧ x.event i = some e' ∧
      e'.ctorIdx = (Ev.access ⟨0, 0, true⟩ ⟨0, .write, 0, .sc, 0, none, 1, 0, 0⟩
        none 0).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_mem_witness hE
  have F := memFacts_p_mem hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_mem).ctl 0).pc = 0 := F.entryEq 0
  obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
    const0_step_mem F hf hc (memInv_init F) hpc0
  obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2⟩ :=
    alloc_step_mem F hf hc hinv1 hpc1
  obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
    const2_step_mem F hf hc hinv2 hpc2
  obtain ⟨d4, cell4, w4, v4, hstep4, hinv4, hpc4⟩ :=
    const4_step_mem F hf hc hinv3 hpc3
  obtain ⟨hh5, ea5, au5, dd5, cell5, w5, v5, hstep5, hinv5, hpc5⟩ :=
    store_step_mem F hf hc hinv4 hpc4
  have hr : ReachesBy (M.step p_mem h) (M.init p_mem)
      [some (.act 0 none false d1 cell1 w1 false),
        some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false))
          (visibleTo v1.ref (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false)))
          d2 cell2 w2 false),
        some (.act 0 none false d3 cell3 w3 false),
        some (.act 0 none false d4 cell4 w4 false),
        some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
          (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false)] v5 :=
    ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2 (ReachesBy.cons _ hstep3
      (ReachesBy.cons _ hstep4 (ReachesBy.cons _ hstep5 (ReachesBy.refl _)))))
  have hxA : M.execsA p_mem h
      (Execution.ofList (AB.readRun (M.start p_mem) [] (emitted CEv.emit
        [some (.act 0 none false d1 cell1 w1 false),
          some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false))
            (visibleTo v1.ref
              (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false)))
            d2 cell2 w2 false),
          some (.act 0 none false d3 cell3 w3 false),
          some (.act 0 none false d4 cell4 w4 false),
          some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
            (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false)]))
        (M.initDom p_mem) (durableOfText p_mem)) :=
    ⟨_, _, hr, rfl⟩
  have hxB := k3m1_mem_execsAB hE h hrows _ hxA
  obtain ⟨-, -, hallowed⟩ := a_class_mem F hf hc (memInv_init F) hr
  have hmem : AB.readStep v4.ref [] (.access 0 hh5 ea5 au5 dd5) ∈
      AB.readRun (M.start p_mem) [] (emitted CEv.emit
        [some (.act 0 none false d1 cell1 w1 false),
          some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false))
            (visibleTo v1.ref
              (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false)))
            d2 cell2 w2 false),
          some (.act 0 none false d3 cell3 w3 false),
          some (.act 0 none false d4 cell4 w4 false),
          some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
            (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false)]) := by
    apply mem_readRun_mem hallowed
    exact ⟨_, List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))), rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  exact ⟨h, hacc, hrows, _, i, _, hxB, hi, by simp only [AB.readStep, Ev.ctorIdx]⟩

/-- NV:488 instance for `p_mem`: a load event occurs in B. -/
theorem k3m1_nv488_load {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_mem) :
    ∃ h, M.accepts p_mem ∧ M.rowsHold p_mem h ∧ ∃ x i e',
      M.execsB p_mem h x ∧ x.event i = some e' ∧
      e'.ctorIdx = (Ev.access ⟨0, 0, true⟩ ⟨0, .read, 0, .sc, 0, none, 1, 0, 0⟩
        none 0).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_mem_witness hE
  have F := memFacts_p_mem hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_mem).ctl 0).pc = 0 := F.entryEq 0
  obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
    const0_step_mem F hf hc (memInv_init F) hpc0
  obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2⟩ :=
    alloc_step_mem F hf hc hinv1 hpc1
  obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
    const2_step_mem F hf hc hinv2 hpc2
  obtain ⟨d4, cell4, w4, v4, hstep4, hinv4, hpc4⟩ :=
    const4_step_mem F hf hc hinv3 hpc3
  obtain ⟨hh5, ea5, au5, dd5, cell5, w5, v5, hstep5, hinv5, hpc5⟩ :=
    store_step_mem F hf hc hinv4 hpc4
  obtain ⟨hh6, ea6, au6, dd6, cell6, w6, v6, hstep6, hinv6, hpc6⟩ :=
    load_step_mem F hf hc hinv5 hpc5
  have hr : ReachesBy (M.step p_mem h) (M.init p_mem)
      [some (.act 0 none false d1 cell1 w1 false),
        some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false))
          (visibleTo v1.ref (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false)))
          d2 cell2 w2 false),
        some (.act 0 none false d3 cell3 w3 false),
        some (.act 0 none false d4 cell4 w4 false),
        some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
          (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false),
        some (.act 0 (some (.access 0 hh6 ea6 au6 dd6))
          (visibleTo v5.ref (some (.access 0 hh6 ea6 au6 dd6))) dd6 cell6 w6 false)] v6 :=
    ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2 (ReachesBy.cons _ hstep3
      (ReachesBy.cons _ hstep4 (ReachesBy.cons _ hstep5 (ReachesBy.cons _ hstep6
        (ReachesBy.refl _))))))
  have hxA : M.execsA p_mem h
      (Execution.ofList (AB.readRun (M.start p_mem) [] (emitted CEv.emit
        [some (.act 0 none false d1 cell1 w1 false),
          some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false))
            (visibleTo v1.ref
              (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false)))
            d2 cell2 w2 false),
          some (.act 0 none false d3 cell3 w3 false),
          some (.act 0 none false d4 cell4 w4 false),
          some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
            (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false),
          some (.act 0 (some (.access 0 hh6 ea6 au6 dd6))
            (visibleTo v5.ref (some (.access 0 hh6 ea6 au6 dd6))) dd6 cell6 w6 false)]))
        (M.initDom p_mem) (durableOfText p_mem)) :=
    ⟨_, _, hr, rfl⟩
  have hxB := k3m1_mem_execsAB hE h hrows _ hxA
  obtain ⟨-, -, hallowed⟩ := a_class_mem F hf hc (memInv_init F) hr
  have hmem : AB.readStep v5.ref [] (.access 0 hh6 ea6 au6 dd6) ∈
      AB.readRun (M.start p_mem) [] (emitted CEv.emit
        [some (.act 0 none false d1 cell1 w1 false),
          some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false))
            (visibleTo v1.ref
              (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false)))
            d2 cell2 w2 false),
          some (.act 0 none false d3 cell3 w3 false),
          some (.act 0 none false d4 cell4 w4 false),
          some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
            (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false),
          some (.act 0 (some (.access 0 hh6 ea6 au6 dd6))
            (visibleTo v5.ref (some (.access 0 hh6 ea6 au6 dd6))) dd6 cell6 w6 false)]) := by
    apply mem_readRun_mem hallowed
    exact ⟨_, List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        List.mem_cons_self)))), rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  exact ⟨h, hacc, hrows, _, i, _, hxB, hi, by simp only [AB.readStep, Ev.ctorIdx]⟩

end Gabbro.Core.Goal.M1.Inout
