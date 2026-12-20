module

public import Core.Trusted.Proofs.K3.BR.PhaseCorrB
public import Core.Trusted.Proofs.K3.BR.SuffixB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  Steps of machine B at `p0` classified (assignment K3-PB): a step's next event, read untimed, has
  the classified form of `p0`; if it belongs to context `0` or is a crash, it has the head form of
  the phase the prefix stands in (trimming plus the phase identification); otherwise it is noise
  or a write-back. At phase `p0` every step of context `0` is the visible send, so the machine is
  `Done` there. The shown, visible, actor, error, probe and mid computations of `implB` on the
  classified forms, and openness of an instruction under appending a non-crash event.
-/

/-- Untiming does not change what an event to machine B shows: it keeps the constructor, the
    context and, for a tick, the reading flag, and access order, kind and location. -/
theorem shown_untimed (e : Ev) (s : List Ev) :
    e.untimed.shown (fun _ => false) none s = e.shown (fun _ => false) none s := by
  cases e <;> simp only [Ev.untimed, Ev.shown, Ev.ofEnv, visibleAfter]

/-- The classified form of `p0` is preserved by untiming. -/
theorem bEventForm_untimed {e : Ev} (h : BEventForm e) : BEventForm e.untimed := by
  rcases h with rfl | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, hlab, hpay⟩ | rfl |
    ⟨pc, n, cell, w, sc, ds, rfl, hpc⟩ | ⟨cell, w, rfl⟩ | ⟨lv, rfl⟩ | ⟨lv, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨0, rd, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hlab, hpay⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, 0, 0, sc, ds, rfl, hpc⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lv, rfl⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lv, rfl⟩)))))))

/-- The head form of a phase is preserved by untiming. -/
theorem nextForm_untimed {φ : BPhaseL} {e : Ev} (h : NextForm φ e) : NextForm φ e.untimed := by
  cases φ with
  | p0 =>
    rcases h with ⟨d, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl⟩ |
      ⟨n, cell, w, sc, ds, rfl⟩ | ⟨n, cell, w, sc, ds, rfl⟩ | rfl
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr (Or.inl ⟨cell, w, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, 0, 0, sc, ds, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, 0, 0, sc, ds, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  | ps1 =>
    rcases h with ⟨d, rfl⟩ | ⟨m, rfl⟩ | rfl
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr (Or.inl ⟨m, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  | ps2 =>
    rcases h with ⟨cell, w, rfl⟩ | ⟨m, rfl⟩ | rfl
    · exact Or.inl ⟨cell, w, rfl⟩
    · exact Or.inr (Or.inl ⟨m, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  | pc1 =>
    rcases h with ⟨d, rfl⟩ | ⟨m, rfl⟩ | rfl
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr (Or.inl ⟨m, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  | pc2 =>
    rcases h with ⟨cell, w, rfl⟩ | ⟨m, rfl⟩ | rfl
    · exact Or.inl ⟨cell, w, rfl⟩
    · exact Or.inr (Or.inl ⟨m, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  | ps0 =>
    rcases h with rfl | ⟨m, rfl⟩ | ⟨n, cell, w, sc, ds, rfl⟩ | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨m, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨n, 0, 0, sc, ds, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr rfl))
  | pj1 =>
    rcases h with ⟨d, rfl⟩ | ⟨m, rfl⟩ | ⟨n, cell, w, sc, ds, rfl⟩ | rfl
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr (Or.inl ⟨m, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨n, 0, 0, sc, ds, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr rfl))
  | pj2 =>
    rcases h with ⟨cell, w, rfl⟩ | ⟨m, rfl⟩ | rfl
    · exact Or.inl ⟨cell, w, rfl⟩
    · exact Or.inr (Or.inl ⟨m, rfl⟩)
    · exact Or.inr (Or.inr rfl)

/-- The head form at the trimmed phase is a head form at the phase of the prefix: the two
    phases agree, or the prefix stands at `p0` (no tick of the prefix has synchronized the
    folds) while the trimmed control already stands in phase `pc1`, whose head forms are
    among those of `p0`. -/
theorem nextForm_of_phaseAfter {φ' : BPhaseL} {s : List Ev} {e : Ev}
    (hφ : φ' = phaseOf s ∨ (phaseOf s = .p0 ∧ φ' = .pc1)) (h : NextForm φ' e) :
    NextForm (phaseOf s) e := by
  rcases hφ with h1 | ⟨h1, h2⟩
  · subst h1
    exact h
  · rw [h2] at h
    rw [h1]
    rcases h with ⟨d, rfl⟩ | ⟨m, rfl⟩ | rfl
    · exact Or.inl ⟨d, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

/-- One step of machine B at `p0`: the appended event read untimed has the classified form, and
    either it is a context-`0` or crash event with the head form of the phase of the prefix, or it
    is noise or a write-back. -/
theorem mb0_step_cases {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {s : List Ev} {l : Option (MB0 h).Label} {u : List Ev} (hstep : (MB0 h).step s l u) :
    ∃ e x w, u = s ++ [e] ∧
      l = (some (e.untimed, e.shown (fun _ => false) none s) : Option (MB0 h).Label) ∧
      M0.execsB p0 {h with isolated := fun _ => false, wall := w} x ∧
      x.StartsWithUntimed (s ++ [e]) ∧ BEventForm e.untimed ∧
      (phaseOf s = .p0 → ∀ ev, (ev = .send 0 ⟨0, 0, 0⟩ 0 false none ∨
        ∃ cell wv, ev = .touch 0 cell wv) → e.untimed ≠ ev) ∧
      (NextForm (phaseOf s) e.untimed ∨ (∃ cell wv, e.untimed = .noise cell wv) ∨
        (∃ lv, e.untimed = .writeBack lv) ∨ ∃ lv, e.untimed = .drainDev lv) := by
  obtain ⟨e, x, hxB, hstart, rfl, rfl⟩ := hstep
  obtain ⟨w, hx⟩ := hxB
  obtain ⟨hwf, -, -, -, -, -, -, -, -, -, hctxs, -⟩ := hx.1
  obtain ⟨evs, hEv, hcInfo⟩ := hctxs 0
  have hThread := (hcInfo.1 (p0_declAt.1 0)).1
  have hsorted : evs.Pairwise (fun a b => a.1 < b.1) :=
    hEv.2.2.imp (fun hd => hwf.hbForward _ _ hd)
  have hstart_s : x.StartsWithUntimed s := by
    intro i hi
    have h := hstart i (by simp only [List.length_append, List.length_singleton]; omega)
    rwa [List.getElem?_append_left hi] at h
  have hlen_e : (s ++ [e])[s.length]?.map Ev.untimed = some e.untimed := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    rfl
  obtain ⟨evx, hevx, heu⟩ : ∃ evx, x.event s.length = some evx ∧ e.untimed = evx.untimed := by
    have h := hstart s.length (by simp only [List.length_append, List.length_singleton]; omega)
    rw [hlen_e] at h
    cases hevx : x.event s.length with
    | none =>
      rw [hevx] at h
      cases h
    | some evx =>
      refine ⟨evx, rfl, ?_⟩
      rw [hevx] at h
      exact (Option.some.inj h).symm
  have hform_evx : BEventForm evx :=
    b_class0 (hw := {h with isolated := fun _ => false, wall := w}) hf hc hx _ _ hevx
  have hformU : BEventForm e.untimed := by
    rw [heu]
    exact bEventForm_untimed hform_evx
  have hnot : phaseOf s = .p0 → ∀ ev, (ev = .send 0 ⟨0, 0, 0⟩ 0 false none ∨
      ∃ cell wv, ev = .touch 0 cell wv) → e.untimed ≠ ev := by
    intro hphase ev hev hEq
    have hevxu : evx.untimed = ev := heu.symm.trans hEq
    have hxev : evx = ev := by
      rcases hev with rfl | ⟨cell, wv, rfl⟩
      · rcases hform_evx with rfl | ⟨d, rd, rfl⟩ | ⟨cell, wv, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
          ⟨pc, nw, cell, wv, sc, ds, rfl, -⟩ | ⟨cell, wv, rfl⟩ | ⟨lv, rfl⟩ | ⟨lv, rfl⟩
        · rfl
        all_goals simp only [Ev.untimed, reduceCtorEq] at hevxu
      · rcases hform_evx with rfl | ⟨d, rd, rfl⟩ | ⟨cell, wv, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
          ⟨pc, nw, cell, wv, sc, ds, rfl, -⟩ | ⟨cell, wv, rfl⟩ | ⟨lv, rfl⟩ | ⟨lv, rfl⟩
        · simp only [Ev.untimed, reduceCtorEq] at hevxu
        · simp only [Ev.untimed, reduceCtorEq] at hevxu
        · exact hevxu
        · simp only [Ev.untimed, reduceCtorEq] at hevxu
        · simp only [Ev.untimed, reduceCtorEq] at hevxu
        · simp only [Ev.untimed, reduceCtorEq] at hevxu
        · simp only [Ev.untimed, reduceCtorEq] at hevxu
        · simp only [Ev.untimed, reduceCtorEq] at hevxu
        · simp only [Ev.untimed, reduceCtorEq] at hevxu
    have hev' : evx = .send 0 ⟨0, 0, 0⟩ 0 false none ∨
        ∃ cell wv, evx = .touch 0 cell wv := by
      rw [hxev]
      exact hev
    have hcond : evx.ctx = 0 ∧ evx.ofHw = false := by
      rw [hxev]
      rcases hev with rfl | ⟨cell, wv, rfl⟩ <;> exact ⟨rfl, rfl⟩
    have hmem : (s.length, evx) ∈ evs := hEv.1 _ _ hevx (Or.inl hcond)
    obtain ⟨φ', t', hb, hφ'eq, hth', hnext⟩ :=
      thread_trim_head (hw := {h with isolated := fun _ => false, wall := w}) hc hThread .p0
        (bPhaseOf_init 0) hsorted s.length
    have hEq2 : phaseAfter .p0 (evs.filter (fun p => decide (p.1 < s.length))) =
        phaseOf s := phaseAfter_eq_phaseOf hf hc ⟨w, hx⟩ hstart_s hEv hsorted
    rcases hφ'eq with h1 | ⟨h1, h2⟩
    · have hφ'p0 : φ' = .p0 := (h1.trans hEq2).trans hphase
      subst hφ'p0
      exact p0_suffix_no_send_touch hb hth' (hsorted.filter _)
        (fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2)
        (List.mem_filter.mpr ⟨hmem, decide_eq_true (le_refl _)⟩) hev' (Or.inl rfl)
    · subst h2
      have hnx := hnext s.length evx hmem rfl
      rcases hnx with ⟨d, rfl⟩ | ⟨m, rfl⟩ | rfl <;>
        rcases hev' with h1 | ⟨cell, wv, h1⟩ <;> exact nomatch h1
  refine ⟨e, x, w, rfl, rfl, hx, hstart, hformU, hnot, ?_⟩
  rcases hform_evx with rfl | ⟨d, rd, rfl⟩ | ⟨cell, wv, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨pc, nw, cell, wv, sc, ds, rfl, -⟩ | ⟨cell, wv, rfl⟩ | ⟨lv, rfl⟩ | ⟨lv, rfl⟩
  · have hcond : (Ev.send 0 ⟨0, 0, 0⟩ 0 false none).ctx = 0 ∧
        (Ev.send 0 ⟨0, 0, 0⟩ 0 false none).ofHw = false := ⟨rfl, rfl⟩
    have hmem : (s.length, Ev.send 0 ⟨0, 0, 0⟩ 0 false none) ∈ evs :=
      hEv.1 _ _ hevx (Or.inl hcond)
    obtain ⟨φ', t', -, hφ'eq, -, hnext⟩ :=
      thread_trim_head (hw := {h with isolated := fun _ => false, wall := w}) hc hThread .p0
        (bPhaseOf_init 0) hsorted s.length
    have hφ : φ' = phaseOf s ∨ (phaseOf s = .p0 ∧ φ' = .pc1) := by
      have hEq : phaseAfter .p0 (evs.filter (fun p => decide (p.1 < s.length))) =
          phaseOf s := phaseAfter_eq_phaseOf hf hc ⟨w, hx⟩ hstart_s hEv hsorted
      rcases hφ'eq with h1 | ⟨h1, h2⟩
      · exact Or.inl (h1.trans hEq)
      · exact Or.inr ⟨hEq.symm.trans h1, h2⟩
    exact Or.inl (heu.symm ▸ nextForm_of_phaseAfter hφ
      (nextForm_untimed (hnext s.length _ hmem rfl)))
  · have hcond : (Ev.tick 0 d rd).ctx = 0 ∧ (Ev.tick 0 d rd).ofHw = false := ⟨rfl, rfl⟩
    have hmem : (s.length, Ev.tick 0 d rd) ∈ evs := hEv.1 _ _ hevx (Or.inl hcond)
    obtain ⟨φ', t', -, hφ'eq, -, hnext⟩ :=
      thread_trim_head (hw := {h with isolated := fun _ => false, wall := w}) hc hThread .p0
        (bPhaseOf_init 0) hsorted s.length
    have hφ : φ' = phaseOf s ∨ (phaseOf s = .p0 ∧ φ' = .pc1) := by
      have hEq : phaseAfter .p0 (evs.filter (fun p => decide (p.1 < s.length))) =
          phaseOf s := phaseAfter_eq_phaseOf hf hc ⟨w, hx⟩ hstart_s hEv hsorted
      rcases hφ'eq with h1 | ⟨h1, h2⟩
      · exact Or.inl (h1.trans hEq)
      · exact Or.inr ⟨hEq.symm.trans h1, h2⟩
    exact Or.inl (heu.symm ▸ nextForm_of_phaseAfter hφ
      (nextForm_untimed (hnext s.length _ hmem rfl)))
  · have hcond : (Ev.touch 0 cell wv).ctx = 0 ∧ (Ev.touch 0 cell wv).ofHw = false := ⟨rfl, rfl⟩
    have hmem : (s.length, Ev.touch 0 cell wv) ∈ evs := hEv.1 _ _ hevx (Or.inl hcond)
    obtain ⟨φ', t', -, hφ'eq, -, hnext⟩ :=
      thread_trim_head (hw := {h with isolated := fun _ => false, wall := w}) hc hThread .p0
        (bPhaseOf_init 0) hsorted s.length
    have hφ : φ' = phaseOf s ∨ (phaseOf s = .p0 ∧ φ' = .pc1) := by
      have hEq : phaseAfter .p0 (evs.filter (fun p => decide (p.1 < s.length))) =
          phaseOf s := phaseAfter_eq_phaseOf hf hc ⟨w, hx⟩ hstart_s hEv hsorted
      rcases hφ'eq with h1 | ⟨h1, h2⟩
      · exact Or.inl (h1.trans hEq)
      · exact Or.inr ⟨hEq.symm.trans h1, h2⟩
    exact Or.inl (heu.symm ▸ nextForm_of_phaseAfter hφ
      (nextForm_untimed (hnext s.length _ hmem rfl)))
  · have hcond : (Ev.recv 0 m).ctx = 0 ∧ (Ev.recv 0 m).ofHw = false := ⟨rfl, rfl⟩
    have hmem : (s.length, Ev.recv 0 m) ∈ evs := hEv.1 _ _ hevx (Or.inl hcond)
    obtain ⟨φ', t', -, hφ'eq, -, hnext⟩ :=
      thread_trim_head (hw := {h with isolated := fun _ => false, wall := w}) hc hThread .p0
        (bPhaseOf_init 0) hsorted s.length
    have hφ : φ' = phaseOf s ∨ (phaseOf s = .p0 ∧ φ' = .pc1) := by
      have hEq : phaseAfter .p0 (evs.filter (fun p => decide (p.1 < s.length))) =
          phaseOf s := phaseAfter_eq_phaseOf hf hc ⟨w, hx⟩ hstart_s hEv hsorted
      rcases hφ'eq with h1 | ⟨h1, h2⟩
      · exact Or.inl (h1.trans hEq)
      · exact Or.inr ⟨hEq.symm.trans h1, h2⟩
    exact Or.inl (heu.symm ▸ nextForm_of_phaseAfter hφ
      (nextForm_untimed (hnext s.length _ hmem rfl)))
  · have hmem : (s.length, Ev.crash) ∈ evs := hEv.1 _ _ hevx (Or.inr rfl)
    obtain ⟨φ', t', -, hφ'eq, -, hnext⟩ :=
      thread_trim_head (hw := {h with isolated := fun _ => false, wall := w}) hc hThread .p0
        (bPhaseOf_init 0) hsorted s.length
    have hφ : φ' = phaseOf s ∨ (phaseOf s = .p0 ∧ φ' = .pc1) := by
      have hEq : phaseAfter .p0 (evs.filter (fun p => decide (p.1 < s.length))) =
          phaseOf s := phaseAfter_eq_phaseOf hf hc ⟨w, hx⟩ hstart_s hEv hsorted
      rcases hφ'eq with h1 | ⟨h1, h2⟩
      · exact Or.inl (h1.trans hEq)
      · exact Or.inr ⟨hEq.symm.trans h1, h2⟩
    exact Or.inl (heu.symm ▸ nextForm_of_phaseAfter hφ
      (nextForm_untimed (hnext s.length _ hmem rfl)))
  · have hcond : (Ev.spec 0 pc nw cell wv sc ds).ctx = 0 ∧
        (Ev.spec 0 pc nw cell wv sc ds).ofHw = false := ⟨rfl, rfl⟩
    have hmem : (s.length, Ev.spec 0 pc nw cell wv sc ds) ∈ evs :=
      hEv.1 _ _ hevx (Or.inl hcond)
    obtain ⟨φ', t', -, hφ'eq, -, hnext⟩ :=
      thread_trim_head (hw := {h with isolated := fun _ => false, wall := w}) hc hThread .p0
        (bPhaseOf_init 0) hsorted s.length
    have hφ : φ' = phaseOf s ∨ (phaseOf s = .p0 ∧ φ' = .pc1) := by
      have hEq : phaseAfter .p0 (evs.filter (fun p => decide (p.1 < s.length))) =
          phaseOf s := phaseAfter_eq_phaseOf hf hc ⟨w, hx⟩ hstart_s hEv hsorted
      rcases hφ'eq with h1 | ⟨h1, h2⟩
      · exact Or.inl (h1.trans hEq)
      · exact Or.inr ⟨hEq.symm.trans h1, h2⟩
    exact Or.inl (heu.symm ▸ nextForm_of_phaseAfter hφ
      (nextForm_untimed (hnext s.length _ hmem rfl)))
  · exact Or.inr (Or.inl ⟨cell, wv, heu⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨lv, heu⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨lv, heu⟩))

/-- At phase `ps0` machine B is done for context `0`: with the write done, its only step is
    the visible send. -/
theorem done_ps0_mb0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {s : List Ev} (hphase : phaseOf s = .ps0) : Done (MB0 h) 0 s := by
  intro l u hstep hactor
  obtain ⟨e, x, w, -, rfl, -, -, -, -, hor⟩ := mb0_step_cases hf hc hstep
  have hactor' : (implB (M0.code p0) (EB0 h) (fun _ => false) none).actor s
      (some (e.untimed, e.shown (fun _ => false) none s)) = some 0 := hactor
  rw [actor_label] at hactor'
  have hofEv : e.untimed.ofEnv (fun _ => false) = false := by
    cases hof : e.ofEnv (fun _ => false) with
    | false =>
      rw [ofEnv_untimed]
      exact hof
    | true =>
      rw [hof] at hactor'
      cases hactor'
  rcases hor with hnext | ⟨cell, wv, hnoise⟩ | ⟨lv, hwb⟩ | ⟨lv, hdrain⟩
  · rw [hphase] at hnext
    rcases hnext with hsend | ⟨m, hrecv⟩ | ⟨n, cell, wv, sc, ds, hspec⟩ | hcrash
    · -- the send: visible
      have hv : e.shown (fun _ => false) none s = true := by
        rw [← shown_untimed e s, hsend]
        exact shown_send s
      show (MB0 h).visible (some (e.untimed, e.shown (fun _ => false) none s)) = true
      rw [hsend, hv]
      rfl
    · rw [hrecv] at hofEv
      cases hofEv
    · rw [hspec] at hofEv
      cases hofEv
    · rw [hcrash] at hofEv
      cases hofEv
  · rw [hnoise] at hofEv
    cases hofEv
  · rw [hwb] at hofEv
    cases hofEv
  · show (MB0 h).visible (some (e.untimed, e.shown (fun _ => false) none s)) = true
    rw [← shown_untimed e s, hdrain]
    rfl

/-- Appending a non-crash event keeps an open instruction open. -/
theorem openInstr_snoc_true {s : List Ev} {e : Ev}
    (hopen : openInstr (fun _ => false) s 0 = true) (hcr : e ≠ .crash) :
    openInstr (fun _ => false) (s ++ [e]) 0 = true := by
  rw [openInstr_append]
  simp only [List.foldl_cons, List.foldl_nil, hopen]
  cases e <;> first
    | exact absurd rfl hcr
    | rfl
    | (split <;> first | rfl | contradiction | (split <;> rfl))

/-- The shown flag of a send label is its shown bit. -/
theorem shown_label_send {h : Hw} (v : Bool) :
    (MB0 h).shown (some (.send 0 ⟨0, 0, 0⟩ 0 false none, v)) = v := by
  show (v || false || false || false) = v
  simp only [Bool.or_false]

/-- A not-reading tick label is not shown. -/
theorem shown_label_tick {h : Hw} (d : Nat) :
    (MB0 h).shown (some (.tick 0 d false, false)) = false := rfl

/-- A touch label is not shown. -/
theorem shown_label_touch {h : Hw} (cell w : Nat) :
    (MB0 h).shown (some (.touch 0 cell w, false)) = false := rfl

/-- The shown flag of an answer label is its shown bit. -/
theorem shown_label_recv {h : Hw} (m : Message) (v : Bool) :
    (MB0 h).shown (some (.recv 0 m, v)) = v := by
  show (v || false || false || false) = v
  simp only [Bool.or_false]

/-- A transient run label is shown (as a probe). -/
theorem shown_label_spec {h : Hw} (pc n cell w : Nat) (sc : List TChoice) (ds : Nat) (v : Bool) :
    (MB0 h).shown (some (.spec 0 pc n cell w sc ds, v)) = true := by
  show (v || false || true || false) = true
  simp only [Bool.or_false, Bool.or_true]

/-- A crash label is shown and visible. -/
theorem shown_label_crash {h : Hw} (v : Bool) :
    (MB0 h).shown (some (.crash, v)) = true := by
  show (true || false || false || false) = true
  simp only [Bool.or_false]

/-- The shown flag of a noise label is its shown bit. -/
theorem shown_label_noise {h : Hw} (cell w : Nat) (v : Bool) :
    (MB0 h).shown (some (.noise cell w, v)) = v := by
  show (v || false || false || false) = v
  simp only [Bool.or_false]

/-- The shown flag of a write-back label is its shown bit. -/
theorem shown_label_writeBack {h : Hw} (lv : Nat) (v : Bool) :
    (MB0 h).shown (some (.writeBack lv, v)) = v := by
  show (v || false || false || false) = v
  simp only [Bool.or_false]

/-- The visibility of the classified labels is their shown bit, except the crash. -/
theorem visible_label_send {h : Hw} (v : Bool) :
    (MB0 h).visible (some (.send 0 ⟨0, 0, 0⟩ 0 false none, v)) = v := rfl

theorem visible_label_tick {h : Hw} (d : Nat) (v : Bool) :
    (MB0 h).visible (some (.tick 0 d false, v)) = v := rfl

theorem visible_label_touch {h : Hw} (cell w : Nat) (v : Bool) :
    (MB0 h).visible (some (.touch 0 cell w, v)) = v := rfl

theorem visible_label_recv {h : Hw} (m : Message) (v : Bool) :
    (MB0 h).visible (some (.recv 0 m, v)) = v := rfl

theorem visible_label_spec {h : Hw} (pc n cell w : Nat) (sc : List TChoice) (ds : Nat)
    (v : Bool) : (MB0 h).visible (some (.spec 0 pc n cell w sc ds, v)) = v := rfl

theorem visible_label_noise {h : Hw} (cell w : Nat) (v : Bool) :
    (MB0 h).visible (some (.noise cell w, v)) = v := rfl

theorem visible_label_writeBack {h : Hw} (lv : Nat) (v : Bool) :
    (MB0 h).visible (some (.writeBack lv, v)) = v := rfl

theorem visible_label_crash {h : Hw} (v : Bool) :
    (MB0 h).visible (some (.crash, v)) = true := rfl

/-- No classified label is an error step. -/
theorem error_label_send {h : Hw} (v : Bool) :
    (MB0 h).error (some (.send 0 ⟨0, 0, 0⟩ 0 false none, v)) = false := rfl

theorem error_label_tick {h : Hw} (d : Nat) (v : Bool) :
    (MB0 h).error (some (.tick 0 d false, v)) = false := rfl

theorem error_label_touch {h : Hw} (cell w : Nat) (v : Bool) :
    (MB0 h).error (some (.touch 0 cell w, v)) = false := rfl

theorem probe_label_spec {h : Hw} (pc n cell w : Nat) (sc : List TChoice) (ds : Nat)
    (v : Bool) : (MB0 h).probe (some (.spec 0 pc n cell w sc ds, v)) = some 0 := rfl

/-- Mid-step tests on the classified labels at context `0`. -/
theorem midCan_label_recv {h : Hw} (s : List Ev) (m : Message) (v : Bool) :
    (MB0 h).midCan s (some (.recv 0 m, v)) 0 =
      (0 == 0 && openInstr (fun _ => false) s 0 && !readsAnswerSinceCrash s 0 &&
        !@decide (ReachReadsB (M0.code p0) ((M0.code p0).entry 0))
          (Classical.propDecidable _)) := rfl

theorem midCan_label_noise {h : Hw} (s : List Ev) (cell w : Nat) (v : Bool) :
    (MB0 h).midCan s (some (.noise cell w, v)) 0 = openInstr (fun _ => false) s 0 := rfl

theorem midCan_label_writeBack {h : Hw} (s : List Ev) (lv : Nat) (v : Bool) :
    (MB0 h).midCan s (some (.writeBack lv, v)) 0 = openInstr (fun _ => false) s 0 := rfl

theorem midCan_label_drainDev {h : Hw} (s : List Ev) (lv : Nat) (v : Bool) :
    (MB0 h).midCan s (some (.drainDev lv, v)) 0 = openInstr (fun _ => false) s 0 := rfl

/-- The shown flag of a drain label is its shown bit. -/
theorem shown_label_drainDev {h : Hw} (lv : Nat) (v : Bool) :
    (MB0 h).shown (some (.drainDev lv, v)) = v := by
  show (v || false || false || false) = v
  simp only [Bool.or_false]

/-- The visibility of a drain label is its shown bit. -/
theorem visible_label_drainDev {h : Hw} (lv : Nat) (v : Bool) :
    (MB0 h).visible (some (.drainDev lv, v)) = v := rfl

theorem midCan_label_send {h : Hw} (s : List Ev) (v : Bool) :
    (MB0 h).midCan s (some (.send 0 ⟨0, 0, 0⟩ 0 false none, v)) 0 = false := rfl

theorem midCan_label_tick {h : Hw} (s : List Ev) (d : Nat) (v : Bool) :
    (MB0 h).midCan s (some (.tick 0 d false, v)) 0 = false := rfl

theorem midCan_label_touch {h : Hw} (s : List Ev) (cell w : Nat) (v : Bool) :
    (MB0 h).midCan s (some (.touch 0 cell w, v)) 0 = false := rfl

/-- A crash label releases every context. -/
theorem releases_label_crash {h : Hw} (c : Nat) (v : Bool) :
    Releases (MB0 h) c [some (.crash, v)] = true := rfl

end Gabbro.Core.Goal
