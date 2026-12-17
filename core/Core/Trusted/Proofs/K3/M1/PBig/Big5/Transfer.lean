module
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Class
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Classification transfer at `p_big` (assignment K3-BA2): per-step and per-run
  consequences of the escape-free step classification `PBigStepClass` of
  `Big5/Class.lean` (the hypothesis K3-BA1 is to discharge): every emitted step of a
  classified run is classified at the state before it, a per-step predicate proved for
  classified and harmless outside steps holds on the whole emitted run, and every step
  of the emitted run is a tick or touch of context `0`, a classified step, or a
  harmless outside step at the state before it.
-/

theorem pBigForm_tick_ctx {s : State} {c : Ctx} {d : Nat} {rd : Bool}
    (hf : PBigForm s (.tick c d rd)) : c = 0 := by
  rcases hf with ⟨c', d', rd', heq, hc⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq |
    ⟨l, heq⟩ | ⟨cap, ev, a, d', cell', heq, -⟩ |
    ⟨base, size, label, kind, purpose, d', layout, exec, heq, -⟩ |
    ⟨label, kind, purpose, d', layout, exec, heq⟩ | ⟨cap, d', heq, -⟩ | ⟨cap, heq, -⟩ |
    ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨dst, cap, a, heq, -⟩ |
    ⟨dst, cap, heq, -⟩ | ⟨key, nloc, purpose, alg, d', cell', ncell, ncap, heq, -⟩ |
    ⟨key, purpose, d', cell', heq, -⟩ | ⟨key, dest', dcell, dcap, heq, -⟩ | ⟨a, b, d', heq, -⟩ |
    ⟨o, heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
    ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | heq | ⟨d', cap, a, heq, -⟩ | ⟨d', cap, heq, -⟩ <;>
    cases heq
  exact hc

/-- A per-step predicate proved for every extended classified step and every harmless
    outside step holds on the steps an event of a classified run emits. -/
theorem pBig_allSteps_emit {M : CodeModel} {h : Hw} (hclass : PBigStepClass (M := M) h)
    {P : State → Step → Prop}
    (hP : ∀ {s : State} {r : Step}, PBigFormX h s r → P s r)
    (hE : ∀ {s : State} {r : Step}, PBigEnvOk h s r → P s r)
    {u : CSys} {e : Option CEv} {v : CSys} (hu : PBigInv u)
    (hstep : CStep (M.code p_big) (M.decl p_big) h u e v) :
    PBigInv v ∧ AllSteps u.ref (CEv.emit e) P := by
  have hstep' : CStep (M.code p_big) (M.decl p_big) h u e v := hstep
  rcases hclass hu hstep' with ⟨hinv, hform⟩ | ⟨r, heq, henv, hinv⟩
  · refine ⟨hinv, ?_⟩
    cases e with
    | none => exact pBig_allSteps_nil
    | some ev =>
      cases ev with
      | act c r vis d cell w rd =>
        cases r with
        | none =>
          have hemit : CEv.emit (some (.act c none vis d cell w rd)) =
              [Step.tick c d rd, Step.touch c cell w] := rfl
          have htick := hform _ (show Step.tick c d rd ∈ CEv.emit
            (some (.act c none vis d cell w rd)) by rw [hemit]; exact List.mem_cons_self)
          have hc0 : c = 0 := pBigForm_tick_ctx htick.1
          subst hc0
          rw [hemit]
          exact pBig_allSteps_cons (hP htick)
            (pBig_allSteps_cons (hP pBigFormX_touch) pBig_allSteps_nil)
        | some st0 =>
          have hemit : CEv.emit (some (.act c (some st0) vis d cell w rd)) =
              [st0, Step.tick c d rd, Step.touch c cell w] := rfl
          have htick := hform _ (show Step.tick c d rd ∈ CEv.emit
            (some (.act c (some st0) vis d cell w rd)) by
            rw [hemit]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          have hc0 : c = 0 := pBigForm_tick_ctx htick.1
          subst hc0
          rw [hemit]
          refine pBig_allSteps_cons (hP ?_)
            (pBig_allSteps_cons (hP pBigFormX_tick)
              (pBig_allSteps_cons (hP pBigFormX_touch) pBig_allSteps_nil))
          exact hform _ (show st0 ∈ CEv.emit (some (.act 0 (some st0) vis d cell w rd)) by
            rw [hemit]; exact List.mem_cons_self)
      | env r =>
        have hemit : CEv.emit (some (.env r)) = [r] := rfl
        rw [hemit]
        exact pBig_allSteps_cons (hP (hform _ (show r ∈ CEv.emit (some (.env r)) by
          rw [hemit]; exact List.mem_cons_self))) pBig_allSteps_nil
      | spec c pc n cell w sc ds =>
        have hemit : CEv.emit (some (.spec c pc n cell w sc ds)) =
            [Step.spec c pc n cell w sc ds] := rfl
        rw [hemit]
        exact pBig_allSteps_cons (hP (hform _ (show Step.spec c pc n cell w sc ds ∈ CEv.emit
          (some (.spec c pc n cell w sc ds)) by rw [hemit]; exact List.mem_cons_self)))
          pBig_allSteps_nil
      | noise cell w =>
        have hemit : CEv.emit (some (.noise cell w)) = [Step.noise cell w] := rfl
        rw [hemit]
        exact pBig_allSteps_cons (hP (hform _ (show Step.noise cell w ∈ CEv.emit
          (some (.noise cell w)) by rw [hemit]; exact List.mem_cons_self))) pBig_allSteps_nil
      | glitch c pc r' vv cap =>
        have hemit : CEv.emit (some (.glitch c pc r' vv cap)) =
            [Step.glitch c pc r' vv cap] := rfl
        rw [hemit]
        exact pBig_allSteps_cons (hP (hform _ (show Step.glitch c pc r' vv cap ∈ CEv.emit
          (some (.glitch c pc r' vv cap)) by rw [hemit]; exact List.mem_cons_self)))
          pBig_allSteps_nil
  · subst heq
    refine ⟨hinv, ?_⟩
    exact pBig_allSteps_cons (hE henv) pBig_allSteps_nil

/-- A per-step predicate proved for every classified step holds on the emitted run of a
    classified run. -/
theorem pBig_allSteps_reaches {M : CodeModel} {h : Hw} (hclass : PBigStepClass (M := M) h)
    {P : State → Step → Prop}
    (hP : ∀ {s : State} {r : Step}, PBigFormX h s r → P s r)
    (hE : ∀ {s : State} {r : Step}, PBigEnvOk h s r → P s r) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, PBigInv s →
    ReachesBy (M.step p_big h) s es u →
    PBigInv u ∧ AllSteps s.ref (emitted CEv.emit es) P := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    exact ⟨hs, pBig_allSteps_nil⟩
  | cons e hstep _ ih =>
    have hstep' : CStep (M.code p_big) (M.decl p_big) h _ e _ := hstep
    obtain ⟨hinv, hstepP⟩ := pBig_allSteps_emit hclass hP hE hs hstep'
    obtain ⟨ihinv, ihall⟩ := ih hinv
    have hafter := pBig_ref_after_emit hstep'
    rw [hafter] at ihall
    refine ⟨ihinv, ?_⟩
    simp only [emitted, List.flatMap_cons]
    exact pBig_allSteps_append hstepP ihall

/-- Every step of the emitted run of a classified run is a tick or a touch of context `0`,
    an extended classified step at the state before it, or a harmless outside step at the
    state before it. -/
theorem pBig_run_step {M : CodeModel} {h : Hw} (hclass : PBigStepClass (M := M) h) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, PBigInv s →
    ReachesBy (M.step p_big h) s es u → ∀ {k : Nat} {st : Step},
    (emitted CEv.emit es)[k]? = some st →
    (∃ d rd, st = Step.tick 0 d rd) ∨ (∃ cell w, st = Step.touch 0 cell w) ∨
    PBigFormX h (s.ref.after ((emitted CEv.emit es).take k)) st ∨
    PBigEnvOk h (s.ref.after ((emitted CEv.emit es).take k)) st := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    intro k st hk
    simp only [emitted, List.flatMap_nil, List.getElem?_nil] at hk
    cases hk
  | cons e hstep _ ih =>
    intro k st hk
    have hstep' : CStep (M.code p_big) (M.decl p_big) h _ e _ := hstep
    have hafter := pBig_ref_after_emit hstep'
    simp only [emitted, List.flatMap_cons] at hk ⊢
    by_cases hklen : k < (CEv.emit e).length
    · rw [pBig_take_append_of_le (Nat.le_of_lt hklen)]
      rcases hclass hs hstep' with ⟨hinv, hform⟩ | ⟨r, heq, henv, hinv⟩
      · cases e with
        | none =>
          simp only [CEv.emit, Option.toList_none, List.length_nil] at hklen
          omega
        | some ev =>
          cases ev with
          | act c r vis d cell w rd =>
            cases r with
            | none =>
              have hemit : CEv.emit (some (.act c none vis d cell w rd)) =
                  [Step.tick c d rd, Step.touch c cell w] := rfl
              rw [hemit] at hk hklen
              simp only [List.length_cons, List.length_nil] at hklen
              have htick := hform _ (show Step.tick c d rd ∈ CEv.emit
                (some (.act c none vis d cell w rd)) by rw [hemit]; exact List.mem_cons_self)
              have hc0 : c = 0 := pBigForm_tick_ctx htick.1
              subst hc0
              rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
              · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
                subst hk
                exact Or.inl ⟨d, rd, rfl⟩
              · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.some.injEq] at hk
                subst hk
                exact Or.inr (Or.inl ⟨cell, w, rfl⟩)
            | some st0 =>
              have hemit : CEv.emit (some (.act c (some st0) vis d cell w rd)) =
                  [st0, Step.tick c d rd, Step.touch c cell w] := rfl
              rw [hemit] at hk hklen
              simp only [List.length_cons, List.length_nil] at hklen
              have htick := hform _ (show Step.tick c d rd ∈ CEv.emit
                (some (.act c (some st0) vis d cell w rd)) by
                rw [hemit]; exact List.mem_cons_of_mem _ List.mem_cons_self)
              have hc0 : c = 0 := pBigForm_tick_ctx htick.1
              subst hc0
              rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
              · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
                subst hk
                refine Or.inr (Or.inr (Or.inl ?_))
                show PBigFormX h s.ref st0
                exact hform _ (show st0 ∈ CEv.emit (some (.act 0 (some st0) vis d cell w rd)) by
                  rw [hemit]; exact List.mem_cons_self)
              · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.some.injEq] at hk
                subst hk
                exact Or.inl ⟨d, rd, rfl⟩
              · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.some.injEq] at hk
                subst hk
                exact Or.inr (Or.inl ⟨cell, w, rfl⟩)
          | env r =>
            have hemit : CEv.emit (some (.env r)) = [r] := rfl
            rw [hemit] at hk hklen
            simp only [List.length_singleton] at hklen
            have hk0 : k = 0 := by omega
            subst hk0
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
            subst hk
            refine Or.inr (Or.inr (Or.inl ?_))
            show PBigFormX h s.ref r
            exact hform _ (show r ∈ CEv.emit (some (.env r)) by
              rw [hemit]; exact List.mem_cons_self)
          | spec c pc n cell w sc ds =>
            have hemit : CEv.emit (some (.spec c pc n cell w sc ds)) =
                [Step.spec c pc n cell w sc ds] := rfl
            rw [hemit] at hk hklen
            simp only [List.length_singleton] at hklen
            have hk0 : k = 0 := by omega
            subst hk0
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
            subst hk
            refine Or.inr (Or.inr (Or.inl ?_))
            show PBigFormX h s.ref (Step.spec c pc n cell w sc ds)
            exact hform _ (show Step.spec c pc n cell w sc ds ∈ CEv.emit
              (some (.spec c pc n cell w sc ds)) by rw [hemit]; exact List.mem_cons_self)
          | noise cell w =>
            have hemit : CEv.emit (some (.noise cell w)) = [Step.noise cell w] := rfl
            rw [hemit] at hk hklen
            simp only [List.length_singleton] at hklen
            have hk0 : k = 0 := by omega
            subst hk0
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
            subst hk
            refine Or.inr (Or.inr (Or.inl ?_))
            show PBigFormX h s.ref (Step.noise cell w)
            exact hform _ (show Step.noise cell w ∈ CEv.emit (some (.noise cell w)) by
              rw [hemit]; exact List.mem_cons_self)
          | glitch c pc r' vv cap =>
            have hemit : CEv.emit (some (.glitch c pc r' vv cap)) =
                [Step.glitch c pc r' vv cap] := rfl
            rw [hemit] at hk hklen
            simp only [List.length_singleton] at hklen
            have hk0 : k = 0 := by omega
            subst hk0
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
            subst hk
            refine Or.inr (Or.inr (Or.inl ?_))
            show PBigFormX h s.ref (Step.glitch c pc r' vv cap)
            exact hform _ (show Step.glitch c pc r' vv cap ∈ CEv.emit
              (some (.glitch c pc r' vv cap)) by rw [hemit]; exact List.mem_cons_self)
      · subst heq
        have hemit : CEv.emit (some (.env r)) = [r] := rfl
        rw [hemit] at hk hklen
        simp only [List.length_singleton] at hklen
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        refine Or.inr (Or.inr (Or.inr ?_))
        exact henv
    · have hlen : (CEv.emit e).length ≤ k := Nat.le_of_not_lt hklen
      have hk' : (emitted CEv.emit _)[k - (CEv.emit e).length]? = some st := by
        have h2 := hk
        rw [List.getElem?_append_right hlen] at h2
        exact h2
      obtain ⟨hk0, hk1, hk2, hk3⟩ : (∃ d rd, st = Step.tick 0 d rd) ∨
          (∃ cell w, st = Step.touch 0 cell w) ∨
          PBigFormX h (_).ref st ∨ PBigEnvOk h (_).ref st := by
        exact ih hinv hk'
      · exact Or.inl hk0
      · exact Or.inr (Or.inl hk1)
      · refine Or.inr (Or.inr (Or.inl ?_))
        have hkk : k = (CEv.emit e).length + (k - (CEv.emit e).length) := by omega
        rw [hkk, pBig_take_append_length_add, pBig_after_append, ← hafter]
        exact hk2
      · refine Or.inr (Or.inr (Or.inr ?_))
        have hkk : k = (CEv.emit e).length + (k - (CEv.emit e).length) := by omega
        rw [hkk, pBig_take_append_length_add, pBig_after_append, ← hafter]
        exact hk3

end Gabbro.Core.Goal.M1
