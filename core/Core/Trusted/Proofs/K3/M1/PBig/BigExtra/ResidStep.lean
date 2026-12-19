module

public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.ResidHist

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Event-boundary facts over runs at `p_big`: splitting a run at an event,
  the reachable invariant at every boundary, the reference state after an
  event prefix, and locating the event that emitted a given step of the
  emitted run.
-/

/-- An index below `n` reads the same entry of `l.take n` as of `l`. -/
theorem getElem?_take_of_ltR {α : Type} {l : List α} {n i : Nat} (h : i < n) :
    (l.take n)[i]? = l[i]? := by
  induction l generalizing n i with
  | nil => cases n <;> cases i <;> rfl
  | cons a l ih =>
    cases n with
    | zero => exact (Nat.not_lt_zero i h).elim
    | succ n =>
      cases i with
      | zero => rfl
      | succ i => exact ih (by omega)

/-- Splitting a reaches-by run at an event. -/
theorem reachesBy_split {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop}
    {s : Sys} {es : List (Option Ev)} {u : Sys}
    (hr : ReachesBy step s es u) :
    ∀ {t : Nat}, t < es.length →
    ∃ (u_b u_m : Sys) (e : Option Ev), es[t]? = some e ∧
      ReachesBy step s (es.take t) u_b ∧ step u_b e u_m ∧
      ReachesBy step u_m (es.drop (t + 1)) u := by
  induction hr with
  | refl s =>
    intro t ht
    simp only [List.length_nil] at ht
    omega
  | cons e hstep hr' ih =>
    rename_i mid
    intro t ht
    cases t with
    | zero =>
      exact ⟨_, _, e, by simp only [List.getElem?_cons_zero], ReachesBy.refl _, hstep, hr'⟩
    | succ t' =>
      obtain ⟨u_b, u_m, e', he', h1, h2, h3⟩ := ih (t := t') (by
        simp only [List.length_cons] at ht
        omega)
      refine ⟨u_b, u_m, e', ?_, ?_, h2, ?_⟩
      · simp only [List.getElem?_cons_succ]
        exact he'
      · simp only [List.take_succ_cons]
        exact ReachesBy.cons e hstep h1
      · exact h3

/-- The reachable invariant holds at the end of a run. -/
theorem pBigInvR_reaches {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    {s : CSys} {es : List (Option CEv)} {u : CSys} (hs : PBigInvR s)
    (hr : ReachesBy (M.step p_big h) s es u) : PBigInvR u := by
  induction hr with
  | refl s =>
    exact hs
  | cons e hstep hr' ih =>
    exact ih (cstep_pBigInvR hM hc hf hpw hs hstep).1

/-- The reference state after a run is the start reference state after the
    emitted steps. -/
theorem pBig_ref_after_emitted {M : CodeModel} {h : Hw}
    {s : CSys} {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_big h) s es u) :
    u.ref = s.ref.after (emitted CEv.emit es) := by
  induction hr with
  | refl s => rfl
  | cons e hstep hr' ih =>
    have h1 := pBig_ref_after_emit hstep
    rw [ih, h1, ← pBig_after_append]
    simp only [emitted, List.flatMap_cons]

/-- Locating the event that emitted a step of the emitted run. -/
theorem pBig_step_eventR {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    {s : CSys} {es : List (Option CEv)} {u : CSys} (hs : PBigInvR s)
    (hr : ReachesBy (M.step p_big h) s es u) {k : Nat} {st : Step}
    (hk : (emitted CEv.emit es)[k]? = some st) :
    ∃ (t : Nat) (u_b u_m : CSys) (e : Option CEv) (off : Nat),
      es[t]? = some e ∧ ReachesBy (M.step p_big h) s (es.take t) u_b ∧
      PBigInvR u_b ∧ M.step p_big h u_b e u_m ∧
      (CEv.emit e)[off]? = some st ∧
      (emitted CEv.emit (es.take t)).length ≤ k ∧
      k < (emitted CEv.emit (es.take (t + 1))).length ∧
      k = (emitted CEv.emit (es.take t)).length + off ∧
      ReachesBy (M.step p_big h) u_m (es.drop (t + 1)) u := by
  induction hr generalizing k with
  | refl s =>
    intro k hk
    simp only [emitted, List.flatMap_nil, List.getElem?_nil] at hk
    cases hk
  | cons e hstep hr' ih =>
    rename_i sA smid uA esA
    intro k hs hk
    have hmid := (cstep_pBigInvR hM hc hf hpw hs hstep).1
    by_cases hk1 : k < (CEv.emit e).length
    · refine ⟨0, sA, smid, e, k, by simp only [List.getElem?_cons_zero], ReachesBy.refl _, hs,
        hstep, ?_, Nat.zero_le _, ?_,
        by simp only [List.take_zero, emitted, List.flatMap_nil, List.length_nil, Nat.zero_add], hr'⟩
      · have hk2 : (CEv.emit e ++ emitted CEv.emit esA)[k]? = some st := by
          simpa only [emitted, List.flatMap_cons] using hk
        rwa [List.getElem?_append_left hk1] at hk2
      · have hlen : (emitted CEv.emit (List.take (0 + 1) (e :: esA))).length =
            (CEv.emit e).length := by
          simp only [List.take_succ_cons, List.take_zero, emitted, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, List.length_append]
        omega
    · obtain ⟨k', rfl⟩ : ∃ k', k = (CEv.emit e).length + k' := ⟨k - (CEv.emit e).length, by omega⟩
      have hk' : (emitted CEv.emit esA)[k']? = some st := by
        have hk2 : (CEv.emit e ++ emitted CEv.emit esA)[(CEv.emit e).length + k']? = some st := by
          simpa only [emitted, List.flatMap_cons] using hk
        rw [List.getElem?_append_right (by omega)] at hk2
        simpa only [Nat.add_sub_cancel_left] using hk2
      obtain ⟨t, u_b, u_m, e', off, he', h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih k' hmid hk'
      refine ⟨t + 1, u_b, u_m, e', off, ?_, ?_, h2, h3, h4, ?_, ?_, ?_, h8⟩
      · simp only [List.getElem?_cons_succ]
        exact he'
      · simp only [List.take_succ_cons]
        exact ReachesBy.cons e hstep h1
      · have hlen : (emitted CEv.emit (List.take (t + 1) (e :: esA))).length =
            (CEv.emit e).length + (emitted CEv.emit (List.take t esA)).length := by
          simp only [List.take_succ_cons, emitted, List.flatMap_cons, List.length_append]
        omega
      · have hlen : (emitted CEv.emit (List.take (t + 1 + 1) (e :: esA))).length =
            (CEv.emit e).length + (emitted CEv.emit (List.take (t + 1) esA)).length := by
          simp only [List.take_succ_cons, emitted, List.flatMap_cons, List.length_append]
        omega
      · have hlen : (emitted CEv.emit (List.take (t + 1) (e :: esA))).length =
            (CEv.emit e).length + (emitted CEv.emit (List.take t esA)).length := by
          simp only [List.take_succ_cons, emitted, List.flatMap_cons, List.length_append]
        omega

/-- The extended classified form of a step over reachable states. -/
def PBigFormXR (h : Hw) (s : State) (r : Step) : Prop :=
  PBigForm s r ∧ PBigExtraR h s r ∧ PBigExtraCap s r

/-- A tick of context `0` is in reachable classified form at every state. -/
theorem pBigFormXR_tick {h : Hw} {s : State} {d : Nat} {rd : Bool} :
    PBigFormXR h s (.tick 0 d rd) := by
  refine ⟨Or.inl ⟨0, d, rd, rfl, rfl⟩, True.intro, ?_⟩
  intro cap hcap _
  cases hcap

/-- A touch of context `0` is in reachable classified form at every state. -/
theorem pBigFormXR_touch {h : Hw} {s : State} {cell w : Nat} :
    PBigFormXR h s (.touch 0 cell w) := by
  refine ⟨Or.inr (Or.inl ⟨0, cell, w, rfl, rfl⟩), True.intro, ?_⟩
  intro cap hcap _
  cases hcap

/-- The escape-free step classification at `p_big` over reachable states. -/
def PBigStepClassR {M : CodeModel} (h : Hw) : Prop :=
  ∀ {s : CSys} {e : Option CEv} {v : CSys}, PBigInvR s →
    CStep (M.code p_big) (M.decl p_big) h s e v →
    PBigInvR v ∧ ∀ st ∈ CEv.emit e, PBigFormXR h s.ref st

/-- The reachable step classification from the canonical classification and
    the residual extra proof. -/
theorem pBigStepClassR_of_extra {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512) :
    PBigStepClassR (M := M) h := by
  intro s e v hu hstep
  obtain ⟨hinvR, -, -⟩ := cstep_pBigInvR hM hc hf hpw hu hstep
  obtain ⟨-, -, hform⟩ := cstep_pBig_class hM hc hf hpw hu.inv hstep
  refine ⟨hinvR, fun st hst => ⟨hform st hst, ?_, ?_⟩⟩
  · exact (pBigExtraOkR_proof hM hc hf hpw hu hstep st hst).1
  · exact (pBigExtraOkR_proof hM hc hf hpw hu hstep st hst).2

/-- A per-step predicate proved for every extended classified step and every harmless
    outside step holds on the steps an event of a classified run emits. -/
theorem pBig_allSteps_emitR {M : CodeModel} {h : Hw} (hclass : PBigStepClassR (M := M) h)
    {P : State → Step → Prop}
    (hP : ∀ {s : State} {r : Step}, PBigFormXR h s r → P s r)
    {u : CSys} {e : Option CEv} {v : CSys} (hu : PBigInvR u)
    (hstep : CStep (M.code p_big) (M.decl p_big) h u e v) :
    PBigInvR v ∧ AllSteps u.ref (CEv.emit e) P := by
  have hstep' : CStep (M.code p_big) (M.decl p_big) h u e v := hstep
  obtain ⟨hinv, hform⟩ := hclass hu hstep'
  refine ⟨hinv, ?_⟩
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
          (pBig_allSteps_cons (hP pBigFormXR_touch) pBig_allSteps_nil)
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
          (pBig_allSteps_cons (hP pBigFormXR_tick)
            (pBig_allSteps_cons (hP pBigFormXR_touch) pBig_allSteps_nil))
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

/-- A per-step predicate proved for every classified step holds on the emitted run of a
    classified run. -/
theorem pBig_allSteps_reachesR {M : CodeModel} {h : Hw} (hclass : PBigStepClassR (M := M) h)
    {P : State → Step → Prop}
    (hP : ∀ {s : State} {r : Step}, PBigFormXR h s r → P s r) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, PBigInvR s →
    ReachesBy (M.step p_big h) s es u →
    PBigInvR u ∧ AllSteps s.ref (emitted CEv.emit es) P := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    exact ⟨hs, pBig_allSteps_nil⟩
  | cons e hstep _ ih =>
    have hstep' : CStep (M.code p_big) (M.decl p_big) h _ e _ := hstep
    obtain ⟨hinv, hstepP⟩ := pBig_allSteps_emitR hclass hP hs hstep'
    obtain ⟨ihinv, ihall⟩ := ih hinv
    have hafter := pBig_ref_after_emit hstep'
    rw [hafter] at ihall
    refine ⟨ihinv, ?_⟩
    simp only [emitted, List.flatMap_cons]
    exact pBig_allSteps_append hstepP ihall

/-- Every step of the emitted run of a classified run is a tick or a touch of context `0`,
    an extended classified step at the state before it. -/
theorem pBig_run_stepR {M : CodeModel} {h : Hw} (hclass : PBigStepClassR (M := M) h) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, PBigInvR s →
    ReachesBy (M.step p_big h) s es u → ∀ {k : Nat} {st : Step},
    (emitted CEv.emit es)[k]? = some st →
    (∃ d rd, st = Step.tick 0 d rd) ∨ (∃ cell w, st = Step.touch 0 cell w) ∨
    PBigFormXR h (s.ref.after ((emitted CEv.emit es).take k)) st := by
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
      obtain ⟨hinv, hform⟩ := hclass hs hstep'
      cases e with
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
              · cases hk
                exact Or.inl ⟨d, rd, rfl⟩
              · cases hk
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
              · cases hk
                refine Or.inr (Or.inr ?_)
                exact hform _ (show st ∈ CEv.emit (some (.act 0 (some st) vis d cell w rd)) by
                  rw [hemit]; exact List.mem_cons_self)
              · cases hk
                exact Or.inl ⟨d, rd, rfl⟩
              · cases hk
                exact Or.inr (Or.inl ⟨cell, w, rfl⟩)
          | env r =>
            have hemit : CEv.emit (some (.env r)) = [r] := rfl
            rw [hemit] at hk hklen
            simp only [List.length_singleton] at hklen
            have hk0 : k = 0 := by omega
            subst hk0
            cases hk
            refine Or.inr (Or.inr ?_)
            exact hform _ (show st ∈ CEv.emit (some (.env st)) by
              rw [hemit]; exact List.mem_cons_self)
          | spec c pc n cell w sc ds =>
            have hemit : CEv.emit (some (.spec c pc n cell w sc ds)) =
                [Step.spec c pc n cell w sc ds] := rfl
            rw [hemit] at hk hklen
            simp only [List.length_singleton] at hklen
            have hk0 : k = 0 := by omega
            subst hk0
            cases hk
            refine Or.inr (Or.inr ?_)
            exact hform _ (show Step.spec c pc n cell w sc ds ∈ CEv.emit
              (some (.spec c pc n cell w sc ds)) by rw [hemit]; exact List.mem_cons_self)
          | noise cell w =>
            have hemit : CEv.emit (some (.noise cell w)) = [Step.noise cell w] := rfl
            rw [hemit] at hk hklen
            simp only [List.length_singleton] at hklen
            have hk0 : k = 0 := by omega
            subst hk0
            cases hk
            refine Or.inr (Or.inr ?_)
            exact hform _ (show Step.noise cell w ∈ CEv.emit (some (.noise cell w)) by
              rw [hemit]; exact List.mem_cons_self)
          | glitch c pc r' vv cap =>
            have hemit : CEv.emit (some (.glitch c pc r' vv cap)) =
                [Step.glitch c pc r' vv cap] := rfl
            rw [hemit] at hk hklen
            simp only [List.length_singleton] at hklen
            have hk0 : k = 0 := by omega
            subst hk0
            cases hk
            refine Or.inr (Or.inr ?_)
            exact hform _ (show Step.glitch c pc r' vv cap ∈ CEv.emit
              (some (.glitch c pc r' vv cap)) by rw [hemit]; exact List.mem_cons_self)
    · have hlen : (CEv.emit e).length ≤ k := Nat.le_of_not_lt hklen
      have hk' := hk
      rw [List.getElem?_append_right hlen] at hk'
      obtain ⟨hinv, -⟩ := hclass hs hstep'
      rcases ih hinv hk' with hk0 | hk1 | hk2
      · exact Or.inl hk0
      · exact Or.inr (Or.inl hk1)
      · refine Or.inr (Or.inr ?_)
        have hkk : k = (CEv.emit e).length + (k - (CEv.emit e).length) := by omega
        rw [hkk, pBig_take_append_length_add, pBig_after_append, ← hafter]
        exact hk2

end Gabbro.Core.Goal.M1
