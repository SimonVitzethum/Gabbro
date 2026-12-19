module

public import Core.Trusted.Proofs.K3.A.SecureA

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The probabilistic legs over machine A for `p0` (assignment K3-A4a): the declared probabilistic
  bounds, determinism, shares and masked faults of `p0` are vacuous, since it declares none of
  them; no step of `p0` draws, so reached histories keep the invariant; a transient run of `p0`
  is determined by its script, since the only instructions are the send and the jump; and every
  step of `p0` shows in its pick, since receipts carry label `0`.
-/

/-- The declarations of `p0` the probabilistic legs read: it declares no determinism, no faults,
    no random question, no ending, expecting, privacy or guessing bound, and no share. -/
theorem p0_decl_prob : (M0.decl p0).deterministic = false ∧ (M0.decl p0).faults = none ∧
    (∀ q, (M0.decl p0).random q = []) ∧ (M0.decl p0).ends = [] ∧
    (∀ c, (M0.decl p0).terminates c = false) ∧ (∀ c, (M0.decl p0).expected c = none) ∧
    (∀ q, (M0.decl p0).privacy q = none) ∧ (∀ q, (M0.decl p0).guess q = none) ∧
    (∀ d, (M0.decl p0).share d = none) := by
  obtain ⟨-, -, -, -, hdet, hfaults, hrandom, hends, hterm, hexp, hpriv, hguess, -, -, -,
    hshare, -⟩ := p0_decl
  exact ⟨hdet, hfaults, hrandom, hends, hterm, hexp, hpriv, hguess, hshare⟩

/-- The probabilistic guarantees of `p0` over A are vacuous: it declares no bound. -/
theorem k3_probGuarantees {h : Hw} (ℓ : Nat) :
    ProbGuarantees (M0.code p0) (M0.decl p0) h (M0.init p0) ℓ := by
  obtain ⟨-, -, hrandom, hends, hterm, hexp, hpriv, hguess, -⟩ := p0_decl_prob
  refine ⟨?_, ?_⟩
  · intro q ws hws hne
    rw [hrandom q] at hws
    subst hws
    exact (hne rfl).elim
  · intro A _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c n p r hmem
      rw [hends] at hmem
      cases hmem
    · intro c ht
      rw [hterm c] at ht
      cases ht
    · intro c b hexp'
      rw [hexp c] at hexp'
      cases hexp'
    · intro q p r A' hpriv'
      rw [hpriv q] at hpriv'
      cases hpriv'
    · intro q p r b hguess'
      rw [hguess q] at hguess'
      cases hguess'

/-- Determinism over A for `p0` is vacuous: it declares none. -/
theorem k3_deterministic {h : Hw} :
    (M0.decl p0).deterministic = true →
      DeterministicRuns (M0.execsA p0 h) (M0.decl p0).outside := by
  intro hdet
  rw [p0_decl_prob.1] at hdet
  cases hdet

/-- Shares over A for `p0` are vacuous: it declares none. -/
theorem k3_shares {h : Hw} :
    SharesKept (M0.code p0) (M0.decl p0) h (M0.init p0) (deviceCtx p0) := by
  obtain ⟨-, -, -, -, -, -, -, -, hshare⟩ := p0_decl_prob
  refine ⟨?_, ?_⟩
  · intro es u c n _ _ _ _ _ hsh _
    have hnone := hshare (u.ref.dom c)
    rw [hnone] at hsh
    cases hsh
  · intro k state label _ _ _ _ _ i c n _ _ _ _ hsh _
    have hnone := hshare ((state i).ref.dom c)
    rw [hnone] at hsh
    cases hsh

/-- Masked faults over A for `p0` are vacuous: it declares none. -/
theorem k3_faultsMasked {h : Hw} (k : Nat) (pt : Option Nat) :
    (M0.decl p0).faults = some (k, pt) →
      FaultsMasked (M0.execsA p0 h) (M0.decl p0).outside k pt := by
  intro hf
  rw [p0_decl_prob.2.1] at hf
  cases hf

/-- No choice draws at `p0`: it declares no random question. -/
theorem randomDraw_p0_none (ch : Choice) : randomDraw (M0.decl p0) ch.1 = none := by
  obtain ⟨-, -, hrandom, -, -, -, -, -, -⟩ := p0_decl_prob
  obtain ⟨eopt, st⟩ := ch
  cases eopt with
  | none => rfl
  | some e =>
      cases e with
      | act c r v d cell w => rfl
      | env r =>
          cases r <;> first
            | rfl
            | simp only [randomDraw, hrandom, ↓reduceIte]
      | spec c pc n cell w sc ds => rfl
      | noise cell w => rfl
      | glitch c pc r v cap => rfl

/-- The step taken at `p0` when a draw is filled is the adversary's pick, since nothing draws. -/
theorem withDraw_p0 (u : CSys) (ch : Choice) (d : Nat) :
    withDraw (M0.decl p0) u ch d = ch := by
  simp only [withDraw, randomDraw_p0_none ch]

/-- Every history a valid adversary reaches at `p0` keeps the invariant. -/
theorem reached_inv_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {A : Adversary} (hvalid : A.Valid (M0.code p0) (M0.decl p0) h (M0.init p0)) :
    ∀ {hist : List Choice}, Reached (M0.decl p0) (M0.init p0) A hist →
      P0Inv (lastState (M0.init p0) hist) := by
  intro hist hreach
  induction hreach with
  | nil => exact p0Inv_init
  | step d hd hreach ih =>
      rename_i hist0
      have hd0 : Drawable ((randomDraw (M0.decl p0) (A hist0).1).map fun r => r.2.2) d := by
        rw [randomDraw_p0_none]
        intro ws hws
        cases hws
      have hstep := hvalid hist0 d hreach hd0
      rw [withDraw_p0] at hstep
      have hlast : lastState (M0.init p0) (hist0 ++ [A hist0]) = (A hist0).2 := by
        simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.map_some, Option.getD_some]
      simp only [randomDraw_p0_none, Option.map_none]
      rw [hlast]
      rcases hstep with hstep | ⟨-, hstate⟩
      · exact (cstep_p0_class hf hc ih hstep).1
      · rw [hstate]
        exact ih

/-- A transient run of `p0` is determined by its script: the only instructions it can meet are
    the send and the jump, whose executions are unique, a choice that does not fit ends it, and
    every other choice is given by its head. -/
theorem transient_det_p0 {hw : Hw} {s : State} {c : Ctx} {tl done : List (Ctx × Nat)}
    {fw : List (Loc × Nat)} :
    ∀ {n : Nat} {l : Ctl} {w w' ds : Nat} {sc : List TChoice},
      Transient (M0.code p0) hw s c tl done fw n l w w' ds sc →
      ∀ {n2 w2' ds2 : Nat},
        Transient (M0.code p0) hw s c tl done fw n2 l w w2' ds2 sc →
        n = n2 ∧ w' = w2' ∧ ds = ds2 := by
  intro n l w w' ds sc h1
  induction h1 with
  | stop =>
      intro n2 w2' ds2 h2
      cases h2
      exact ⟨rfl, rfl, rfl⟩
  | step hinstr htrans hpass hnotclock hexec htail ih =>
      intro n2 w2' ds2 h2
      cases h2 with
      | step hinstr2 _ _ _ hexec2 htail2 =>
          obtain (⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩) := p0_code_instr_cases _ _ hinstr
          · obtain (⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩) :=
              p0_code_instr_cases _ _ hinstr2
            · cases hexec <;> cases hexec2
              obtain ⟨hn, hw, hd⟩ := ih htail2
              exact ⟨by rw [hn], hw, by rw [hd]⟩
            · have hcontra : False := by omega
              cases hcontra
            · have hcontra : False := by omega
              cases hcontra
          · obtain (⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩) :=
              p0_code_instr_cases _ _ hinstr2
            · have hcontra : False := by omega
              cases hcontra
            · cases hexec <;> cases hexec2
              obtain ⟨hn, hw, hd⟩ := ih htail2
              exact ⟨by rw [hn], hw, by rw [hd]⟩
            · have hcontra : False := by omega
              cases hcontra
          · obtain (⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩) :=
              p0_code_instr_cases _ _ hinstr2
            · have hcontra : False := by omega
              cases hcontra
            · have hcontra : False := by omega
              cases hcontra
            · cases hexec <;> cases hexec2
              obtain ⟨hn, hw, hd⟩ := ih htail2
              exact ⟨by rw [hn], hw, by rw [hd]⟩
      | clock hinstr2 _ _ _ _ =>
          exact (hnotclock _ (Option.some.inj (hinstr.symm.trans hinstr2))).elim
      | squash hnotfits2 =>
          exact (hnotfits2 ⟨_, hinstr, htrans, hpass⟩).elim
  | clock hinstr _ _ _ _ _ =>
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := p0_code_instr_cases _ _ hinstr <;> cases hi
  | stale idx hinstr _ _ _ _ =>
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := p0_code_instr_cases _ _ hinstr <;> cases hi
  | redirect pc' hcond htail ih =>
      intro n2 w2' ds2 h2
      cases h2 with
      | redirect _ _ htail2 => exact ih htail2
      | squash hnotfits2 => exact (hnotfits2 hcond).elim
  | forward idx hinstr _ _ _ _ =>
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := p0_code_instr_cases _ _ hinstr <;> cases hi
  | pass hinstr hpass _ _ =>
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := p0_code_instr_cases _ _ hinstr
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
  | alloc base hinstr _ _ =>
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := p0_code_instr_cases _ _ hinstr <;> cases hi
  | allocS base hinstr _ _ =>
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := p0_code_instr_cases _ _ hinstr <;> cases hi
  | allocP base hinstr _ _ =>
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := p0_code_instr_cases _ _ hinstr <;> cases hi
  | squash hnotfits =>
      intro n2 w2' ds2 h2
      cases h2 with
      | squash => exact ⟨rfl, rfl, rfl⟩
      | step hinstr2 htrans2 hpass2 _ _ _ => exact (hnotfits ⟨_, hinstr2, htrans2, hpass2⟩).elim
      | clock hinstr2 htrans2 hpass2 _ _ => exact (hnotfits ⟨_, hinstr2, htrans2, hpass2⟩).elim
      | stale idx2 hinstr2 hcond2 hbypass2 _ =>
          exact (hnotfits ⟨_, _, _, _, _, _, _, _, _, _, hinstr2, hbypass2, hcond2⟩).elim
      | redirect pc2 hcond2 _ => exact (hnotfits hcond2).elim
      | forward idx2 hinstr2 hfw2 hcond2 _ =>
          exact (hnotfits ⟨_, _, _, _, _, _, _, _, hinstr2, hfw2, hcond2⟩).elim
      | pass hinstr2 hpass2 _ => exact (hnotfits ⟨_, hinstr2, hpass2⟩).elim
      | alloc base2 hinstr2 _ =>
          exact (hnotfits (Or.inl ⟨_, _, _, _, _, _, _, hinstr2⟩)).elim
      | allocS base2 hinstr2 _ =>
          exact (hnotfits (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, hinstr2⟩))).elim
      | allocP base2 hinstr2 _ =>
          exact (hnotfits (Or.inr (Or.inr ⟨_, _, _, _, _, hinstr2⟩))).elim
      | current a2 hinstr2 hcond2 _ =>
          exact (hnotfits ⟨⟨_, _, _, _, _, _, hinstr2⟩, hcond2⟩).elim
  | current a hinstr _ _ _ =>
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := p0_code_instr_cases _ _ hinstr <;> cases hi

/-- Every step of `p0` shows in its pick at every level: `pickOf` never erases its event, since
    receipts carry label `0`, which flows everywhere. -/
theorem pickOf_ne_none_of_cstep_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) {e : Option CEv} {v : CSys}
    (hs : CStep (M0.code p0) (M0.decl p0) h u e v) (ℓ : Nat) :
    pickOf ℓ (e, v) ≠ none := by
  obtain ⟨-, hev, -⟩ := cstep_p0_class hf hc hu hs
  rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩) <;>
    intro hcontra <;>
    simp only [pickOf] at hcontra <;>
    (try split at hcontra) <;>
    cases hcontra

end Gabbro.Core.Goal
