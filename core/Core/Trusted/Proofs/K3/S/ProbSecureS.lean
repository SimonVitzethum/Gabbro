module

public import Core.Trusted.Proofs.K3.S.ViewStepS
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Probabilistic noninterference on S for the image of `p0` (assignment A8): no draw ever
  happens (`p0` declares no random question, and its only call is no input), every reached
  history keeps the invariant, and two valid adversaries that pick alike on equal views pick
  literally alike on a common reached history, by `viewS_inj`. Hence their observation
  probabilities agree at every depth.
-/

/-- No choice draws for the image of `p0`: it declares no random question. -/
theorem drawS_none (ch : S.SChoice) : S.drawS (M0.simage p0) ch = none := by
  have hrandom : ∀ q, (M0.simage p0).decl.random q = [] := by
    intro q
    rw [p0_simage_decl]
    exact p0_sdeclOf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q
  obtain ⟨eopt, st⟩ := ch
  cases eopt with
  | none => rfl
  | some e =>
      cases e with
      | call k n args r ps =>
          cases hinput : (M0.simage p0).io.input n args with
          | none => simp only [S.drawS, hinput]
          | some q =>
              simp only [S.drawS, hinput, hrandom q, ↓reduceIte]
      | _ => rfl

/-- Every reached history of a valid adversary for the image of `p0` keeps the invariant, and
    the adversary's next pick draws nothing. -/
theorem reached_inv {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {A : S.SAdversary} (hvalid : S.ValidSF (M0.simage p0) os hw A) :
    ∀ {h : List S.SChoice}, S.ReachedSF (M0.simage p0) os hw A h →
      p0Inv (S.lastS os h) ∧ S.drawS (M0.simage p0) (A h) = none := by
  intro h hreach
  induction hreach with
  | nil =>
      exact ⟨p0_inv_start os, drawS_none _⟩
  | step d hd hreach_h ih =>
      rename_i h
      obtain ⟨hw1, hw2⟩ := ih
      have hdf : S.drawSF (M0.simage p0) os (A h) = none := by
        cases hosf : os.freshRandom with
        | false => simp only [S.drawSF, hosf]
        | true => simp only [S.drawSF, hosf, hw2]
      have hpick : S.pickSF (M0.simage p0) os hw A h d = A h := by
        simp only [S.pickSF, hdf]
      have hvalid_step := hvalid.2 h d hreach_h hd
      rw [hpick] at hvalid_step
      rw [hdf]
      have hlast : S.lastS os (h ++ [A h]) = (A h).2 := by
        simp only [S.lastS, List.getLast?_append, List.getLast?_singleton]
        try rfl
      rw [hlast]
      refine ⟨?_, drawS_none _⟩
      rcases hvalid_step with ⟨-, hstate⟩ | ⟨e, -, hstep⟩
      · rw [hstate]
        exact hw1
      · exact (s_step_class hos hhw hw1 hstep).1

/-- The view of a present event is present. -/
theorem viewS_some_exists (img : S.SImage) (ℓ : Nat) (e : S.SEv) :
    ∃ x, S.viewS img ℓ (some e) = some x := by
  cases e with
  | exec k _ => exact ⟨SEv.exec k 0, rfl⟩
  | drain k _ => exact ⟨SEv.drain k ⟨0, []⟩, rfl⟩
  | call k n args r ps =>
      cases hinput : img.io.input n args with
      | none =>
          exact ⟨SEv.call k 0 [] r ps, by
            simp only [S.viewS, hinput, Option.isNone_none, ↓reduceIte]⟩
      | some q =>
          simp only [S.viewS, hinput, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
          split
          · exact ⟨SEv.call k 0 [q] r ps, by simp only [Option.toList_some]⟩
          · exact ⟨SEv.call k 0 [q] 0 (ps.map fun p => ⟨p.addr, []⟩), by
              simp only [Option.toList_some]⟩
  | flush k _ => exact ⟨SEv.flush k 0, rfl⟩
  | evict w => exact ⟨SEv.evict w, rfl⟩
  | crash => exact ⟨SEv.crash, rfl⟩
  | fault a v => exact ⟨SEv.fault a v, rfl⟩
  | glitch k r v => exact ⟨SEv.glitch k r v, rfl⟩
  | spec k sc _ => exact ⟨SEv.spec k sc [], rfl⟩
  | outside party a v =>
      simp only [S.viewS]
      split
      · exact ⟨SEv.outside party a v, rfl⟩
      · exact ⟨SEv.outside party a 0, rfl⟩
  | outsideRead party a => exact ⟨SEv.outsideRead party a, rfl⟩
  | sampled src _ => exact ⟨SEv.sampled src 0, rfl⟩
  | trap k => exact ⟨SEv.exec k 0, rfl⟩
  | stopNow j k => exact ⟨SEv.stopNow j k, rfl⟩
  | flushDone k _ => exact ⟨SEv.flushDone k 0, rfl⟩
  | wait k => exact ⟨SEv.wait k, rfl⟩
  | offer k n => exact ⟨SEv.offer k n, rfl⟩

/-- Two valid adversaries blind to each other pick literally alike on a common reached history. -/
theorem coupling {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {ℓ : Nat} {A A' : S.SAdversary}
    (hvalid : S.ValidSF (M0.simage p0) os hw A) (hvalid' : S.ValidSF (M0.simage p0) os hw A')
    (hblind : S.BlindSF (M0.simage p0) os hw ℓ A A') :
    ∀ {h : List S.SChoice}, S.ReachedSF (M0.simage p0) os hw A h →
      S.ReachedSF (M0.simage p0) os hw A' h → A h = A' h := by
  intro h hreach hreach'
  obtain ⟨hinv, -⟩ := reached_inv hos hhw hvalid hreach
  have hview := hblind h h hreach hreach' rfl rfl rfl
  have hdf : ∀ ch : S.SChoice, S.drawSF (M0.simage p0) os ch = none := by
    intro ch
    cases hosf : os.freshRandom with
    | false => simp only [S.drawSF, hosf]
    | true => simp only [S.drawSF, hosf, drawS_none]
  have hpick : S.pickSF (M0.simage p0) os hw A h 0 = A h := by
    simp only [S.pickSF, hdf]
  have hpick' : S.pickSF (M0.simage p0) os hw A' h 0 = A' h := by
    simp only [S.pickSF, hdf]
  have hdraw : Ref.Drawable (S.drawSF (M0.simage p0) os (A h)) 0 := by
    rw [hdf]
    intro ws hws
    cases hws
  have hdraw' : Ref.Drawable (S.drawSF (M0.simage p0) os (A' h)) 0 := by
    rw [hdf]
    intro ws hws
    cases hws
  have hstep_cases := hvalid.2 h 0 hreach hdraw
  have hstep'_cases := hvalid'.2 h 0 hreach' hdraw'
  rw [hpick] at hstep_cases
  rw [hpick'] at hstep'_cases
  rcases hstep_cases with ⟨hwait1, hstate1⟩ | ⟨e, hevent1, hstep1⟩ <;>
    rcases hstep'_cases with ⟨hwait2, hstate2⟩ | ⟨e', hevent2, hstep2⟩
  · exact Prod.ext (hwait1.trans hwait2.symm) (hstate1.trans hstate2.symm)
  · rw [hwait1, hevent2] at hview
    obtain ⟨x, hx⟩ := viewS_some_exists (M0.simage p0) ℓ e'
    have hnone : S.viewS (M0.simage p0) ℓ none = none := rfl
    rw [hnone, hx] at hview
    cases hview
  · rw [hevent1, hwait2] at hview
    obtain ⟨x, hx⟩ := viewS_some_exists (M0.simage p0) ℓ e
    have hnone : S.viewS (M0.simage p0) ℓ none = none := rfl
    rw [hx, hnone] at hview
    cases hview
  · rw [hevent1, hevent2] at hview
    have hveq := viewS_inj hos hhw hinv hstep1 hstep2 hview
    exact Prod.ext (hevent1.trans ((congrArg some hveq.1).trans hevent2.symm)) hveq.2

/-- Probabilistic noninterference on S for the image of `p0`. -/
theorem k3_s_probSecure {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) (ℓ : Nat) : S.ProbSecure (M0.simage p0) os hw ℓ := by
  classical
  have hrandom : ∀ q, (M0.simage p0).decl.random q = [] := by
    intro q
    rw [p0_simage_decl]
    exact p0_sdeclOf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q
  refine ⟨?_, ?_⟩
  · intro q ws hws hne
    rw [hrandom q] at hws
    exact absurd hws.symm hne
  · intro A A' hvalid hvalid' _ _ _ _ hblind k T
    have key : ∀ (n : Nat) (h : List S.SChoice),
      S.ReachedSF (M0.simage p0) os hw A h → S.ReachedSF (M0.simage p0) os hw A' h →
      expOfG (fun _ ch => S.drawS (M0.simage p0) ch) (S.fillS os hw) A
          (fun hh => if T (S.observe (M0.simage p0) hw ℓ (S.traceOf os hh),
            S.enabledSeenS (M0.simage p0) os hw hh) then 1 else 0) n h =
        expOfG (fun _ ch => S.drawS (M0.simage p0) ch) (S.fillS os hw) A'
          (fun hh => if T (S.observe (M0.simage p0) hw ℓ (S.traceOf os hh),
            S.enabledSeenS (M0.simage p0) os hw hh) then 1 else 0) n h := by
      intro n
      induction n with
      | zero =>
          intro h _ _
          rfl
      | succ n ih =>
          intro h hreach hreach'
          have hA : A h = A' h := coupling hos hhw hvalid hvalid' hblind hreach hreach'
          have hdf : ∀ ch : S.SChoice, S.drawSF (M0.simage p0) os ch = none :=
            fun ch => Gabbro.Core.Goal.M1.ProbFresh.drawSF_none_of hrandom ch
          have hdrawh : S.drawSF (M0.simage p0) os (A h) = none := hdf _
          have hdrawh' : S.drawSF (M0.simage p0) os (A' h) = none := hdf _
          have hstep_reach : S.ReachedSF (M0.simage p0) os hw A (h ++ [A h]) := by
            have h1 : (h ++ [match S.drawSF (M0.simage p0) os (A h) with
                | some _ => S.fillSF os hw h (A h) 0
                | none => A h]) = h ++ [A h] := by
              rw [hdrawh]
            rw [← h1]
            exact ReachedG.step 0 (by
              show Ref.Drawable (S.drawSF (M0.simage p0) os (A h)) 0
              rw [hdrawh]
              intro ws hws
              cases hws) hreach
          have hstep_reach' : S.ReachedSF (M0.simage p0) os hw A' (h ++ [A' h]) := by
            have h1 : (h ++ [match S.drawSF (M0.simage p0) os (A' h) with
                | some _ => S.fillSF os hw h (A' h) 0
                | none => A' h]) = h ++ [A' h] := by
              rw [hdrawh']
            rw [← h1]
            exact ReachedG.step 0 (by
              show Ref.Drawable (S.drawSF (M0.simage p0) os (A' h)) 0
              rw [hdrawh']
              intro ws hws
              cases hws) hreach'
          simp only [expOfG, show S.drawS (M0.simage p0) (A h) = none from drawS_none _,
            show S.drawS (M0.simage p0) (A' h) = none from drawS_none _, hA]
          apply ih
          · rwa [hA] at hstep_reach
          · exact hstep_reach'
    have hrandom : ∀ q, (M0.simage p0).decl.random q = [] := by
      intro q
      rw [p0_simage_decl]
      exact p0_sdeclOf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q
    simp only [Gabbro.Core.Goal.M1.ProbFresh.probSF_eq_probS_of_noRandom hrandom]
    exact key k [] ReachedG.nil ReachedG.nil

end Gabbro.Core.Goal
