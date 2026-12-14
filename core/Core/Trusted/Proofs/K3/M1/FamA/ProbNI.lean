module

public import Core.Trusted.Proofs.K3.M1.FamA.SecureA

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Probabilistic noninterference over machine A for the F1 family (assignment K3-W1a):
  two valid adversaries that pick alike at level `ℓ` on a common history pick
  alike up to secret receipt payloads, their successor states are paired, and nothing
  draws, so the expectations over the low observations agree at every depth.
-/

/-- No choice draws at F1: no question is random. -/
theorem f1_randomDraw_none {decl : Decl} (hrandom : ∀ q, decl.random q = [])
    (ch : Choice) : randomDraw decl ch.1 = none := by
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

/-- The step taken when a draw is filled is the adversary's pick, since nothing draws. -/
theorem f1_withDraw {decl : Decl} (hrandom : ∀ q, decl.random q = [])
    (u : CSys) (ch : Choice) (d : Nat) :
    withDraw decl u ch d = ch := by
  simp only [withDraw, f1_randomDraw_none hrandom ch, Option.map_none]

theorem f1_reached_inv {M : CodeModel} {p : String} {K Ls : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls)
    (hdom : ∀ c, domainsOfText p c = 0) (hdur : durableOfText p = none)
    (hrandom : ∀ q, (M.decl p).random q = [])
    {h : Hw} (hc : h.cpuFaults = false) {A : Adversary}
    (hvalid : A.Valid (M.code p) (M.decl p) h (M.init p)) :
    ∀ {hist : List Choice}, Reached (M.decl p) (M.init p) A hist →
      F1Inv (M.decl p) K (lastState (M.init p) hist) := by
  intro hist hreach
  induction hreach with
  | nil => exact f1Inv_init hF.entry hdom hdur
  | step d hd hreach ih =>
    rename_i hist0
    have hd0 : Drawable ((randomDraw (M.decl p) (A hist0).1).map fun r => r.2.2) d := by
      rw [f1_randomDraw_none hrandom]
      intro ws hws
      cases hws
    have hstep := hvalid hist0 d hreach hd0
    rw [f1_withDraw hrandom] at hstep
    have hlast : lastState (M.init p) (hist0 ++ [A hist0]) = (A hist0).2 := by
      simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.map_some, Option.getD_some]
    simp only [f1_randomDraw_none hrandom, Option.map_none]
    rw [hlast]
    rcases hstep with hstep | ⟨-, hstate⟩
    · exact (cstep_f1_class hF.cases hF.entry hF.outside hc ih hstep).1
    · rw [hstate]
      exact ih

/-- Every step of F1 shows in its pick at every level. -/
theorem f1_pickOf_ne_none {code : Code} {decl : Decl} {K Ls : Nat}
    (hF : F1Facts code decl K Ls) {h : Hw} (hc : h.cpuFaults = false)
    {u : CSys} (hu : F1Inv decl K u) {e : Option CEv} {v : CSys}
    (hs : CStep code decl h u e v) (ℓ : Nat) :
    pickOf ℓ (e, v) ≠ none := by
  obtain ⟨-, hev, -⟩ := cstep_f1_class hF.cases hF.entry hF.outside hc hu hs
  rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨l, rfl⟩ | ⟨l, v, rfl, -, -⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩) <;>
    intro hcontra <;>
    simp only [pickOf] at hcontra <;>
    (try split at hcontra) <;>
    cases hcontra

/-- A transient run of F1 is determined by its script, from either of two states: the only
    instructions it can meet are the send and the jump. -/
theorem f1_transient_det {code : Code} {decl : Decl} {K Ls : Nat}
    (hF : F1Facts code decl K Ls) {h : Hw} {s s' : State} {c : Ctx}
    {tl done : List (Ctx × Nat)} {fw : List (Loc × Nat)} :
    ∀ {n : Nat} {l : Ctl} {w w' ds : Nat} {sc : List TChoice},
      Transient code h s c tl done fw n l w w' ds sc →
      ∀ {n2 w2' ds2 : Nat},
        Transient code h s' c tl done fw n2 l w w2' ds2 sc →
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
          obtain (⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩) := hF.cases _ _ hinstr
          · obtain (⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩) := hF.cases _ _ hinstr2
            · cases hexec <;> cases hexec2
              obtain ⟨hn, hw, hd⟩ := ih htail2
              exact ⟨by rw [hn], hw, by rw [hd]⟩
            · omega
          · obtain (⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩) := hF.cases _ _ hinstr2
            · omega
            · cases hexec <;> cases hexec2
              obtain ⟨hn, hw, hd⟩ := ih htail2
              exact ⟨by rw [hn], hw, by rw [hd]⟩
      | clock hinstr2 _ _ _ _ =>
          exact (hnotclock _ (Option.some.inj (hinstr.symm.trans hinstr2))).elim
      | squash hnotfits =>
          exact (hnotfits ⟨_, hinstr, htrans, hpass⟩).elim
      | current a hinstr2 _ _ _ =>
          obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr2 <;> cases hc
  | clock hinstr _ _ _ _ =>
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | stale idx hinstr _ _ _ _ =>
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | redirect pc' hcond htail ih =>
      intro n2 w2' ds2 h2
      cases h2 with
      | redirect _ _ htail2 => exact ih htail2
      | squash hnotfits2 => exact (hnotfits2 hcond).elim
  | forward idx hinstr _ _ _ _ =>
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | pass hinstr hpass _ _ =>
      obtain (⟨-, rfl⟩ | ⟨-, rfl⟩) := hF.cases _ _ hinstr <;>
        simp only [Instr.passable, Bool.false_eq_true] at hpass
  | alloc base hinstr _ _ =>
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | allocS base hinstr _ _ =>
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc
  | squash hnotfits =>
      intro n2 w2' ds2 h2
      cases h2 with
      | squash => exact ⟨rfl, rfl, rfl⟩
      | step hinstr2 htrans2 hpass2 _ _ _ => exact (hnotfits ⟨_, hinstr2, htrans2, hpass2⟩).elim
      | clock hinstr2 _ _ _ _ =>
          obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr2 <;> cases hc
      | stale idx2 hinstr2 _ _ _ =>
          obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr2 <;> cases hc
      | redirect pc2 hcond2 _ => exact (hnotfits hcond2).elim
      | forward idx2 hinstr2 _ _ _ =>
          obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr2 <;> cases hc
      | pass hinstr2 hpass2 _ => exact (hnotfits ⟨_, hinstr2, hpass2⟩).elim
      | alloc base2 hinstr2 _ =>
          obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr2 <;> cases hc
      | allocS base2 hinstr2 _ =>
          obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr2 <;> cases hc
      | current a2 hinstr2 _ _ =>
          obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr2 <;> cases hc
  | current a hinstr _ _ _ =>
      obtain (⟨-, hc⟩ | ⟨-, hc⟩) := hF.cases _ _ hinstr <;> cases hc

end Gabbro.Core.Goal.M1.FamA
