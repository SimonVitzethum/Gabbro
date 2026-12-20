module

public import Core.Trusted.Proofs.K3.M1.Inout.ProbSecureA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Two valid adversaries for the ask-once family that make the same choices at every
    level pick literally alike on a common reached history. -/
theorem coupling_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (hstable : h.stableHw = true)
    {ℓ : Nat} {A A' : Adversary}
    (hvalid : A.Valid (M.code txt) (M.decl txt) h (M.init txt))
    (hvalid' : A'.Valid (M.code txt) (M.decl txt) h (M.init txt))
    (hsame : A.SameLow (M.decl txt) (M.init txt) ℓ (M.lowObs txt h ℓ) A') :
    ∀ {hist : List Choice}, Reached (M.decl txt) (M.init txt) A hist →
      Reached (M.decl txt) (M.init txt) A' hist → A hist = A' hist := by
  intro hist hr hr'
  have hu : InoutInv base (lastState (M.init txt) hist) :=
    reached_inv_inout F hf hc hstable hvalid hr
  have hpm := hsame hist hist hr hr' rfl
  have hd : Drawable ((randomDraw (M.decl txt) (A hist).1).map fun r => r.2.2) 0 := by
    rw [randomDraw_inout_none F]
    intro ws hws
    cases hws
  have hd' : Drawable ((randomDraw (M.decl txt) (A' hist).1).map fun r => r.2.2) 0 := by
    rw [randomDraw_inout_none F]
    intro ws hws
    cases hws
  have hs1 := hvalid hist 0 hr hd
  have hs2 := hvalid' hist 0 hr' hd'
  rw [withDraw_inout F] at hs1 hs2
  exact choice_eq_of_pickMatch_inout F hf hc hstable ℓ hu hs1 hs2 hpm

/-- Probabilistic noninterference over A for the ask-once family: nothing draws, and
    on a common reached history the two adversaries pick alike, so their expectations
    over the observation agree at every depth. -/
theorem k3m1_inoutFam_probNoninterferent {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (hstable : h.stableHw = true)
    (ℓ : Nat) :
    ProbNoninterferent (M.code txt) (M.decl txt) h (M.init txt) ℓ (M.lowObs txt h ℓ) := by
  classical
  intro A A' hvalid hvalid' _ _ hsame k T
  have key : ∀ (n : Nat) (hist : List Choice),
      Reached (M.decl txt) (M.init txt) A hist → Reached (M.decl txt) (M.init txt) A' hist →
      expOfG (fun _ ch => (randomDraw (M.decl txt) ch.1).map fun r => r.2.2)
          (fun hist ch d => withDraw (M.decl txt) (lastState (M.init txt) hist) ch d) A
          (fun hh => if T (M.lowObs txt h ℓ hh) then 1 else 0) n hist =
        expOfG (fun _ ch => (randomDraw (M.decl txt) ch.1).map fun r => r.2.2)
          (fun hist ch d => withDraw (M.decl txt) (lastState (M.init txt) hist) ch d) A'
          (fun hh => if T (M.lowObs txt h ℓ hh) then 1 else 0) n hist := by
    intro n
    induction n with
    | zero =>
        intro hist _ _
        rfl
    | succ n ih =>
        intro hist hr hr'
        have hA : A hist = A' hist := coupling_inout F hf hc hstable hvalid hvalid' hsame hr hr'
        have hrnd : (randomDraw (M.decl txt) (A hist).1).map (fun r => r.2.2) = none := by
          rw [randomDraw_inout_none F]
          rfl
        have hrnd' : (randomDraw (M.decl txt) (A' hist).1).map (fun r => r.2.2) = none := by
          rw [randomDraw_inout_none F]
          rfl
        have hstep_reach : Reached (M.decl txt) (M.init txt) A (hist ++ [A hist]) := by
          have h1 : (hist ++ [match (randomDraw (M.decl txt) (A hist).1).map
                (fun r => r.2.2) with
              | some _ => withDraw (M.decl txt) (lastState (M.init txt) hist) (A hist) 0
              | none => A hist]) = hist ++ [A hist] := by
            rw [hrnd]
          rw [← h1]
          exact ReachedG.step 0 (by
            show Drawable ((randomDraw (M.decl txt) (A hist).1).map fun r => r.2.2) 0
            rw [hrnd]
            intro ws hws
            cases hws) hr
        have hstep_reach' : Reached (M.decl txt) (M.init txt) A' (hist ++ [A' hist]) := by
          have h1 : (hist ++ [match (randomDraw (M.decl txt) (A' hist).1).map
                (fun r => r.2.2) with
              | some _ => withDraw (M.decl txt) (lastState (M.init txt) hist) (A' hist) 0
              | none => A' hist]) = hist ++ [A' hist] := by
            rw [hrnd']
          rw [← h1]
          exact ReachedG.step 0 (by
            show Drawable ((randomDraw (M.decl txt) (A' hist).1).map fun r => r.2.2) 0
            rw [hrnd']
            intro ws hws
            cases hws) hr'
        simp only [expOfG, hrnd, hrnd', hA]
        apply ih
        · rwa [hA] at hstep_reach
        · exact hstep_reach'
  exact key k [] ReachedG.nil ReachedG.nil

/-- Probabilistic noninterference over A at `p_inout`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_inout_probNoninterferent {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_inout h → h.faults = false → h.cpuFaults = false → ∀ ℓ,
    ProbNoninterferent (M.code p_inout) (M.decl p_inout) h (M.init p_inout) ℓ
      (M.lowObs p_inout h ℓ) :=
  fun h hrows hf hc ℓ => k3m1_inoutFam_probNoninterferent (inoutFacts_p_inout hE) hf hc
    (hrows.1 29 (by
      show 29 ∈ rowsOfText p_inout
      simp only [rowsOfText]
      exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))) ℓ


end Gabbro.Core.Goal.M1.Inout
