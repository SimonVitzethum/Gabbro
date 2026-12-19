module

public import Core.Trusted.Proofs.K3.M1.Inout.ProbSecureA
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Two valid adversaries for the ask-once family that make the same choices at every
    level pick literally alike on a common reached history. -/
theorem coupling_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {ℓ : Nat} {A A' : Adversary}
    (hvalid : A.ValidF true (M.code txt) (M.decl txt) h (M.init txt))
    (hvalid' : A'.ValidF true (M.code txt) (M.decl txt) h (M.init txt))
    (hsame : A.SameLowF true (M.decl txt) (M.init txt) ℓ (M.lowObs txt h ℓ) A') :
    ∀ {hist : List Choice}, ReachedF true (M.decl txt) (M.init txt) A hist →
      ReachedF true (M.decl txt) (M.init txt) A' hist → A hist = A' hist := by
  intro hist hr hr'
  have hu : InoutInv base (lastState (M.init txt) hist) :=
    reached_inv_inout F hf hc hvalid hr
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
  rw [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, withDraw_inout F] at hs1 hs2
  exact choice_eq_of_pickMatch_inout F hf hc ℓ hu hs1 hs2 hpm

/-- Probabilistic noninterference over A for the ask-once family: nothing draws, and
    on a common reached history the two adversaries pick alike, so their expectations
    over the observation agree at every depth. -/
theorem k3m1_inoutFam_probNoninterferent {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) :
    ProbNoninterferent (M.code txt) (M.decl txt) h (M.init txt) ℓ (M.lowObs txt h ℓ) := by
  classical
  refine ⟨?_, ?_⟩
  · intro q ws hws hne
    rw [F.randomF q] at hws
    exact absurd hws.symm hne
  · intro A A' hvalid hvalid' _ _ _ _ hsame k T
    have hvalid : A.ValidF true (M.code txt) (M.decl txt) h (M.init txt) :=
      (Gabbro.Core.Goal.M1.ProbFresh.validF_congr_noRandom F.randomF h.freshRandom true
        (M.code txt) h (M.init txt) A).1 hvalid
    have hvalid' : A'.ValidF true (M.code txt) (M.decl txt) h (M.init txt) :=
      (Gabbro.Core.Goal.M1.ProbFresh.validF_congr_noRandom F.randomF h.freshRandom true
        (M.code txt) h (M.init txt) A').1 hvalid'
    have hsame : A.SameLowF true (M.decl txt) (M.init txt) ℓ (M.lowObs txt h ℓ) A' :=
      (Gabbro.Core.Goal.M1.ProbFresh.sameLowF_congr_noRandom F.randomF h.freshRandom true
        (M.init txt) ℓ (M.lowObs txt h ℓ) A A').1 hsame
    have key : ∀ (n : Nat) (hist : List Choice),
      ReachedF true (M.decl txt) (M.init txt) A hist → ReachedF true (M.decl txt) (M.init txt) A' hist →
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
          have hA : A hist = A' hist := coupling_inout F hf hc hvalid hvalid' hsame hr hr'
          have hrnd : (randomDraw (M.decl txt) (A hist).1).map (fun r => r.2.2) = none := by
            rw [randomDraw_inout_none F]
            rfl
          have hrnd' : (randomDraw (M.decl txt) (A' hist).1).map (fun r => r.2.2) = none := by
            rw [randomDraw_inout_none F]
            rfl
          have hstep_reach : ReachedF true (M.decl txt) (M.init txt) A (hist ++ [A hist]) := by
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
          have hstep_reach' : ReachedF true (M.decl txt) (M.init txt) A' (hist ++ [A' hist]) := by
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
    simp only [Gabbro.Core.Goal.M1.ProbFresh.probOfF_eq_probOf_of_noRandom F.randomF]
    exact key k [] ReachedG.nil ReachedG.nil

/-- Probabilistic noninterference over A at `p_inout`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_inout_probNoninterferent {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_inout h → h.faults = false → h.cpuFaults = false → ∀ ℓ,
    ProbNoninterferent (M.code p_inout) (M.decl p_inout) h (M.init p_inout) ℓ
      (M.lowObs p_inout h ℓ) :=
  fun h _ hf hc ℓ => k3m1_inoutFam_probNoninterferent (inoutFacts_p_inout hE) hf hc ℓ


end Gabbro.Core.Goal.M1.Inout
