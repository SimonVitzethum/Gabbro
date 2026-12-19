module

public import Core.Trusted.Proofs.K3.M1.F1.FamB3.ProbCoupleF1B
public import Core.Trusted.Proofs.K3.M1.F1.FamB.LegsB
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB3

open Gabbro.Core.Ref
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Axiomatic

/-!
  Probabilistic noninterference over machine B for a family program (assignment K3-W1d,
  part 2): nothing draws, and on coupled reached chains the two adversaries add
  executions with observationally equivalent zeroed partners and the same observation,
  so their observation probabilities agree at every depth. The five instances are the
  family programs at their heads, send labels and channels.
-/

/-- Probabilistic noninterference over B for a family program. -/
theorem f1_probNoninterferentB {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    (hdom0init : ∀ c, M.initDom p c = 0)
    (hrandom : ∀ q, (M.decl p).random q = []) (ℓ : Nat) :
    ProbNoninterferentB (M.execsB p h) (M.decl p) (M.initDom p) ℓ
      (M.lowObsB p h ℓ) h.freshRandom := by
  classical
  refine ⟨?_, ?_⟩
  · intro q ws hws hne
    rw [hrandom q] at hws
    exact absurd hws.symm hne
  · intro A A' hvalid hvalid' _ _ _ _ hsame k T
      have key : ∀ (n : Nat) (hs hs' : List Execution),
        ReachedBF h.freshRandom (M.decl p) (M.initDom p) A hs →
        ReachedBF h.freshRandom (M.decl p) (M.initDom p) A' hs' → ChainEqvZ (M.initDom p) ℓ hs hs' →
        expOfG (rndB (M.decl p) (M.initDom p)) (fillB (M.initDom p)) A
            (fun hh => if T (M.lowObsB p h ℓ hh) then 1 else 0) n hs =
          expOfG (rndB (M.decl p) (M.initDom p)) (fillB (M.initDom p)) A'
            (fun hh => if T (M.lowObsB p h ℓ hh) then 1 else 0) n hs' := by
      intro n
      induction n with
      | zero =>
          intro hs hs' hr hr' hchain
          have hobs := lowObsB_eq_of_chainEqvZ_f1 hInstr hentry hout hlabel hcpu hrandom
            hvalid hvalid' hr hr' hchain
          show (if T (M.lowObsB p h ℓ hs) then (1 : ℚ) else 0) =
            (if T (M.lowObsB p h ℓ hs') then (1 : ℚ) else 0)
          rw [hobs]
      | succ n ih =>
          intro hs hs' hr hr' hchain
          obtain ⟨-, hchain'⟩ := pick_couple_f1 hInstr hentry hout hlabel hcpu hdom0init
            hrandom hvalid hvalid' hsame hr hr' hchain
          have hrnd := rndB_none_f1 hrandom (M.initDom p) hs (A hs)
          have hrnd' := rndB_none_f1 hrandom (M.initDom p) hs' (A' hs')
          have hdraw : Drawable (rndBF h.freshRandom (M.decl p) (M.initDom p) hs (A hs)) 0 := by
            intro ws hw2
            rw [Gabbro.Core.Goal.M1.ProbFresh.rndBF_none_of hrandom] at hw2
            simp only [↓reduceCtorEq] at hw2
          have hdraw' : Drawable (rndBF h.freshRandom (M.decl p) (M.initDom p) hs' (A' hs')) 0 := by
            intro ws hw2
            rw [Gabbro.Core.Goal.M1.ProbFresh.rndBF_none_of hrandom] at hw2
            simp only [↓reduceCtorEq] at hw2
          have hreach1 : ReachedBF h.freshRandom (M.decl p) (M.initDom p) A (hs ++ [A hs]) := by
            have h1 : (hs ++ [match rndBF h.freshRandom (M.decl p) (M.initDom p) hs (A hs) with
                | some _ => fillBF h.freshRandom (M.initDom p) hs (A hs) 0 | none => A hs]) = hs ++ [A hs] := by
              simp only [Gabbro.Core.Goal.M1.ProbFresh.rndBF_none_of hrandom]
            rw [← h1]
            exact ReachedG.step 0 hdraw hr
          have hreach1' : ReachedBF h.freshRandom (M.decl p) (M.initDom p) A' (hs' ++ [A' hs']) := by
            have h1 : (hs' ++ [match rndBF h.freshRandom (M.decl p) (M.initDom p) hs' (A' hs') with
                | some _ => fillBF h.freshRandom (M.initDom p) hs' (A' hs') 0 | none => A' hs']) =
                hs' ++ [A' hs'] := by
              simp only [Gabbro.Core.Goal.M1.ProbFresh.rndBF_none_of hrandom]
            rw [← h1]
            exact ReachedG.step 0 hdraw' hr'
          simp only [expOfG, hrnd, hrnd']
          exact ih _ _ hreach1 hreach1' hchain'
    simp only [Gabbro.Core.Goal.M1.ProbFresh.probBF_eq_probB_of_noRandom hrandom]
    refine key k [] [] ReachedG.nil ReachedG.nil ⟨rfl, ?_⟩
    intro j
    exact ⟨rfl, fun _ => rfl, rfl, rfl, fun _ _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- The `ProbNoninterferentB` leg (LegsGoal:36-37, B part) at `p_det`. -/
theorem k3m1_pDet_probNoninterferentB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (_hrows : M.rowsHold p_det h) (_hf : h.faults = false)
    (hc : h.cpuFaults = false) (ℓ : Nat) :
    ProbNoninterferentB (M.execsB p_det h) (M.decl p_det) (M.initDom p_det) ℓ
      (M.lowObsB p_det h ℓ) h.freshRandom := by
  obtain ⟨ho, -, -, -, -, -, hrandom, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hdomtxt, hlab⟩ := pDet_declF1
  exact f1_probNoninterferentB (head := 4) (lbl := 0) (ch := 0) (qlab := fun _ => 0)
    (fun pc i hi => pDet_instr_cases hE hi) (pDet_entry hE) ho (fun q => hlab q) hc
    (fun c => hdomtxt c) hrandom ℓ

/-- The `ProbNoninterferentB` leg (LegsGoal:36-37, B part) at `p_fault`. -/
theorem k3m1_pFault_probNoninterferentB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (_hrows : M.rowsHold p_fault h) (_hf : h.faults = false)
    (hc : h.cpuFaults = false) (ℓ : Nat) :
    ProbNoninterferentB (M.execsB p_fault h) (M.decl p_fault) (M.initDom p_fault) ℓ
      (M.lowObsB p_fault h ℓ) h.freshRandom := by
  obtain ⟨ho, -, -, -, -, -, hrandom, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hdomtxt, hlab⟩ := pFault_declF1
  exact f1_probNoninterferentB (head := 3) (lbl := 0) (ch := 0) (qlab := fun _ => 0)
    (fun pc i hi => pFault_instr_cases hE hi) (pFault_entry hE) ho (fun q => hlab q) hc
    (fun c => hdomtxt c) hrandom ℓ

/-- The `ProbNoninterferentB` leg (LegsGoal:36-37, B part) at `p_share`. -/
theorem k3m1_pShare_probNoninterferentB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (_hrows : M.rowsHold p_share h) (_hf : h.faults = false)
    (hc : h.cpuFaults = false) (ℓ : Nat) :
    ProbNoninterferentB (M.execsB p_share h) (M.decl p_share) (M.initDom p_share) ℓ
      (M.lowObsB p_share h ℓ) h.freshRandom := by
  obtain ⟨ho, -, -, -, -, -, hrandom, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hdomtxt, hlab⟩ := pShare_declF1
  exact f1_probNoninterferentB (head := 4) (lbl := 0) (ch := 0) (qlab := fun _ => 0)
    (fun pc i hi => pShare_instr_cases hE hi) (pShare_entry hE) ho (fun q => hlab q) hc
    (fun c => hdomtxt c) hrandom ℓ

/-- The `ProbNoninterferentB` leg (LegsGoal:36-37, B part) at `p_secret`. -/
theorem k3m1_pSecret_probNoninterferentB {M : CodeModel}
    (hE : M.elaborate = elaborateText) {h : Hw} (_hrows : M.rowsHold p_secret h)
    (_hf : h.faults = false) (hc : h.cpuFaults = false) (ℓ : Nat) :
    ProbNoninterferentB (M.execsB p_secret h) (M.decl p_secret) (M.initDom p_secret) ℓ
      (M.lowObsB p_secret h ℓ) h.freshRandom := by
  obtain ⟨ho, -, -, -, -, -, hrandom, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hdomtxt, hlab⟩ := pSecret_declF1
  exact f1_probNoninterferentB (head := 4) (lbl := 0) (ch := 0)
    (qlab := fun q => if q = 0 then 1 else 0)
    (fun pc i hi => pSecret_instr_cases hE hi) (pSecret_entry hE) ho (fun q => hlab q) hc
    (fun c => hdomtxt c) hrandom ℓ

/-- The `ProbNoninterferentB` leg (LegsGoal:36-37, B part) at `p_blind`. -/
theorem k3m1_pBlind_probNoninterferentB {M : CodeModel}
    (hE : M.elaborate = elaborateText) {h : Hw} (_hrows : M.rowsHold p_blind h)
    (_hf : h.faults = false) (hc : h.cpuFaults = false) (ℓ : Nat) :
    ProbNoninterferentB (M.execsB p_blind h) (M.decl p_blind) (M.initDom p_blind) ℓ
      (M.lowObsB p_blind h ℓ) h.freshRandom := by
  obtain ⟨ho, -, -, -, -, -, hrandom, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hdomtxt, hlab⟩ := pBlind_declF1
  exact f1_probNoninterferentB (head := 7) (lbl := 1) (ch := 1) (qlab := fun _ => 0)
    (fun pc i hi => pBlind_instr_cases hE hi) (pBlind_entry hE) ho (fun q => hlab q) hc
    (fun c => hdomtxt c) hrandom ℓ

end Gabbro.Core.Goal.M1.FamB3
