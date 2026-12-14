module

public import Core.Trusted.Proofs.K3.M1.FamA.ChoiceA
public import Core.Trusted.Proofs.K3.M1.FamA.PairHistA

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Probabilistic noninterference over machine A for the F1 family (assignment K3-W1a):
  paired adversaries pick alike up to secret payloads at every history, nothing draws,
  so their expectations over the low observations agree at every depth.
-/

/-- Probabilistic noninterference over A for an F1 program. -/
theorem f1_probNoninterferent {M : CodeModel} {p : String} {K Ls : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls)
    (hdom : ∀ c, domainsOfText p c = 0) (hdur : durableOfText p = none)
    (hrandom : ∀ q, (M.decl p).random q = [])
    {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (ℓ : Nat) :
    ProbNoninterferent (M.code p) (M.decl p) h (M.init p) ℓ (M.lowObs p h ℓ) := by
  classical
  intro A A' hvalid hvalid' _ _ hsame k T
  have key : ∀ (n : Nat) (hist hist' : List Choice),
      Reached (M.decl p) (M.init p) A hist → Reached (M.decl p) (M.init p) A' hist' →
      F1PairHistProb (M.code p) (M.decl p) h K ℓ (M.init p) (M.init p) hist hist' →
      expOfG (fun _ ch => (randomDraw (M.decl p) ch.1).map fun r => r.2.2)
          (fun hist ch d => withDraw (M.decl p) (lastState (M.init p) hist) ch d) A
          (fun hh => if T (M.lowObs p h ℓ hh) then 1 else 0) n hist =
        expOfG (fun _ ch => (randomDraw (M.decl p) ch.1).map fun r => r.2.2)
          (fun hist ch d => withDraw (M.decl p) (lastState (M.init p) hist) ch d) A'
          (fun hh => if T (M.lowObs p h ℓ hh) then 1 else 0) n hist' := by
    intro n
    induction n with
    | zero =>
        intro hist hist' _ _ hp'
        simp only [expOfG, f1_pairHistProb_lowObs hF hdom hdur hc hp']
    | succ n ih =>
        intro hist hist' hr hr' hp'
        have hpair_end : F1Pair (F1ZeroMsg ℓ) (M.decl p) K
            (lastState (M.init p) hist) (lastState (M.init p) hist') := by
          rw [f1_lastState_endState, f1_lastState_endState]
          exact F1PairHistProb.end_pair hp'
        have hObs : M.lowObs p h ℓ hist = M.lowObs p h ℓ hist' :=
          f1_pairHistProb_lowObs hF hdom hdur hc hp'
        have hpm := hsame hist hist' hr hr' hObs
        have hd : Drawable ((randomDraw (M.decl p) (A hist).1).map fun r => r.2.2) 0 := by
          rw [f1_randomDraw_none hrandom]
          intro ws hws
          cases hws
        have hd' : Drawable ((randomDraw (M.decl p) (A' hist').1).map fun r => r.2.2) 0 := by
          rw [f1_randomDraw_none hrandom]
          intro ws hws
          cases hws
        have hs1 := hvalid hist 0 hr hd
        have hs2 := hvalid' hist' 0 hr' hd'
        rw [f1_withDraw hrandom] at hs1 hs2
        obtain ⟨hprobEv, hpair2⟩ := f1_choice_corrProb hF hc hf hpair_end hs1 hs2 hpm
        have hp'2 : F1PairHistProb (M.code p) (M.decl p) h K ℓ (M.init p) (M.init p)
            (hist ++ [A hist]) (hist' ++ [A' hist']) := by
          have hcons : F1PairHistProb (M.code p) (M.decl p) h K ℓ
              (F1EndState (M.init p) hist) (F1EndState (M.init p) hist')
              [A hist] [A' hist'] := by
            rw [f1_lastState_endState] at hs1 hs2
            rw [f1_lastState_endState, f1_lastState_endState] at hpair_end
            exact F1PairHistProb.cons hpair_end hs1 hs2 hprobEv hpair2
              (F1PairHistProb.nil hpair2)
          exact hp'.append hcons
        have hrnd : (randomDraw (M.decl p) (A hist).1).map (fun r => r.2.2) = none := by
          rw [f1_randomDraw_none hrandom]
          rfl
        have hrnd' : (randomDraw (M.decl p) (A' hist').1).map (fun r => r.2.2) = none := by
          rw [f1_randomDraw_none hrandom]
          rfl
        have hstep_reach : Reached (M.decl p) (M.init p) A (hist ++ [A hist]) := by
          have h1 : (hist ++ [match (randomDraw (M.decl p) (A hist).1).map (fun r => r.2.2) with
              | some _ => withDraw (M.decl p) (lastState (M.init p) hist) (A hist) 0
              | none => A hist]) = hist ++ [A hist] := by
            rw [hrnd]
          rw [← h1]
          exact ReachedG.step 0 (by
            show Drawable ((randomDraw (M.decl p) (A hist).1).map fun r => r.2.2) 0
            rw [hrnd]
            intro ws hws
            cases hws) hr
        have hstep_reach' : Reached (M.decl p) (M.init p) A' (hist' ++ [A' hist']) := by
          have h1 : (hist' ++ [match (randomDraw (M.decl p) (A' hist').1).map (fun r => r.2.2) with
              | some _ => withDraw (M.decl p) (lastState (M.init p) hist') (A' hist') 0
              | none => A' hist']) = hist' ++ [A' hist'] := by
            rw [hrnd']
          rw [← h1]
          exact ReachedG.step 0 (by
            show Drawable ((randomDraw (M.decl p) (A' hist').1).map fun r => r.2.2) 0
            rw [hrnd']
            intro ws hws
            cases hws) hr'
        simp only [expOfG, hrnd, hrnd', f1_withDraw hrandom]
        have hih := ih _ _ hstep_reach hstep_reach' hp'2
        simp only [f1_withDraw hrandom] at hih
        exact hih
  exact key k [] [] ReachedG.nil ReachedG.nil
    (F1PairHistProb.nil (f1Pair_self (f1Inv_init hF.entry hdom hdur)))

/-- The ProbNoninterferent leg for `p_det`. -/
theorem k3m1_p_det_probNoninterferent {M : CodeModel}
    (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_det h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) :
    ProbNoninterferent (M.code p_det) (M.decl p_det) h (M.init p_det) ℓ (M.lowObs p_det h ℓ) :=
  f1_probNoninterferent (f1Facts_mk hE pDet_devices pDet_instr pDet_entry pDet_declFacts.1)
    pDet_domains pDet_text.2.2.2.2 pDet_declFacts.2.2.2.2.2.2.2.2.2.1 hf hc ℓ

/-- The ProbNoninterferent leg for `p_fault`. -/
theorem k3m1_p_fault_probNoninterferent {M : CodeModel}
    (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_fault h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) :
    ProbNoninterferent (M.code p_fault) (M.decl p_fault) h (M.init p_fault) ℓ
      (M.lowObs p_fault h ℓ) :=
  f1_probNoninterferent (f1Facts_mk hE pFault_devices pFault_instr pFault_entry
    pFault_declFacts.1) pFault_domains pFault_text.2.2.2.2
    pFault_declFacts.2.2.2.2.2.2.2.2.2.1 hf hc ℓ

/-- The ProbNoninterferent leg for `p_share`. -/
theorem k3m1_p_share_probNoninterferent {M : CodeModel}
    (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_share h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) :
    ProbNoninterferent (M.code p_share) (M.decl p_share) h (M.init p_share) ℓ
      (M.lowObs p_share h ℓ) :=
  f1_probNoninterferent (f1Facts_mk hE pShare_devices pShare_instr pShare_entry
    pShare_declFacts.1) pShare_domains pShare_text.2.2.2.2
    pShare_declFacts.2.2.2.2.2.2.2.2.2.1 hf hc ℓ

/-- The ProbNoninterferent leg for `p_secret`. -/
theorem k3m1_p_secret_probNoninterferent {M : CodeModel}
    (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_secret h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) :
    ProbNoninterferent (M.code p_secret) (M.decl p_secret) h (M.init p_secret) ℓ
      (M.lowObs p_secret h ℓ) :=
  f1_probNoninterferent (f1Facts_mk hE pSecret_devices pSecret_instr pSecret_entry
    pSecret_declFacts.1) pSecret_domains pSecret_text.2.2.2.2
    pSecret_declFacts.2.2.2.2.2.2.2.2.2.1 hf hc ℓ

/-- The ProbNoninterferent leg for `p_blind`. -/
theorem k3m1_p_blind_probNoninterferent {M : CodeModel}
    (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_blind h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) :
    ProbNoninterferent (M.code p_blind) (M.decl p_blind) h (M.init p_blind) ℓ
      (M.lowObs p_blind h ℓ) :=
  f1_probNoninterferent (f1Facts_mk hE pBlind_devices pBlind_instr pBlind_entry
    pBlind_declFacts.1) pBlind_domains pBlind_text.2.2.2.2
    pBlind_declFacts.2.2.2.2.2.2.2.2.2.1 hf hc ℓ



end Gabbro.Core.Goal.M1.FamA
