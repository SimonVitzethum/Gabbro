module

public import Core.Trusted.Proofs.K3.A.ProbA
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Probabilistic noninterference over machine A for `p0` (assignment K3-A4a): two valid
  adversaries that pick alike at every level on a common history pick literally alike, since
  every step of `p0` from an invariant state is determined by its pick (acting steps by the
  instruction at the address, transient runs by their script, receipts at label `0` by their
  message); and nothing draws, so the expectation over a common history agrees by induction.
-/

/-- Two choices of valid adversaries from one invariant state at `p0` that match at every level
    are literally the same choice. -/
theorem choice_eq_of_pickMatch_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) {u : CSys} (hu : P0Inv u) {a b : Choice}
    (ha : CStepOrWait (M0.code p0) (M0.decl p0) h u a.1 a.2)
    (hb : CStepOrWait (M0.code p0) (M0.decl p0) h u b.1 b.2)
    (hpm : PickMatch ℓ a b) : a = b := by
  obtain ⟨ea, va⟩ := a
  obtain ⟨eb, vb⟩ := b
  obtain ⟨hact1, -, hgl1, hpick1, -⟩ := hpm
  rcases ha with hstepa | ⟨hea, hva⟩
  · rcases hb with hstepb | ⟨heb, hvb⟩
    · cases hstepa with
      | act fa1 fo1 fs1 fe1 hinstr1 hexec1 =>
          cases hstepb with
          | act fa2 fo2 fs2 fe2 hinstr2 hexec2 =>
              simp only [actOf] at hact1
              have hceq := Option.some.inj hact1
              subst hceq
              have hc0 := p0_ctx_eq_zero hu fs1
              subst hc0
              obtain (⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩) := p0_code_instr_cases _ _ hinstr1
              · obtain (⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩) := p0_code_instr_cases _ _ hinstr2
                · cases hexec1 <;> cases hexec2
                  rfl
                · have hcontra : False := by omega
                  cases hcontra
              · obtain (⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩) := p0_code_instr_cases _ _ hinstr2
                · have hcontra : False := by omega
                  cases hcontra
                · cases hexec1 <;> cases hexec2
                  rfl
          | env hout2 =>
              simp only [actOf] at hact1
              cases hact1
          | spec fa2 fo2 fs2 fe2 hpc2 hn2 htrans2 =>
              simp only [actOf] at hact1
              cases hact1
          | noise ht2 =>
              simp only [actOf] at hact1
              cases hact1
          | glitch fa2 cpu2 fo2 fs2 fe2 =>
              rw [hc] at cpu2
              cases cpu2
      | env hout1 =>
          cases hstepb with
          | act fa2 fo2 fs2 fe2 hinstr2 hexec2 =>
              simp only [actOf] at hact1
              cases hact1
          | env hout2 =>
              rcases outsideStep_p0_class hf hu.1 hout1 with
                (⟨c1, m1, rfl, rfl, hla, -⟩ | rfl | ⟨l1, rfl⟩) <;>
              rcases outsideStep_p0_class hf hu.1 hout2 with
                (⟨c2, m2, rfl, rfl, hlb, -⟩ | rfl | ⟨l2, rfl⟩)
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, hla, hlb, Flows, Nat.zero_and, ↓reduceIte, Option.some.injEq,
                  CEv.env.injEq, Step.recv.injEq] at hpe
                obtain ⟨-, rfl⟩ := hpe
                rfl
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, hla, Flows, Nat.zero_and, ↓reduceIte, Option.some.injEq,
                  CEv.env.injEq] at hpe
                cases hpe
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, hla, Flows, Nat.zero_and, ↓reduceIte, Option.some.injEq,
                  CEv.env.injEq] at hpe
                cases hpe
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, hlb, Flows, Nat.zero_and, ↓reduceIte, Option.some.injEq,
                  CEv.env.injEq] at hpe
                cases hpe
              · rfl
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, Option.some.injEq, CEv.env.injEq] at hpe
                cases hpe
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, hlb, Flows, Nat.zero_and, ↓reduceIte, Option.some.injEq,
                  CEv.env.injEq] at hpe
                cases hpe
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, Option.some.injEq, CEv.env.injEq] at hpe
                cases hpe
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, Option.some.injEq, CEv.env.injEq, Step.writeBack.injEq] at hpe
                obtain rfl := hpe
                rfl
          | spec fa2 fo2 fs2 fe2 hpc2 hn2 htrans2 =>
              rcases outsideStep_p0_class hf hu.1 hout1 with
                (⟨c1, m1, rfl, rfl, hla, -⟩ | rfl | ⟨l1, rfl⟩) <;>
              (have hpe := hpick1 rfl rfl
               simp only [pickOf] at hpe
               (try split at hpe) <;> cases hpe)
          | noise ht2 =>
              rcases outsideStep_p0_class hf hu.1 hout1 with
                (⟨c1, m1, rfl, rfl, hla, -⟩ | rfl | ⟨l1, rfl⟩) <;>
              (have hpe := hpick1 rfl rfl
               simp only [pickOf] at hpe
               (try split at hpe) <;> cases hpe)
          | glitch fa2 cpu2 fo2 fs2 fe2 =>
              rw [hc] at cpu2
              cases cpu2
      | spec fa1 fo1 fs1 fe1 hpc1 hn1 htrans1 =>
          cases hstepb with
          | act fa2 fo2 fs2 fe2 hinstr2 hexec2 =>
              simp only [actOf] at hact1
              cases hact1
          | env hout2 =>
              rcases outsideStep_p0_class hf hu.1 hout2 with
                (⟨c2, m2, rfl, rfl, hlb, -⟩ | rfl | ⟨l2, rfl⟩) <;>
              (have hpe := hpick1 rfl rfl
               simp only [pickOf] at hpe
               (try split at hpe) <;> cases hpe)
          | spec fa2 fo2 fs2 fe2 hpc2 hn2 htrans2 =>
              have hpe := hpick1 rfl rfl
              simp only [pickOf, Option.some.injEq, CEv.spec.injEq] at hpe
              obtain ⟨rfl, -, -, -, -, rfl, -⟩ := hpe
              rw [hpc1] at htrans1
              rw [hpc2] at htrans2
              rw [hpc1, hpc2]
              obtain ⟨hn, hw, hd⟩ := transient_det_p0 htrans1 htrans2
              subst hn
              subst hw
              subst hd
              rfl
          | noise ht2 =>
              have hpe := hpick1 rfl rfl
              simp only [pickOf, Option.some.injEq] at hpe
              cases hpe
          | glitch fa2 cpu2 fo2 fs2 fe2 =>
              rw [hc] at cpu2
              cases cpu2
      | noise ht1 =>
          cases hstepb with
          | act fa2 fo2 fs2 fe2 hinstr2 hexec2 =>
              simp only [actOf] at hact1
              cases hact1
          | env hout2 =>
              rcases outsideStep_p0_class hf hu.1 hout2 with
                (⟨c2, m2, rfl, rfl, hlb, -⟩ | rfl | ⟨l2, rfl⟩) <;>
              (have hpe := hpick1 rfl rfl
               simp only [pickOf] at hpe
               (try split at hpe) <;> cases hpe)
          | spec fa2 fo2 fs2 fe2 hpc2 hn2 htrans2 =>
              have hpe := hpick1 rfl rfl
              simp only [pickOf, Option.some.injEq] at hpe
              cases hpe
          | noise ht2 =>
              have hpe := hpick1 rfl rfl
              simp only [pickOf, Option.some.injEq, CEv.noise.injEq] at hpe
              obtain ⟨rfl, rfl⟩ := hpe
              rfl
          | glitch fa2 cpu2 fo2 fs2 fe2 =>
              rw [hc] at cpu2
              cases cpu2
      | glitch fa1 cpu1 fo1 fs1 fe1 =>
          rw [hc] at cpu1
          cases cpu1
    · change eb = none at heb
      change vb = u at hvb
      have hacta : actOf ea = none := by
        rw [hact1, heb]
        rfl
      have hgl : glitchOf ea = none := by
        rw [hgl1, heb]
        rfl
      have hpe := hpick1 hacta hgl
      have hpa : pickOf ℓ (ea, va) = none := by
        rw [hpe, heb]
        rfl
      exact (pickOf_ne_none_of_cstep_p0 hf hc hu hstepa ℓ hpa).elim
  · change ea = none at hea
    change va = u at hva
    subst hea
    rcases hb with hstepb | ⟨heb, hvb⟩
    · have hpe := hpick1 rfl rfl
      exact (pickOf_ne_none_of_cstep_p0 hf hc hu hstepb ℓ hpe.symm).elim
    · change eb = none at heb
      change vb = u at hvb
      subst heb
      rw [hva, hvb]

/-- Two valid adversaries for `p0` that make the same choices at every level pick literally
    alike on a common reached history. -/
theorem coupling_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) {ℓ : Nat}
    {A A' : Adversary}
    (hvalid : A.ValidF true (M0.code p0) (M0.decl p0) h (M0.init p0))
    (hvalid' : A'.ValidF true (M0.code p0) (M0.decl p0) h (M0.init p0))
    (hsame : A.SameLowF true (M0.decl p0) (M0.init p0) ℓ (M0.lowObs p0 h ℓ) A') :
    ∀ {hist : List Choice}, ReachedF true (M0.decl p0) (M0.init p0) A hist →
      ReachedF true (M0.decl p0) (M0.init p0) A' hist → A hist = A' hist := by
  intro hist hr hr'
  have hu : P0Inv (lastState (M0.init p0) hist) := reached_inv_p0 hf hc hvalid hr
  have hpm := hsame hist hist hr hr' rfl
  have hd : Drawable ((randomDraw (M0.decl p0) (A hist).1).map fun r => r.2.2) 0 := by
    rw [randomDraw_p0_none]
    intro ws hws
    cases hws
  have hd' : Drawable ((randomDraw (M0.decl p0) (A' hist).1).map fun r => r.2.2) 0 := by
    rw [randomDraw_p0_none]
    intro ws hws
    cases hws
  have hs1 := hvalid hist 0 hr hd
  have hs2 := hvalid' hist 0 hr' hd'
  rw [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true] at hs1 hs2
  rw [withDraw_p0] at hs1 hs2
  exact choice_eq_of_pickMatch_p0 hf hc ℓ hu hs1 hs2 hpm

/-- Probabilistic noninterference over A for `p0`: nothing draws, and on a common reached
    history the two adversaries pick alike, so their expectations over the observation agree
    at every depth. -/
theorem k3_probNoninterferent {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) :
    ProbNoninterferent (M0.code p0) (M0.decl p0) h (M0.init p0) ℓ (M0.lowObs p0 h ℓ) := by
  classical
  obtain ⟨-, -, hrandom, -, -, -, -, -, -⟩ := p0_decl_prob
  refine ⟨?_, ?_⟩
  · intro q ws hws hne
    rw [hrandom q] at hws
    exact absurd hws.symm hne
  · intro A A' hvalid hvalid' _ _ _ _ hsame k T
    have hvalid : A.ValidF true (M0.code p0) (M0.decl p0) h (M0.init p0) :=
      (Gabbro.Core.Goal.M1.ProbFresh.validF_congr_noRandom hrandom h.freshRandom true
        (M0.code p0) h (M0.init p0) A).1 hvalid
    have hvalid' : A'.ValidF true (M0.code p0) (M0.decl p0) h (M0.init p0) :=
      (Gabbro.Core.Goal.M1.ProbFresh.validF_congr_noRandom hrandom h.freshRandom true
        (M0.code p0) h (M0.init p0) A').1 hvalid'
    have hsame : A.SameLowF true (M0.decl p0) (M0.init p0) ℓ (M0.lowObs p0 h ℓ) A' :=
      (Gabbro.Core.Goal.M1.ProbFresh.sameLowF_congr_noRandom hrandom h.freshRandom true
        (M0.init p0) ℓ (M0.lowObs p0 h ℓ) A A').1 hsame
    have key : ∀ (n : Nat) (hist : List Choice),
        ReachedF true (M0.decl p0) (M0.init p0) A hist → ReachedF true (M0.decl p0) (M0.init p0) A' hist →
        expOfG (fun _ ch => (randomDraw (M0.decl p0) ch.1).map fun r => r.2.2)
            (fun hist ch d => withDraw (M0.decl p0) (lastState (M0.init p0) hist) ch d) A
            (fun hh => if T (M0.lowObs p0 h ℓ hh) then 1 else 0) n hist =
          expOfG (fun _ ch => (randomDraw (M0.decl p0) ch.1).map fun r => r.2.2)
            (fun hist ch d => withDraw (M0.decl p0) (lastState (M0.init p0) hist) ch d) A'
            (fun hh => if T (M0.lowObs p0 h ℓ hh) then 1 else 0) n hist := by
      intro n
      induction n with
      | zero =>
          intro hist _ _
          rfl
      | succ n ih =>
          intro hist hr hr'
          have hA : A hist = A' hist := coupling_p0 hf hc hvalid hvalid' hsame hr hr'
          have hrnd : (randomDraw (M0.decl p0) (A hist).1).map (fun r => r.2.2) = none := by
            rw [randomDraw_p0_none]
            rfl
          have hrnd' : (randomDraw (M0.decl p0) (A' hist).1).map (fun r => r.2.2) = none := by
            rw [randomDraw_p0_none]
            rfl
          have hstep_reach : ReachedF true (M0.decl p0) (M0.init p0) A (hist ++ [A hist]) := by
            have h1 : (hist ++ [match (randomDraw (M0.decl p0) (A hist).1).map (fun r => r.2.2) with
                | some _ => withDraw (M0.decl p0) (lastState (M0.init p0) hist) (A hist) 0
                | none => A hist]) = hist ++ [A hist] := by
              rw [hrnd]
            rw [← h1]
            exact ReachedG.step 0 (by
              show Drawable ((randomDraw (M0.decl p0) (A hist).1).map fun r => r.2.2) 0
              rw [hrnd]
              intro ws hws
              cases hws) hr
          have hstep_reach' : ReachedF true (M0.decl p0) (M0.init p0) A' (hist ++ [A' hist]) := by
            have h1 : (hist ++ [match (randomDraw (M0.decl p0) (A' hist).1).map (fun r => r.2.2) with
                | some _ => withDraw (M0.decl p0) (lastState (M0.init p0) hist) (A' hist) 0
                | none => A' hist]) = hist ++ [A' hist] := by
              rw [hrnd']
            rw [← h1]
            exact ReachedG.step 0 (by
              show Drawable ((randomDraw (M0.decl p0) (A' hist).1).map fun r => r.2.2) 0
              rw [hrnd']
              intro ws hws
              cases hws) hr'
          simp only [expOfG, hrnd, hrnd', hA]
          apply ih
          · rwa [hA] at hstep_reach
          · exact hstep_reach'
    simp only [Gabbro.Core.Goal.M1.ProbFresh.probOfF_eq_probOf_of_noRandom hrandom]
    exact key k [] ReachedG.nil ReachedG.nil

end Gabbro.Core.Goal
