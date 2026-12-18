module

public import Core.Trusted.Proofs.K3.M1.Inout.SecureProbA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Probabilistic noninterference over machine A for the ask-once family (assignment
  K3-W2): two valid adversaries that pick alike at every level on a common history
  pick literally alike, since every step from an invariant state is determined by its
  pick (acting steps by the instruction at the address, transient runs by their
  script, receipts at label `0` by their message); and nothing draws, so the
  expectation over a common history agrees by induction.
-/

/-- No choice draws in the ask-once family: it declares no random question. -/
theorem randomDraw_inout_none {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) (ch : Choice) : randomDraw (M.decl txt) ch.1 = none := by
  obtain ⟨eopt, st⟩ := ch
  cases eopt with
  | none => rfl
  | some e =>
      cases e with
      | act c r v d cell w => rfl
      | env r =>
          cases r <;> first
            | rfl
            | simp only [randomDraw, F.randomF, ↓reduceIte]
      | spec c pc n cell w sc ds => rfl
      | noise cell w => rfl
      | glitch c pc r v cap => rfl

/-- The step taken at the ask-once family when a draw is filled is the adversary's
    pick, since nothing draws. -/
theorem withDraw_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) (u : CSys) (ch : Choice) (d : Nat) :
    withDraw (M.decl txt) u ch d = ch := by
  simp only [withDraw, randomDraw_inout_none F ch]

/-- Every history a valid adversary reaches in the ask-once family keeps the
    invariant. -/
theorem reached_inv_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {A : Adversary} (hvalid : A.Valid (M.code txt) (M.decl txt) h (M.init txt)) :
    ∀ {hist : List Choice}, Reached (M.decl txt) (M.init txt) A hist →
      InoutInv base (lastState (M.init txt) hist) := by
  intro hist hreach
  induction hreach with
  | nil => exact inoutInv_init F
  | step d hd hreach ih =>
      rename_i hist0
      have hd0 : Drawable ((randomDraw (M.decl txt) (A hist0).1).map fun r => r.2.2) d := by
        rw [randomDraw_inout_none F]
        intro ws hws
        cases hws
      have hstep := hvalid hist0 d hreach hd0
      rw [withDraw_inout F] at hstep
      have hlast : lastState (M.init txt) (hist0 ++ [A hist0]) = (A hist0).2 := by
        simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.map_some, Option.getD_some]
      simp only [randomDraw_inout_none F, Option.map_none]
      rw [hlast]
      rcases hstep with hstep | ⟨-, hstate⟩
      · exact (cstep_inout_class F hf hc ih hstep).1
      · rw [hstate]
        exact ih

/-- A transient run of the ask-once family is determined by its script: the only
    instructions it can meet are the five body forms, whose executions are unique, a
    choice that does not fit ends it, and every other choice is given by its head. -/
theorem transient_det_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {hw : Hw} {s : State} {c : Ctx}
    {tl done : List (Ctx × Nat)} {fw : List (Loc × Nat)} :
    ∀ {n : Nat} {l : Ctl} {w w' ds : Nat} {sc : List TChoice},
      Transient (M.code txt) hw s c tl done fw n l w w' ds sc →
      ∀ {n2 w2' ds2 : Nat},
        Transient (M.code txt) hw s c tl done fw n2 l w w2' ds2 sc →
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
          rcases F.instrCases _ _ hinstr with ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ |
            ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ <;>
          rcases F.instrCases _ _ hinstr2 with ⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩ |
            ⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩ <;>
          first
            | (exfalso; omega)
            | (cases hexec <;> cases hexec2
               obtain ⟨hn, hw, hd⟩ := ih htail2
               exact ⟨by rw [hn], hw, by rw [hd]⟩)
      | clock hinstr2 _ _ _ _ =>
          exact (hnotclock _ (Option.some.inj (hinstr.symm.trans hinstr2))).elim
      | squash hnotfits2 =>
          exact (hnotfits2 ⟨_, hinstr, htrans, hpass⟩).elim
  | clock hinstr _ _ _ _ =>
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr <;>
        cases hi
  | stale idx hinstr _ _ _ _ =>
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr <;>
        cases hi
  | redirect pc' hcond htail ih =>
      intro n2 w2' ds2 h2
      cases h2 with
      | redirect _ _ htail2 => exact ih htail2
      | squash hnotfits2 => exact (hnotfits2 hcond).elim
  | forward idx hinstr _ _ _ _ =>
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr <;>
        cases hi
  | pass hinstr hpass _ _ =>
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
  | alloc base1 hinstr _ _ =>
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr <;>
        cases hi
  | allocS base1 hinstr _ _ =>
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr <;>
        cases hi
  | allocP base1 hinstr _ _ =>
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr <;>
        cases hi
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
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr <;>
        cases hi

/-- Every step of the ask-once family shows in its pick at every level: `pickOf`
    never erases its event, since receipts carry label `0`, which flows everywhere. -/
theorem pickOf_ne_none_of_cstep_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : InoutInv base u) {e : Option CEv} {v : CSys}
    (hs : CStep (M.code txt) (M.decl txt) h u e v) (ℓ : Nat) :
    pickOf ℓ (e, v) ≠ none := by
  obtain ⟨-, hev, -⟩ := cstep_inout_class F hf hc hu hs
  rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨vv, d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩) <;>
    intro hcontra <;>
    simp only [pickOf] at hcontra <;>
    (try split at hcontra) <;>
    cases hcontra

/-- Two choices of valid adversaries from one invariant state in the ask-once family
    that match at every level are literally the same choice. -/
theorem choice_eq_of_pickMatch_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) {u : CSys} (hu : InoutInv base u) {a b : Choice}
    (ha : CStepOrWait (M.code txt) (M.decl txt) h u a.1 a.2)
    (hb : CStepOrWait (M.code txt) (M.decl txt) h u b.1 b.2)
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
              have hc0 := inout_ctx_eq_zero hu fs1
              subst hc0
              obtain rfl : _ = _ := Option.some.inj (hinstr1.symm.trans hinstr2)
              obtain (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩) :=
                F.instrCases _ _ hinstr1 <;> (cases hexec1 <;> cases hexec2 <;> rfl)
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
              rcases outsideStep_inout_class F hf hu.1 hout1 with
                (⟨c1, m1, rfl, rfl, hla, -⟩ | rfl | ⟨l1, rfl⟩ | ⟨l3, rfl⟩) <;>
              rcases outsideStep_inout_class F hf hu.1 hout2 with
                (⟨c2, m2, rfl, rfl, hlb, -⟩ | rfl | ⟨l2, rfl⟩ | ⟨l4, rfl⟩)
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, hla, hlb, Flows, Nat.zero_and, ↓reduceIte,
                  Option.some.injEq, CEv.env.injEq, Step.recv.injEq] at hpe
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
                simp only [pickOf, hla, Flows, Nat.zero_and, ↓reduceIte, Option.some.injEq,
                  CEv.env.injEq, Step.drainDev.injEq, reduceCtorEq] at hpe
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
                simp only [pickOf, Option.some.injEq, CEv.env.injEq, Step.drainDev.injEq,
                  reduceCtorEq] at hpe
                cases hpe
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, hlb, Flows, Nat.zero_and, ↓reduceIte, Option.some.injEq,
                  CEv.env.injEq] at hpe
                cases hpe
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, Option.some.injEq, CEv.env.injEq] at hpe
                cases hpe
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, Option.some.injEq, CEv.env.injEq, Step.writeBack.injEq]
                  at hpe
                obtain rfl := hpe
                rfl
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, Option.some.injEq, CEv.env.injEq, Step.drainDev.injEq,
                  reduceCtorEq] at hpe
                cases hpe
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, hlb, Flows, Nat.zero_and, ↓reduceIte, Option.some.injEq,
                  CEv.env.injEq, Step.drainDev.injEq, reduceCtorEq] at hpe
                cases hpe
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, Option.some.injEq, CEv.env.injEq, Step.drainDev.injEq,
                  reduceCtorEq] at hpe
                cases hpe
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, Option.some.injEq, CEv.env.injEq, Step.drainDev.injEq,
                  reduceCtorEq] at hpe
                cases hpe
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, Option.some.injEq, CEv.env.injEq, Step.drainDev.injEq]
                  at hpe
                obtain rfl := hpe
                rfl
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
              rcases outsideStep_inout_class F hf hu.1 hout1 with
                (⟨c1, m1, rfl, rfl, hla, -⟩ | rfl | ⟨l1, rfl⟩ | ⟨l3, rfl⟩) <;>
              rcases outsideStep_inout_class F hf hu.1 hout2 with
                (⟨c2, m2, rfl, rfl, hlb, -⟩ | rfl | ⟨l2, rfl⟩ | ⟨l4, rfl⟩)
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, hla, hlb, Flows, Nat.zero_and, ↓reduceIte,
                  Option.some.injEq, CEv.env.injEq, Step.recv.injEq] at hpe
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
                simp only [pickOf, hla, Flows, Nat.zero_and, ↓reduceIte, Option.some.injEq,
                  CEv.env.injEq, Step.drainDev.injEq, reduceCtorEq] at hpe
                cases hpe
              · have hpe := hpick1 rfl rfl
                simp only [pickOf, hla, Flows, Nat.zero_and, ↓reduceIte, Option.some.injEq,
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
                simp only [pickOf, Option.some.injEq, CEv.env.injEq, Step.writeBack.injEq]
                  at hpe
                obtain rfl := hpe
                rfl
          | spec fa2 fo2 fs2 fe2 hpc2 hn2 htrans2 =>
              rcases outsideStep_inout_class F hf hu.1 hout1 with
                (⟨c1, m1, rfl, rfl, hla, -⟩ | rfl | ⟨l1, rfl⟩ | ⟨l3, rfl⟩) <;>
              (have hpe := hpick1 rfl rfl
               simp only [pickOf] at hpe
               (try split at hpe) <;> cases hpe)
          | noise ht2 =>
              rcases outsideStep_inout_class F hf hu.1 hout1 with
                (⟨c1, m1, rfl, rfl, hla, -⟩ | rfl | ⟨l1, rfl⟩ | ⟨l3, rfl⟩) <;>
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
              rcases outsideStep_inout_class F hf hu.1 hout2 with
                (⟨c2, m2, rfl, rfl, hlb, -⟩ | rfl | ⟨l2, rfl⟩ | ⟨l4, rfl⟩) <;>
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
              obtain ⟨hn, hw, hd⟩ := transient_det_inout F htrans1 htrans2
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
              rcases outsideStep_inout_class F hf hu.1 hout2 with
                (⟨c2, m2, rfl, rfl, hlb, -⟩ | rfl | ⟨l2, rfl⟩ | ⟨l4, rfl⟩) <;>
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
      exact (pickOf_ne_none_of_cstep_inout F hf hc hu hstepa ℓ hpa).elim
  · change ea = none at hea
    change va = u at hva
    subst hea
    rcases hb with hstepb | ⟨heb, hvb⟩
    · have hpe := hpick1 rfl rfl
      exact (pickOf_ne_none_of_cstep_inout F hf hc hu hstepb ℓ hpe.symm).elim
    · change eb = none at heb
      change vb = u at hvb
      subst heb
      rw [hva, hvb]

/-- Two valid adversaries for the ask-once family that make the same choices at every
    level pick literally alike on a common reached history. -/
theorem coupling_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {ℓ : Nat} {A A' : Adversary}
    (hvalid : A.Valid (M.code txt) (M.decl txt) h (M.init txt))
    (hvalid' : A'.Valid (M.code txt) (M.decl txt) h (M.init txt))
    (hsame : A.SameLow (M.decl txt) (M.init txt) ℓ (M.lowObs txt h ℓ) A') :
    ∀ {hist : List Choice}, Reached (M.decl txt) (M.init txt) A hist →
      Reached (M.decl txt) (M.init txt) A' hist → A hist = A' hist := by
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
  rw [withDraw_inout F] at hs1 hs2
  exact choice_eq_of_pickMatch_inout F hf hc ℓ hu hs1 hs2 hpm

/-- Probabilistic noninterference over A for the ask-once family: nothing draws, and
    on a common reached history the two adversaries pick alike, so their expectations
    over the observation agree at every depth. -/
theorem k3m1_inoutFam_probNoninterferent {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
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
        have hA : A hist = A' hist := coupling_inout F hf hc hvalid hvalid' hsame hr hr'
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
  fun h _ hf hc ℓ => k3m1_inoutFam_probNoninterferent (inoutFacts_p_inout hE) hf hc ℓ

end Gabbro.Core.Goal.M1.Inout
