module

public import Core.Trusted.Proofs.K3.S.ProgressS

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Step determinism for the probabilistic leg on S (assignment A8): transient runs of the image
  of `p0` show a determined observation, and two steps of the image from one invariant state
  with the same view at any level are the same step to the same successor. The only instructions
  are moves and the jump back, whose execution is functional; transient choices that do not fit
  end the run (`squash`), which the fitting conditions of the proper choices exclude.
-/

/-- A transient run whose first choice fits shows a fitting first choice or ends empty. -/
theorem transient_fits_or_nil {hw : S.SHw} {samp : Option Nat → S.Src → Option Nat} {start : Nat}
    {t : S.Thread} {m : S.Bytes} {ch : S.SpecStep} {sc : List S.SpecStep}
    {obs : List (Nat × Nat × Nat)}
    (h : S.Transient (M0.simage p0).code hw samp start t m (ch :: sc) obs) :
    ch.Fits (M0.simage p0).code hw samp start t m ∨ obs = [] := by
  cases h with
  | exec hcode henc hlf hne hmac hexec _ => exact Or.inl ⟨_, _, _, hcode, henc, hlf, hne, hmac, hexec⟩
  | redirect hspec _ => exact Or.inl hspec
  | sls hcode _ => exact Or.inl ⟨_, hcode⟩
  | branch hcode htgt _ => exact Or.inl ⟨_, _, hcode, htgt⟩
  | bypass nb hdoit hcode henc _ => exact Or.inl ⟨hdoit, _, _, hcode, henc⟩
  | skip hcode _ => exact Or.inl hcode
  | sample src v hcode henc hv hsamp _ => exact Or.inl (Or.inl ⟨_, _, v, hcode, henc, hv, hsamp⟩)
  | xchgBuf hcode henc _ => exact Or.inl ⟨_, _, hcode, henc⟩
  | cmpxchgBuf hcode henc _ => exact Or.inl ⟨_, _, hcode, henc⟩
  | clflush hcode henc _ => exact Or.inl ⟨_, hcode, henc⟩
  | divFault qs vs q v hcode hnc hq hv hqsamp hvsamp _ =>
      exact Or.inl ⟨_, q, v, hcode, hnc, hq, hv, hqsamp, hvsamp⟩
  | pastCall hcode _ => exact Or.inl hcode
  | squash _ => exact Or.inr rfl
  | xchgSample src v hcode henc hv hsamp _ =>
      exact Or.inl (Or.inr ⟨_, _, v, Or.inl hcode, henc, hv, hsamp⟩)
  | cmpxchgSample src v hcode henc hv hsamp _ =>
      exact Or.inl (Or.inr ⟨_, _, v, Or.inr hcode, henc, hv, hsamp⟩)

/-- Transient runs of the image of `p0` along one script show one observation. -/
theorem transient_det {hw : S.SHw} {samp : Option Nat → S.Src → Option Nat} {start : Nat}
    {t : S.Thread} {m : S.Bytes} {sc : List S.SpecStep} {obs obs' : List (Nat × Nat × Nat)} :
    ∀ {t : S.Thread} {m : S.Bytes} {sc : List S.SpecStep} {obs : List (Nat × Nat × Nat)},
      S.Transient (M0.simage p0).code hw samp start t m sc obs →
      ∀ {obs' : List (Nat × Nat × Nat)},
        S.Transient (M0.simage p0).code hw samp start t m sc obs' → obs = obs' := by
  intro t m sc obs h1
  induction h1 with
  | stop t m =>
      intro obs' h2
      cases h2
      rfl
  | exec hcode henc hlf hne hmac hexec _ ih =>
      rename_i t1 t1' m1' i1 sc1 rest1
      intro obs' h2
      cases h2 with
      | exec hcode2 henc2 hlf2 hne2 hmac2 hexec2 h2rest =>
          rw [hcode] at hcode2
          cases hcode2
          obtain (⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ |
            ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩) := p0_simage_code_cases _ _ hcode
          · cases hexec
            cases hexec2
            rw [ih h2rest]
          · cases hexec
            cases hexec2
            rw [ih h2rest]
          · cases hexec
            cases hexec2
            rw [ih h2rest]
          · cases hexec
            cases hexec2
            rw [ih h2rest]
          · cases hexec
            cases hexec2
            rw [ih h2rest]
          · cases hexec
            cases hexec2
            rw [ih h2rest]
          · cases hexec
          · cases hexec
            cases hexec2
            rw [ih h2rest]
      | squash hnot => exact (hnot ⟨_, _, _, hcode, henc, hlf, hne, hmac, hexec⟩).elim
  | redirect hspec _ ih =>
      intro obs' h2
      cases h2 with
      | redirect hspec2 h2rest => exact ih h2rest
      | squash hnot => exact (hnot hspec).elim
  | sls hcode _ ih =>
      intro obs' h2
      cases h2 with
      | sls hcode2 h2rest => exact ih h2rest
      | squash hnot => exact (hnot ⟨_, hcode⟩).elim
  | branch hcode htgt _ ih =>
      rename_i t1 cc1 k1 target1 sc1 rest1
      intro obs' h2
      cases h2 with
      | branch hcode2 htgt2 h2rest =>
          rw [hcode] at hcode2
          cases hcode2
          rw [ih h2rest]
      | squash hnot => exact (hnot ⟨_, _, hcode, htgt⟩).elim
  | bypass nb hdoit hcode henc _ ih =>
      rename_i t1 d1 o1 sc1 rest1
      intro obs' h2
      cases h2 with
      | bypass nb2 hdoit2 hcode2 henc2 h2rest =>
          rw [hcode] at hcode2
          cases hcode2
          rw [ih h2rest]
      | squash hnot => exact (hnot ⟨hdoit, _, _, hcode, henc⟩).elim
  | skip hcode _ ih =>
      intro obs' h2
      cases h2 with
      | skip hcode2 h2rest => exact ih h2rest
      | squash hnot => exact (hnot hcode).elim
  | sample src v hcode henc hv hsamp _ ih =>
      rename_i t1 d1 o1 sc1 rest1
      intro obs' h2
      cases h2 with
      | sample src2 v2 hcode2 henc2 hv2 hsamp2 h2rest =>
          rw [hcode] at hcode2
          cases hcode2
          rw [hsamp] at hsamp2
          cases hsamp2
          rw [ih h2rest]
      | xchgSample src2 v2 hcode2 henc2 hv2 hsamp2 h2rest =>
          rw [hcode] at hcode2
          cases hcode2
      | cmpxchgSample src2 v2 hcode2 henc2 hv2 hsamp2 h2rest =>
          rw [hcode] at hcode2
          cases hcode2
      | squash hnot => exact (hnot (Or.inl ⟨_, _, v, hcode, henc, hv, hsamp⟩)).elim
  | xchgBuf hcode henc _ ih =>
      rename_i t1 o1 r1 sc1 rest1
      intro obs' h2
      cases h2 with
      | xchgBuf hcode2 henc2 h2rest =>
          rw [hcode] at hcode2
          cases hcode2
          rw [ih h2rest]
      | squash hnot => exact (hnot ⟨_, _, hcode, henc⟩).elim
  | cmpxchgBuf hcode henc _ ih =>
      rename_i t1 o1 r1 sc1 rest1
      intro obs' h2
      cases h2 with
      | cmpxchgBuf hcode2 henc2 h2rest =>
          rw [hcode] at hcode2
          cases hcode2
          rw [ih h2rest]
      | squash hnot => exact (hnot ⟨_, _, hcode, henc⟩).elim
  | clflush hcode henc _ ih =>
      rename_i t1 o1 sc1 rest1
      intro obs' h2
      cases h2 with
      | clflush hcode2 henc2 h2rest =>
          rw [hcode] at hcode2
          cases hcode2
          rw [ih h2rest]
      | squash hnot => exact (hnot ⟨_, hcode, henc⟩).elim
  | divFault qs vs q v hcode hnc hq hv hqsamp hvsamp _ ih =>
      rename_i t1 r1 sc1 rest1
      intro obs' h2
      cases h2 with
      | divFault qs2 vs2 q2 v2 hcode2 hnc2 hq2 hv2 hqsamp2 hvsamp2 h2rest =>
          rw [hcode] at hcode2
          cases hcode2
          rw [hqsamp] at hqsamp2
          cases hqsamp2
          rw [hvsamp] at hvsamp2
          cases hvsamp2
          rw [ih h2rest]
      | squash hnot => exact (hnot ⟨_, q, v, hcode, hnc, hq, hv, hqsamp, hvsamp⟩).elim
  | pastCall hcode _ ih =>
      intro obs' h2
      cases h2 with
      | pastCall hcode2 h2rest => exact ih h2rest
      | squash hnot => exact (hnot hcode).elim
  | squash hnot =>
      intro obs' h2
      rcases transient_fits_or_nil h2 with hfits | hnil
      · exact (hnot hfits).elim
      · rw [hnil]
  | xchgSample src v hcode henc hv hsamp _ ih =>
      rename_i t1 o1 r1 sc1 rest1
      intro obs' h2
      cases h2 with
      | sample src2 v2 hcode2 henc2 hv2 hsamp2 h2rest =>
          rw [hcode] at hcode2
          cases hcode2
      | xchgSample src2 v2 hcode2 henc2 hv2 hsamp2 h2rest =>
          rw [hcode] at hcode2
          cases hcode2
          rw [hsamp] at hsamp2
          cases hsamp2
          rw [ih h2rest]
      | cmpxchgSample src2 v2 hcode2 henc2 hv2 hsamp2 h2rest =>
          rw [hcode] at hcode2
          cases hcode2
      | squash hnot => exact (hnot (Or.inr ⟨_, _, v, Or.inl hcode, henc, hv, hsamp⟩)).elim
  | cmpxchgSample src v hcode henc hv hsamp _ ih =>
      rename_i t1 o1 r1 sc1 rest1
      intro obs' h2
      cases h2 with
      | sample src2 v2 hcode2 henc2 hv2 hsamp2 h2rest =>
          rw [hcode] at hcode2
          cases hcode2
      | cmpxchgSample src2 v2 hcode2 henc2 hv2 hsamp2 h2rest =>
          rw [hcode] at hcode2
          cases hcode2
          rw [hsamp] at hsamp2
          cases hsamp2
          rw [ih h2rest]
      | xchgSample src2 v2 hcode2 henc2 hv2 hsamp2 h2rest =>
          rw [hcode] at hcode2
          cases hcode2
      | squash hnot => exact (hnot (Or.inr ⟨_, _, v, Or.inr hcode, henc, hv, hsamp⟩)).elim


end Gabbro.Core.Goal
