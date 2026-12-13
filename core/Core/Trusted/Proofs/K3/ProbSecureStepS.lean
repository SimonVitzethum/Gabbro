module

public import Core.Trusted.Proofs.K3.ProgressS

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

/-- Two steps of the image of `p0` from one invariant state with the same view at any level are
    the same step to the same successor. -/
theorem viewS_inj {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {s : S.SState} {e e' : S.SEv} {s1 s2 : S.SState}
    (hinv : p0Inv s) (hstep : S.SStep (M0.simage p0).code os hw s e s1)
    (hstep' : S.SStep (M0.simage p0).code os hw s e' s2) {ℓ : Nat}
    (hv : S.viewS (M0.simage p0) ℓ (some e) = S.viewS (M0.simage p0) ℓ (some e')) :
    e = e' ∧ s1 = s2 := by
  obtain ⟨-, hclass⟩ := s_step_class hos hhw hinv hstep
  obtain ⟨-, hclass'⟩ := s_step_class hos hhw hinv hstep'
  cases e with
  | exec k rip =>
      cases e' with
      | exec k' rip' =>
          obtain ⟨hk0, hclass2⟩ := hclass
          obtain ⟨hk0', hclass2'⟩ := hclass'
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, -⟩ := hv
          subst hk0
          cases hstep with
          | exec hk1 hdone1 hblocked1 hcode1 henc1 hexec1 _ _ _ =>
              rename_i t1 t1' i1 m1'
              cases hstep' with
              | exec hk2 hdone2 hblocked2 hcode2 henc2 hexec2 _ _ _ =>
                  rename_i t2 t2' i2 m2'
                  rw [hk1] at hk2
                  simp only [Option.some.injEq] at hk2
                  subst hk2
                  rw [hcode1] at hcode2
                  cases hcode2
                  obtain (⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ |
                    ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩) :=
                    p0_simage_code_cases _ _ hcode1
                  · cases hexec1
                    cases hexec2
                    exact ⟨rfl, rfl⟩
                  · cases hexec1
                    cases hexec2
                    exact ⟨rfl, rfl⟩
                  · cases hexec1
                    cases hexec2
                    exact ⟨rfl, rfl⟩
                  · cases hexec1
                    cases hexec2
                    exact ⟨rfl, rfl⟩
                  · cases hexec1
                    cases hexec2
                    exact ⟨rfl, rfl⟩
                  · cases hexec1
                    cases hexec2
                    exact ⟨rfl, rfl⟩
                  · cases hexec1
                  · cases hexec1
                    cases hexec2
                    exact ⟨rfl, rfl⟩
      | call k' n' args' r' ps' =>
          obtain ⟨-, hn1, -, -, -, -, -⟩ := hclass'
          subst hn1
          have hin : (M0.simage p0).io.input 1 args' = none := congrFun p0_io_one.2.1 args'
          simp only [S.viewS, hin, Option.isNone_none, ↓reduceIte] at hv
          cases hv
      | spec k' sc' obs' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | sampled src' v' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | crash =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | outside party' a' v' =>
          simp only [S.viewS, p0_partyLabel_zero, Nat.zero_and, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | outsideRead party' a' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | evict w' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | drain k' p' =>
          simp only [sClassP0] at hclass'
      | flush k' a' =>
          simp only [sClassP0] at hclass'
      | fault a' v' =>
          simp only [sClassP0] at hclass'
      | glitch k' r' v' =>
          simp only [sClassP0] at hclass'
      | trap k' =>
          simp only [sClassP0] at hclass'
      | flushDone k' a' =>
          simp only [sClassP0] at hclass'
      | wait k' =>
          simp only [sClassP0] at hclass'
      | offer k' n' =>
          simp only [sClassP0] at hclass'
  | call k n args r ps =>
      cases e' with
      | exec k' rip' =>
          obtain ⟨-, hn1, -, -, -, -, -⟩ := hclass
          subst hn1
          have hin : (M0.simage p0).io.input 1 args = none := congrFun p0_io_one.2.1 args
          simp only [S.viewS, hin, Option.isNone_none, ↓reduceIte] at hv
          cases hv
      | call k' n' args' r' ps' =>
          obtain ⟨hk0, hn1, hps, -, -, -, -⟩ := hclass
          obtain ⟨hk0', hn1', hps', -, -, -, -⟩ := hclass'
          have hin : (M0.simage p0).io.input n args = none := by
            rw [hn1]
            exact congrFun p0_io_one.2.1 args
          have hin' : (M0.simage p0).io.input n' args' = none := by
            rw [hn1']
            exact congrFun p0_io_one.2.1 args'
          simp only [S.viewS, hin, hin', Option.isNone_none, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hv
          obtain ⟨rfl, -, rfl, rfl⟩ := hv
          subst hk0
          subst hps
          cases hstep with
          | call hk1 hdone1 hcode1 hstops1 hspawn1 hbuflim1 hblocks1 hrword1 hbytes1 hans1 =>
              rename_i t1
              cases hstep' with
              | call hk2 hdone2 hcode2 hstops2 hspawn2 hbuflim2 hblocks2 hrword2 hbytes2 hans2 =>
                  rename_i t2
                  rw [hk1] at hk2
                  simp only [Option.some.injEq] at hk2
                  subst hk2
                  exact ⟨rfl, rfl⟩
      | spec k' sc' obs' =>
          obtain ⟨-, hn1, -, -, -, -, -⟩ := hclass
          subst hn1
          have hin : (M0.simage p0).io.input 1 args = none := congrFun p0_io_one.2.1 args
          simp only [S.viewS, hin, Option.isNone_none, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hv
          cases hv
      | sampled src' v' =>
          obtain ⟨-, hn1, -, -, -, -, -⟩ := hclass
          subst hn1
          have hin : (M0.simage p0).io.input 1 args = none := congrFun p0_io_one.2.1 args
          simp only [S.viewS, hin, Option.isNone_none, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hv
          cases hv
      | crash =>
          obtain ⟨-, hn1, -, -, -, -, -⟩ := hclass
          subst hn1
          have hin : (M0.simage p0).io.input 1 args = none := congrFun p0_io_one.2.1 args
          simp only [S.viewS, hin, Option.isNone_none, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hv
          cases hv
      | outside party' a' v' =>
          obtain ⟨-, hn1, -, -, -, -, -⟩ := hclass
          subst hn1
          have hin : (M0.simage p0).io.input 1 args = none := congrFun p0_io_one.2.1 args
          simp only [S.viewS, hin, Option.isNone_none, p0_partyLabel_zero, Nat.zero_and,
            ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | outsideRead party' a' =>
          obtain ⟨-, hn1, -, -, -, -, -⟩ := hclass
          subst hn1
          have hin : (M0.simage p0).io.input 1 args = none := congrFun p0_io_one.2.1 args
          simp only [S.viewS, hin, Option.isNone_none, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hv
          cases hv
      | evict w' =>
          obtain ⟨-, hn1, -, -, -, -, -⟩ := hclass
          subst hn1
          have hin : (M0.simage p0).io.input 1 args = none := congrFun p0_io_one.2.1 args
          simp only [S.viewS, hin, Option.isNone_none, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hv
          cases hv
      | drain k' p' =>
          simp only [sClassP0] at hclass'
      | flush k' a' =>
          simp only [sClassP0] at hclass'
      | fault a' v' =>
          simp only [sClassP0] at hclass'
      | glitch k' r' v' =>
          simp only [sClassP0] at hclass'
      | trap k' =>
          simp only [sClassP0] at hclass'
      | flushDone k' a' =>
          simp only [sClassP0] at hclass'
      | wait k' =>
          simp only [sClassP0] at hclass'
      | offer k' n' =>
          simp only [sClassP0] at hclass'
  | spec k sc obs =>
      cases e' with
      | exec k' rip' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | call k' n' args' r' ps' =>
          obtain ⟨-, hn1, -, -, -, -, -⟩ := hclass'
          subst hn1
          have hin : (M0.simage p0).io.input 1 args' = none := congrFun p0_io_one.2.1 args'
          simp only [S.viewS, hin, Option.isNone_none, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hv
          cases hv
      | spec k' sc' obs' =>
          have hk0 : k = 0 := hclass
          have hk0' : k' = 0 := hclass'
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          subst hk0
          cases hstep with
          | spec hk1 hdone1 hblocked1 htrans1 =>
              rename_i t1
              cases hstep' with
              | spec hk2 hdone2 hblocked2 htrans2 =>
                  rename_i t2
                  rw [hk1] at hk2
                  simp only [Option.some.injEq] at hk2
                  subst hk2
                  have hobs : obs = obs' :=
                    transient_det (t := t1) (m := s.mem) (sc := sc) (obs := obs) (obs' := obs')
                      htrans1 htrans2
                  subst hobs
                  exact ⟨rfl, rfl⟩
      | sampled src' v' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | crash =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | outside party' a' v' =>
          simp only [S.viewS, p0_partyLabel_zero, Nat.zero_and, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | outsideRead party' a' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | evict w' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | drain k' p' =>
          simp only [sClassP0] at hclass'
      | flush k' a' =>
          simp only [sClassP0] at hclass'
      | fault a' v' =>
          simp only [sClassP0] at hclass'
      | glitch k' r' v' =>
          simp only [sClassP0] at hclass'
      | trap k' =>
          simp only [sClassP0] at hclass'
      | flushDone k' a' =>
          simp only [sClassP0] at hclass'
      | wait k' =>
          simp only [sClassP0] at hclass'
      | offer k' n' =>
          simp only [sClassP0] at hclass'
  | sampled src v =>
      cases e' with
      | exec k' rip' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | call k' n' args' r' ps' =>
          obtain ⟨-, hn1, -, -, -, -, -⟩ := hclass'
          subst hn1
          have hin : (M0.simage p0).io.input 1 args' = none := congrFun p0_io_one.2.1 args'
          simp only [S.viewS, hin, Option.isNone_none, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hv
          cases hv
      | spec k' sc' obs' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | sampled src' v' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, -⟩ := hv
          cases hstep with
          | sampled _ _ _ hsample1 =>
              cases hstep' with
              | sampled _ _ _ hsample2 =>
                  rw [hsample1] at hsample2
                  cases hsample2
                  exact ⟨rfl, rfl⟩
      | crash =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | outside party' a' v' =>
          simp only [S.viewS, p0_partyLabel_zero, Nat.zero_and, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | outsideRead party' a' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | evict w' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | drain k' p' =>
          simp only [sClassP0] at hclass'
      | flush k' a' =>
          simp only [sClassP0] at hclass'
      | fault a' v' =>
          simp only [sClassP0] at hclass'
      | glitch k' r' v' =>
          simp only [sClassP0] at hclass'
      | trap k' =>
          simp only [sClassP0] at hclass'
      | flushDone k' a' =>
          simp only [sClassP0] at hclass'
      | wait k' =>
          simp only [sClassP0] at hclass'
      | offer k' n' =>
          simp only [sClassP0] at hclass'
  | crash =>
      cases e' with
      | exec k' rip' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | call k' n' args' r' ps' =>
          obtain ⟨-, hn1, -, -, -, -, -⟩ := hclass'
          subst hn1
          have hin : (M0.simage p0).io.input 1 args' = none := congrFun p0_io_one.2.1 args'
          simp only [S.viewS, hin, Option.isNone_none, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hv
          cases hv
      | spec k' sc' obs' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | sampled src' v' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | crash =>
          cases hstep with
          | crash hcr1 =>
              cases hstep' with
              | crash hcr2 => exact ⟨rfl, rfl⟩
      | outside party' a' v' =>
          simp only [S.viewS, p0_partyLabel_zero, Nat.zero_and, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | outsideRead party' a' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | evict w' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | drain k' p' =>
          simp only [sClassP0] at hclass'
      | flush k' a' =>
          simp only [sClassP0] at hclass'
      | fault a' v' =>
          simp only [sClassP0] at hclass'
      | glitch k' r' v' =>
          simp only [sClassP0] at hclass'
      | trap k' =>
          simp only [sClassP0] at hclass'
      | flushDone k' a' =>
          simp only [sClassP0] at hclass'
      | wait k' =>
          simp only [sClassP0] at hclass'
      | offer k' n' =>
          simp only [sClassP0] at hclass'
  | outside party a v =>
      cases e' with
      | exec k' rip' =>
          simp only [S.viewS, p0_partyLabel_zero, Nat.zero_and, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | call k' n' args' r' ps' =>
          obtain ⟨-, hn1, -, -, -, -, -⟩ := hclass'
          subst hn1
          have hin : (M0.simage p0).io.input 1 args' = none := congrFun p0_io_one.2.1 args'
          simp only [S.viewS, hin, Option.isNone_none, p0_partyLabel_zero, Nat.zero_and,
            ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | spec k' sc' obs' =>
          simp only [S.viewS, p0_partyLabel_zero, Nat.zero_and, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | sampled src' v' =>
          simp only [S.viewS, p0_partyLabel_zero, Nat.zero_and, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | crash =>
          simp only [S.viewS, p0_partyLabel_zero, Nat.zero_and, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | outside party' a' v' =>
          simp only [S.viewS, p0_partyLabel_zero, Nat.zero_and, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, rfl, rfl⟩ := hv
          cases hstep with
          | outside hv1 =>
              cases hstep' with
              | outside hv2 => exact ⟨rfl, rfl⟩
      | outsideRead party' a' =>
          simp only [S.viewS, p0_partyLabel_zero, Nat.zero_and, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | evict w' =>
          simp only [S.viewS, p0_partyLabel_zero, Nat.zero_and, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | drain k' p' =>
          simp only [sClassP0] at hclass'
      | flush k' a' =>
          simp only [sClassP0] at hclass'
      | fault a' v' =>
          simp only [sClassP0] at hclass'
      | glitch k' r' v' =>
          simp only [sClassP0] at hclass'
      | trap k' =>
          simp only [sClassP0] at hclass'
      | flushDone k' a' =>
          simp only [sClassP0] at hclass'
      | wait k' =>
          simp only [sClassP0] at hclass'
      | offer k' n' =>
          simp only [sClassP0] at hclass'
  | outsideRead party a =>
      cases e' with
      | exec k' rip' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | call k' n' args' r' ps' =>
          obtain ⟨-, hn1, -, -, -, -, -⟩ := hclass'
          subst hn1
          have hin : (M0.simage p0).io.input 1 args' = none := congrFun p0_io_one.2.1 args'
          simp only [S.viewS, hin, Option.isNone_none, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hv
          cases hv
      | spec k' sc' obs' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | sampled src' v' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | crash =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | outside party' a' v' =>
          simp only [S.viewS, p0_partyLabel_zero, Nat.zero_and, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | outsideRead party' a' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          cases hstep with
          | outsideRead =>
              cases hstep' with
              | outsideRead => exact ⟨rfl, rfl⟩
      | evict w' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | drain k' p' =>
          simp only [sClassP0] at hclass'
      | flush k' a' =>
          simp only [sClassP0] at hclass'
      | fault a' v' =>
          simp only [sClassP0] at hclass'
      | glitch k' r' v' =>
          simp only [sClassP0] at hclass'
      | trap k' =>
          simp only [sClassP0] at hclass'
      | flushDone k' a' =>
          simp only [sClassP0] at hclass'
      | wait k' =>
          simp only [sClassP0] at hclass'
      | offer k' n' =>
          simp only [sClassP0] at hclass'
  | evict w =>
      cases e' with
      | exec k' rip' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | call k' n' args' r' ps' =>
          obtain ⟨-, hn1, -, -, -, -, -⟩ := hclass'
          subst hn1
          have hin : (M0.simage p0).io.input 1 args' = none := congrFun p0_io_one.2.1 args'
          simp only [S.viewS, hin, Option.isNone_none, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hv
          cases hv
      | spec k' sc' obs' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | sampled src' v' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | crash =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | outside party' a' v' =>
          simp only [S.viewS, p0_partyLabel_zero, Nat.zero_and, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | outsideRead party' a' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          cases hv
      | evict w' =>
          simp only [S.viewS, Option.some.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl⟩ := hv
          cases hstep with
          | evict =>
              cases hstep' with
              | evict => exact ⟨rfl, rfl⟩
      | drain k' p' =>
          simp only [sClassP0] at hclass'
      | flush k' a' =>
          simp only [sClassP0] at hclass'
      | fault a' v' =>
          simp only [sClassP0] at hclass'
      | glitch k' r' v' =>
          simp only [sClassP0] at hclass'
      | trap k' =>
          simp only [sClassP0] at hclass'
      | flushDone k' a' =>
          simp only [sClassP0] at hclass'
      | wait k' =>
          simp only [sClassP0] at hclass'
      | offer k' n' =>
          simp only [sClassP0] at hclass'
  | drain k p =>
      simp only [sClassP0] at hclass
  | flush k a =>
      simp only [sClassP0] at hclass
  | fault a v =>
      simp only [sClassP0] at hclass
  | glitch k r v =>
      simp only [sClassP0] at hclass
  | trap k =>
      simp only [sClassP0] at hclass
  | flushDone k a =>
      simp only [sClassP0] at hclass
  | wait k =>
      simp only [sClassP0] at hclass
  | offer k n =>
      simp only [sClassP0] at hclass

end Gabbro.Core.Goal
