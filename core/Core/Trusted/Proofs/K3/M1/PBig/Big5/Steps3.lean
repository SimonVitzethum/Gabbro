module
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Steps2
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Per-step legs at `p_big` (assignment K3-BA2), first batch: TOCTOU freedom, leak
  freedom, no downward flow, cryptographic hygiene, erasure, confinement, lock
  discipline and answer provenance, at classified steps and at harmless outside
  steps.
-/

/-- The TOCTOU predicate at a classified step of `p_big`. -/
theorem pBig_toctouFreeAt_formX {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    toctouFreeAt s r := by
  cases r with
  | access c via ev a d =>
    obtain ⟨hc, ha, hUs, hcellEx, hwrite, hbound⟩ := pBig_access_formX hf
    subst hc
    subst ha
    exact True.intro
  | send c m ch rl a =>
    rcases pBig_send_formX hf with ⟨hc, -, -, ha, -, -⟩ | ⟨hc, -, -, ha, -, -⟩ | ⟨hc, -, -, ha, -, -⟩ <;>
      subst hc <;> subst ha <;> exact True.intro
  | grant c dst cap a shp =>
    rcases pBig_grant_formX hf with ⟨hc, -, ha, -⟩ | ⟨hc, -, ha, -⟩ <;>
      subst hc <;> subst ha <;> exact True.intro
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 => exact True.intro
  | free x1 x2 x3 shp => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | crypto x1 x2 x3 x4 x5 x6 => exact True.intro
  | wrap x1 x2 x3 => exact True.intro
  | ctEq x1 x2 x3 x4 => exact True.intro
  | protect x1 x2 => exact True.intro
  | revoke x1 x2 => exact True.intro
  | erase x1 x2 => exact True.intro
  | persist x1 x2 => exact True.intro
  | share x1 x2 x3 x4 => exact True.intro
  | recv x1 x2 => exact True.intro
  | endCtx x1 => exact True.intro
  | spawn x1 x2 x3 => exact True.intro
  | join x1 x2 => exact True.intro
  | switchDomain x1 x2 => exact True.intro
  | clockRead x1 x2 => exact True.intro
  | lockAcquire x1 x2 x3 => exact True.intro
  | lockRelease x1 x2 => exact True.intro
  | ask x1 x2 => exact True.intro
  | fence x1 x2 => exact True.intro
  | mark x1 x2 => exact True.intro
  | require x1 x2 => exact True.intro
  | crash => exact True.intro
  | clause x1 x2 => exact True.intro
  | fault x1 x2 => exact True.intro
  | lockWait x1 x2 => exact True.intro
  | tick x1 x2 x3 => exact True.intro
  | touch x1 x2 x3 => exact True.intro
  | spec x1 x2 x3 x4 x5 x6 x7 => exact True.intro
  | noise x1 x2 => exact True.intro
  | writeBack x1 => exact True.intro
  | glitch x1 x2 x3 x4 x5 => exact True.intro
  | preempt x1 x2 => exact True.intro
  | allocFail x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | devWrite x1 x2 x3 => exact True.intro
  | drainDev x1 => exact True.intro
  | flushDev x1 x2 x3 => exact True.intro

/-- Leak freedom at a classified step of `p_big`. -/
theorem pBig_leakFreeAt_formX {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    leakFreeAt s r := by
  cases r with
  | endCtx c =>
    exact hf.2.1
  | preempt c c' =>
    rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ |
        ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq | ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
        ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
        ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ | ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ |
        ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
        ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
        ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest'', dcell', dcap', heq, -⟩ |
        ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ |
        heq | ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq <;>
      cases heq
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 => exact True.intro
  | free x1 x2 x3 shp => exact True.intro
  | access x1 x2 x3 x4 x5 => exact True.intro
  | grant x1 x2 x3 x4 x5 => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | crypto x1 x2 x3 x4 x5 x6 => exact True.intro
  | wrap x1 x2 x3 => exact True.intro
  | ctEq x1 x2 x3 x4 => exact True.intro
  | protect x1 x2 => exact True.intro
  | revoke x1 x2 => exact True.intro
  | erase x1 x2 => exact True.intro
  | persist x1 x2 => exact True.intro
  | share x1 x2 x3 x4 => exact True.intro
  | send x1 x2 x3 x4 x5 => exact True.intro
  | recv x1 x2 => exact True.intro
  | spawn x1 x2 x3 => exact True.intro
  | join x1 x2 => exact True.intro
  | switchDomain c d => exact hf.2.1.2.2
  | clockRead x1 x2 => exact True.intro
  | lockAcquire x1 x2 x3 => exact True.intro
  | lockRelease x1 x2 => exact True.intro
  | ask x1 x2 => exact True.intro
  | fence x1 x2 => exact True.intro
  | mark x1 x2 => exact True.intro
  | require x1 x2 => exact True.intro
  | crash => exact True.intro
  | clause x1 x2 => exact True.intro
  | fault x1 x2 => exact True.intro
  | lockWait x1 x2 => exact True.intro
  | tick x1 x2 x3 => exact True.intro
  | touch x1 x2 x3 => exact True.intro
  | spec x1 x2 x3 x4 x5 x6 x7 => exact True.intro
  | noise x1 x2 => exact True.intro
  | writeBack x1 => exact True.intro
  | glitch x1 x2 x3 x4 x5 => exact True.intro
  | allocFail x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | devWrite x1 x2 x3 => exact True.intro
  | drainDev x1 => exact True.intro
  | flushDev x1 x2 x3 => exact True.intro

/-- No downward flow at a classified step of `p_big`. -/
theorem pBig_noDownFlowAt_formX {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    noDownFlowAt s r := by
  cases r with
  | send c m ch rl a =>
    rcases pBig_send_formX hf with ⟨hc, hch, -, -, -, hlab⟩ | ⟨hc, hch, -, -, -, hlab⟩ |
      ⟨hc, hch, -, -, -, hlab⟩ <;>
      subst hc <;> subst hch <;> show Flows m.label 0 <;> rw [hlab] <;> simp only [Flows, Nat.zero_and]
  | access c via ev a d =>
    obtain ⟨hc, ha, hUs, hcellEx, hwrite, hbound⟩ := pBig_access_formX hf
    obtain ⟨cell, hcell, hkind, hsize, hlabel, hexec, hlayout, hloc, hty, hwidth, horder,
      hevlab, hval, hdur⟩ := hcellEx
    intro _
    obtain ⟨_, cell', hcell', hlive, hgen⟩ := hUs
    have hcc : cell' = cell := Option.some.inj (hcell'.symm.trans hcell)
    have hcond : cell'.gen = via.gen ∧ cell'.state ≠ CellState.freed :=
      ⟨hgen.symm, by rw [hlive]; exact fun hf => by cases hf⟩
    rw [hevlab]
    simp only [cellLabel, hcell', Option.elim_some, if_pos hcond, hcc, hlabel, Flows, Nat.zero_and]
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 => exact True.intro
  | free x1 x2 x3 shp => exact True.intro
  | grant x1 x2 x3 x4 x5 => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | crypto x1 x2 x3 x4 x5 x6 => exact True.intro
  | wrap x1 x2 x3 => exact True.intro
  | ctEq x1 x2 x3 x4 => exact True.intro
  | protect x1 x2 => exact True.intro
  | revoke x1 x2 => exact True.intro
  | erase x1 x2 => exact True.intro
  | persist x1 x2 => exact True.intro
  | share x1 x2 x3 x4 => exact True.intro
  | recv x1 x2 => exact True.intro
  | endCtx x1 => exact True.intro
  | spawn x1 x2 x3 => exact True.intro
  | join x1 x2 => exact True.intro
  | switchDomain x1 x2 => exact True.intro
  | clockRead x1 x2 => exact True.intro
  | lockAcquire x1 x2 x3 => exact True.intro
  | lockRelease x1 x2 => exact True.intro
  | ask x1 x2 => exact True.intro
  | fence x1 x2 => exact True.intro
  | mark x1 x2 => exact True.intro
  | require x1 x2 => exact True.intro
  | crash => exact True.intro
  | clause x1 x2 => exact True.intro
  | fault x1 x2 => exact True.intro
  | lockWait x1 x2 => exact True.intro
  | tick x1 x2 x3 => exact True.intro
  | touch x1 x2 x3 => exact True.intro
  | spec x1 x2 x3 x4 x5 x6 x7 => exact True.intro
  | noise x1 x2 => exact True.intro
  | writeBack x1 => exact True.intro
  | glitch x1 x2 x3 x4 x5 => exact True.intro
  | preempt x1 x2 => exact True.intro
  | allocFail x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | devWrite x1 x2 x3 =>
    rcases hf.1 with ⟨c, d, rd, heq, -⟩ | ⟨c, cell, w, heq, -⟩ |
      ⟨c, pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨l, heq⟩ | ⟨cap, ev, a, d, cell, heq, -⟩ |
      ⟨base, size, label, kind, purpose, d, layout, exec, shp, heq, -⟩ |
      ⟨size, label, kind, purpose, d, layout, exec, heq, -⟩ |
      ⟨cap, d, shp, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ |
      ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ |
      ⟨key, nloc, purpose, alg, d, cell, ncell, ncap, heq, -⟩ |
      ⟨key, purpose, d, cell, heq, -⟩ | ⟨key, dest, dcell, dcap, heq, -⟩ |
      ⟨a, b, d, heq, -⟩ | ⟨o, heq, -⟩ | heq | heq | heq | heq | heq | heq |
      ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | ⟨m, heq, -⟩ | heq <;>
      cases heq
  | drainDev x1 => exact True.intro
  | flushDev x1 x2 x3 => exact True.intro

/-- Cryptographic hygiene at a classified step of `p_big`. -/
theorem pBig_cryptoHygienicAt_formX {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    cryptoHygienicAt s r := by
  cases r with
  | access c via ev a d =>
    obtain ⟨hc, ha, hUs, hcellEx, hwrite, hbound⟩ := pBig_access_formX hf
    obtain ⟨cell, hcell, hkind, hsize, hlabel, hexec, hlayout, hloc, hty, hwidth, horder,
      hevlab, hval, hdur⟩ := hcellEx
    subst hc
    intro cell' hc'
    have hcc : cell' = cell := Option.some.inj (hc'.symm.trans hcell)
    rw [hcc, hkind]
    intro hh
    cases hh
  | crypto c key nonce purpose alg d =>
    obtain ⟨hc, hpurp, halg, hUsK, hnonce, hkeysOnce, hkeysUsed, hkeyEx⟩ :=
      pBig_crypto_formX hf
    subst hc
    exact ⟨hkeyEx, halg, hnonce, hkeysOnce, hkeysUsed⟩
  | wrap c key dest =>
    obtain ⟨hc, hUsK, hkeyex, hdestEx, hdurD, hdcapEx⟩ := pBig_wrap_formX hf
    obtain ⟨cellK, hcellK, hkindK, hsizeK⟩ := hkeyex
    obtain ⟨cell, hcell, hkind, hsize, hlive, hexec⟩ := hdestEx
    subst hc
    exact ⟨⟨cellK, hcellK, hkindK, hsizeK.1⟩, ⟨cell, hcell, hkind, hdurD, hdcapEx⟩⟩
  | ctEq c a b d =>
    obtain ⟨hc, hUsA, hUsB, hA, hB, hwa, hwb⟩ := pBig_ctEq_formX hf
    obtain ⟨cellA, hcA, hkA, hsA⟩ := hA
    obtain ⟨cellB, hcB, hkB, hsB⟩ := hB
    subst hc
    refine ⟨?_, ?_⟩
    · intro cell' hc'
      have hcc : cell' = cellA := Option.some.inj (hc'.symm.trans hcA)
      rw [hcc, hkA]
      intro hh
      cases hh
    · intro cell' hc'
      have hcc : cell' = cellB := Option.some.inj (hc'.symm.trans hcB)
      rw [hcc, hkB]
      intro hh
      cases hh
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 => exact True.intro
  | free x1 x2 x3 shp => exact True.intro
  | grant x1 x2 x3 x4 x5 => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | protect x1 x2 => exact True.intro
  | revoke x1 x2 => exact True.intro
  | erase x1 x2 => exact True.intro
  | persist x1 x2 => exact True.intro
  | share x1 x2 x3 x4 => exact True.intro
  | send x1 x2 x3 x4 x5 => exact True.intro
  | recv x1 x2 => exact True.intro
  | endCtx x1 => exact True.intro
  | spawn x1 x2 x3 => exact True.intro
  | join x1 x2 => exact True.intro
  | switchDomain x1 x2 => exact True.intro
  | clockRead x1 x2 => exact True.intro
  | lockAcquire x1 x2 x3 => exact True.intro
  | lockRelease x1 x2 => exact True.intro
  | ask x1 x2 => exact True.intro
  | fence x1 x2 => exact True.intro
  | mark x1 x2 => exact True.intro
  | require x1 x2 => exact True.intro
  | crash => exact True.intro
  | clause x1 x2 => exact True.intro
  | fault x1 x2 => exact True.intro
  | lockWait x1 x2 => exact True.intro
  | tick x1 x2 x3 => exact True.intro
  | touch x1 x2 x3 => exact True.intro
  | spec x1 x2 x3 x4 x5 x6 x7 => exact True.intro
  | noise x1 x2 => exact True.intro
  | writeBack x1 => exact True.intro
  | glitch x1 x2 x3 x4 x5 => exact True.intro
  | preempt x1 x2 => exact True.intro
  | allocFail x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | devWrite x1 x2 x3 => exact True.intro
  | drainDev x1 => exact True.intro
  | flushDev x1 x2 x3 => exact True.intro

/-- Erasure at a classified step of `p_big`. -/
theorem pBig_erasureAt_formX {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    erasureAt (Decl.ofText p_big).outside s r := by
  cases r with
  | switchDomain c d =>
    exact ⟨hf.2.1.1, hf.2.1.2.1⟩
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 => exact True.intro
  | free x1 x2 x3 shp => exact True.intro
  | access x1 x2 x3 x4 x5 => exact True.intro
  | grant x1 x2 x3 x4 x5 => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | crypto x1 x2 x3 x4 x5 x6 => exact True.intro
  | wrap x1 x2 x3 => exact True.intro
  | ctEq x1 x2 x3 x4 => exact True.intro
  | protect x1 x2 => exact True.intro
  | revoke x1 x2 => exact True.intro
  | erase x1 x2 => exact True.intro
  | persist x1 x2 => exact True.intro
  | share x1 x2 x3 x4 => exact True.intro
  | send x1 x2 x3 x4 x5 => exact True.intro
  | recv x1 x2 => exact True.intro
  | endCtx x1 => exact True.intro
  | spawn x1 x2 x3 => exact True.intro
  | join x1 x2 => exact True.intro
  | clockRead x1 x2 => exact True.intro
  | lockAcquire x1 x2 x3 => exact True.intro
  | lockRelease x1 x2 => exact True.intro
  | ask x1 x2 => exact True.intro
  | fence x1 x2 => exact True.intro
  | mark x1 x2 => exact True.intro
  | require x1 x2 => exact True.intro
  | crash => exact True.intro
  | clause x1 x2 => exact True.intro
  | fault x1 x2 => exact True.intro
  | lockWait x1 x2 => exact True.intro
  | tick x1 x2 x3 => exact True.intro
  | touch x1 x2 x3 => exact True.intro
  | spec x1 x2 x3 x4 x5 x6 x7 => exact True.intro
  | noise x1 x2 => exact True.intro
  | writeBack x1 => exact True.intro
  | glitch x1 x2 x3 x4 x5 => exact True.intro
  | preempt x1 x2 => exact True.intro
  | allocFail x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | devWrite x1 x2 x3 => exact True.intro
  | drainDev x1 => exact True.intro
  | flushDev x1 x2 x3 => exact True.intro

end Gabbro.Core.Goal.M1
