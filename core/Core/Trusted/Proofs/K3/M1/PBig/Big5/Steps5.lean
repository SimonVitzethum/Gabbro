module
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Steps3
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Steps4
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Per-step legs at `p_big` (assignment K3-BA2), third batch: constant time, clauses,
  bounds, faithfulness, outside clearance, typing, ask-once, spawn-once, stores
  within label, shares confined, reads from real writes, declared releases, declared
  switches and crash scoping, at classified steps. Declaration facts are the
  hypotheses of `PBigDeclFacts`/`PBigFacts`, instantiated after the text repair.
-/

/-- Constant-time durations at a classified step of `p_big`. -/
theorem pBig_ctEqDurAt_formX {M : CodeModel} (F : PBigDeclFacts M)
    {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    ctEqDurAt (M.decl p_big).constDuration s r := by
  cases r with
  | ctEq c a b d =>
    intro n hn
    rw [F.constDurationNone] at hn
    cases hn
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 => exact True.intro
  | free x1 x2 x3 shp => exact True.intro
  | access x1 x2 x3 x4 x5 => exact True.intro
  | grant x1 x2 x3 x4 x5 => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | crypto x1 x2 x3 x4 x5 x6 => exact True.intro
  | wrap x1 x2 x3 => exact True.intro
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
  | devWrite c via ev =>
    have h1 := hf.1
    simp only [PBigForm, reduceCtorEq, false_or, exists_false, false_and, or_false] at h1
  | drainDev x1 => exact True.intro
  | flushDev x1 x2 x3 => exact True.intro

/-- Declared clauses at a classified step of `p_big`. -/
theorem pBig_clausesHoldAt_formX {M : CodeModel} {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    clausesHoldAt s r := by
  cases r with
  | clause c holds =>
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
    exact rfl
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
  | switchDomain x1 x2 => exact True.intro
  | clockRead x1 x2 => exact True.intro
  | lockAcquire x1 x2 x3 => exact True.intro
  | lockRelease x1 x2 => exact True.intro
  | ask x1 x2 => exact True.intro
  | fence x1 x2 => exact True.intro
  | mark x1 x2 => exact True.intro
  | require x1 x2 => exact True.intro
  | crash => exact True.intro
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
  | devWrite c via ev =>
    have h1 := hf.1
    simp only [PBigForm, reduceCtorEq, false_or, exists_false, false_and, or_false] at h1
  | drainDev x1 => exact True.intro
  | flushDev x1 x2 x3 => exact True.intro

/-- Declared bounds at any step of `p_big` from the declaration facts. -/
theorem pBig_boundsMetAt_any {M : CodeModel} (F : PBigDeclFacts M) {s : State} {r : Step} :
    boundsMetAt (M.decl p_big) s r := by
  refine ⟨?_, ?_, ?_⟩
  · intro d lim hlim
    rw [F.memLimitNone d] at hlim
    cases hlim
  · intro l lim c rank hlim _
    rw [F.holdLimitNone l] at hlim
    cases hlim
  · intro c d _ l lim rank hlim
    rw [F.holdLimitNone l] at hlim
    cases hlim

/-- Declared bounds at a classified step of `p_big`. -/
theorem pBig_boundsMetAt_formX {M : CodeModel} (F : PBigDeclFacts M) {h : Hw} {s : State}
    {r : Step} (_ : PBigFormX h s r) : boundsMetAt (M.decl p_big) s r :=
  pBig_boundsMetAt_any F

/-- Faithful events at a classified step of `p_big`. -/
theorem pBig_faithfulAt_formX {M : CodeModel} {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    faithfulAt s r := by
  cases r with
  | access c via ev a d =>
    exact ⟨hf.2.1.2.2.1, hf.2.1.2.2.2.1, hf.2.1.2.2.2.2⟩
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
  | devWrite c via ev =>
    have h1 := hf.1
    simp only [PBigForm, reduceCtorEq, false_or, exists_false, false_and, or_false] at h1
  | drainDev x1 => exact True.intro
  | flushDev x1 x2 x3 => exact True.intro

/-- Outside clearance at a classified step of `p_big`. -/
theorem pBig_outsideClearAt_formX {M : CodeModel}
    {h : Hw} (F : PBigFacts M h) {s : State} {r : Step} (hf : PBigFormX h s r) :
    outsideClearAt (M.decl p_big) h s r := by
  cases r with
  | grant c dst cap a shp =>
    rcases pBig_grant_formX hf with ⟨hc, -, -, -⟩ | ⟨hc, -, -, -⟩ <;> subst hc
    · refine ⟨hf.2.1, ?_⟩
      intro hc2 hd2
      exact F.grantStarted hf hc2 hd2
    · refine ⟨hf.2.1, ?_⟩
      intro hc2 hd2
      exact F.grantStarted hf hc2 hd2
  | share c dst cap shp =>
    rcases pBig_share_formX hf with ⟨hc, -, -⟩ | ⟨hc, -, -⟩ <;> subst hc
    · refine ⟨hf.2.1, ?_⟩
      intro hc2 hd2
      exact F.shareStarted hf hc2 hd2
    · refine ⟨hf.2.1, ?_⟩
      intro hc2 hd2
      exact F.shareStarted hf hc2 hd2
  | spawn c c' d =>
    exact F.decl.outsideFalse c'
  | preempt c c' =>
    exact F.decl.deviceFalse c'
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 => exact True.intro
  | free x1 x2 x3 shp => exact True.intro
  | access x1 x2 x3 x4 x5 => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | crypto x1 x2 x3 x4 x5 x6 => exact True.intro
  | wrap x1 x2 x3 => exact True.intro
  | ctEq x1 x2 x3 x4 => exact True.intro
  | protect x1 x2 => exact True.intro
  | revoke x1 x2 => exact True.intro
  | erase x1 x2 => exact True.intro
  | persist x1 x2 => exact True.intro
  | send x1 x2 x3 x4 x5 => exact True.intro
  | recv x1 x2 => exact True.intro
  | endCtx x1 => exact True.intro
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
  | allocFail x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | devWrite c via ev =>
    have h1 := hf.1
    simp only [PBigForm, reduceCtorEq, false_or, exists_false, false_and, or_false] at h1
  | drainDev x1 => exact True.intro
  | flushDev x1 x2 x3 => exact True.intro


end Gabbro.Core.Goal.M1
