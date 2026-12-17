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
theorem pBig_ctEqDurAt_formX {M : CodeModel} (F : PBigDeclFacts M) {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    ctEqDurAt (M.decl p_big).constDuration s r := by
  cases r with
  | ctEq c a b d =>
    intro n hn
    rw [F.constDurationNone] at hn
    cases hn
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | free x1 x2 x3 => exact True.intro
  | access x1 x2 x3 x4 x5 => exact True.intro
  | grant x1 x2 x3 x4 => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | crypto x1 x2 x3 x4 x5 x6 => exact True.intro
  | wrap x1 x2 x3 => exact True.intro
  | protect x1 x2 => exact True.intro
  | revoke x1 x2 => exact True.intro
  | erase x1 x2 => exact True.intro
  | persist x1 x2 => exact True.intro
  | share x1 x2 x3 => exact True.intro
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

/-- Declared clauses at a classified step of `p_big`. -/
theorem pBig_clausesHoldAt_formX {M : CodeModel} {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    clausesHoldAt s r := by
  cases r with
  | clause c holds =>
    rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
      ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ |
      ⟨m', heq, -⟩ | heq |
      ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
      ⟨base', size', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
      ⟨label', kind', purpose', dd'', layout', exec', heq⟩ |
      ⟨cap', dd'', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨dst', cap', aa', heq, -⟩ | ⟨dst', cap', heq, -⟩ |
      ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ | ⟨key', purpose', dd'', cell'', heq, -⟩ |
      ⟨key', dest'', dcell', dcap', heq, -⟩ | ⟨aa'', bb', dd'', heq, -⟩ |
      ⟨o', heq, -⟩ | heq |
      heq | heq |
      heq | heq |
      heq | ⟨heq, -⟩ |
      ⟨heq, -⟩ | heq |
      ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ |
      heq | ⟨dd''', cap', aa', heq, -⟩ |
      ⟨dd''', cap', heq, -⟩ <;>
      cases heq
    exact rfl
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | free x1 x2 x3 => exact True.intro
  | access x1 x2 x3 x4 x5 => exact True.intro
  | grant x1 x2 x3 x4 => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | crypto x1 x2 x3 x4 x5 x6 => exact True.intro
  | wrap x1 x2 x3 => exact True.intro
  | ctEq x1 x2 x3 x4 => exact True.intro
  | protect x1 x2 => exact True.intro
  | revoke x1 x2 => exact True.intro
  | erase x1 x2 => exact True.intro
  | persist x1 x2 => exact True.intro
  | share x1 x2 x3 => exact True.intro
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
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | free x1 x2 x3 => exact True.intro
  | grant x1 x2 x3 x4 => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | crypto x1 x2 x3 x4 x5 x6 => exact True.intro
  | wrap x1 x2 x3 => exact True.intro
  | ctEq x1 x2 x3 x4 => exact True.intro
  | protect x1 x2 => exact True.intro
  | revoke x1 x2 => exact True.intro
  | erase x1 x2 => exact True.intro
  | persist x1 x2 => exact True.intro
  | share x1 x2 x3 => exact True.intro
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

/-- Outside clearance at a classified step of `p_big`. -/
theorem pBig_outsideClearAt_formX {M : CodeModel} {h : Hw} (F : PBigFacts M h) {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    outsideClearAt (M.decl p_big) h s r := by
  cases r with
  | grant c dst cap a =>
    rcases pBig_grant_formX hf with ⟨hc, -, -, -⟩ | ⟨hc, -, -, -⟩ <;> subst hc
    · refine ⟨hf.2.1, ?_⟩
      intro hc2 hd2
      exact F.grantStarted hf hc2 hd2
    · refine ⟨hf.2.1, ?_⟩
      intro hc2 hd2
      exact F.grantStarted hf hc2 hd2
  | share c dst cap =>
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
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | free x1 x2 x3 => exact True.intro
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

/-- Typing at a classified step of `p_big`. -/
theorem pBig_typedRun_formX {M : CodeModel} {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    (fun s r => match r with
      | .access _ via ev _ _ => ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ ev.loc ∧
          cell.layout (ev.loc - via.loc) = some (ev.ty, ev.width) ∧
          (ev.kind.writes = true → cell.exec = false)
      | .free _ via _ => via.write = true
      | .erase _ via => via.write = true
      | _ => True) s r := by
  cases r with
  | access c via ev a d =>
    obtain ⟨hc, ha, hUs, hcellEx, hwrite, hbound⟩ := pBig_access_formX hf
    obtain ⟨cell, hcell, hkind, hsize, hlabel, hexec, hlayout, hloc, hty, hwidth, horder,
      hevlab, hval, hdur⟩ := hcellEx
    subst hc
    have hlay : cell.layout (ev.loc - via.loc) = some (ev.ty, ev.width) := by
      rw [hty, hwidth]
      exact hlayout
    exact ⟨cell, hcell, le_of_eq hloc.symm, hlay, fun _ => hexec⟩
  | free c via d =>
    obtain ⟨hc, hUs, hwrite⟩ := pBig_free_formX hf
    subst hc
    exact hwrite
  | erase c via =>
    obtain ⟨hc, hUs, hwrite⟩ := pBig_erase_formX hf
    subst hc
    exact hwrite
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | grant x1 x2 x3 x4 => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | crypto x1 x2 x3 x4 x5 x6 => exact True.intro
  | wrap x1 x2 x3 => exact True.intro
  | ctEq x1 x2 x3 x4 => exact True.intro
  | protect x1 x2 => exact True.intro
  | revoke x1 x2 => exact True.intro
  | persist x1 x2 => exact True.intro
  | share x1 x2 x3 => exact True.intro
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

/-- Answer-once at a classified step of `p_big`. -/
theorem pBig_askOnceRun_formX {M : CodeModel} {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    (fun s r => match r with
      | .ask c q => s.askedBy.count (c, q) ≤
          s.received.countP (fun p => p.1 == c && p.2.qid == q)
      | _ => True) s r := by
  cases r with
  | ask c q =>
    exact hf.2.1
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | free x1 x2 x3 => exact True.intro
  | access x1 x2 x3 x4 x5 => exact True.intro
  | grant x1 x2 x3 x4 => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | crypto x1 x2 x3 x4 x5 x6 => exact True.intro
  | wrap x1 x2 x3 => exact True.intro
  | ctEq x1 x2 x3 x4 => exact True.intro
  | protect x1 x2 => exact True.intro
  | revoke x1 x2 => exact True.intro
  | erase x1 x2 => exact True.intro
  | persist x1 x2 => exact True.intro
  | share x1 x2 x3 => exact True.intro
  | send x1 x2 x3 x4 x5 => exact True.intro
  | recv x1 x2 => exact True.intro
  | endCtx x1 => exact True.intro
  | spawn x1 x2 x3 => exact True.intro
  | join x1 x2 => exact True.intro
  | switchDomain x1 x2 => exact True.intro
  | clockRead x1 x2 => exact True.intro
  | lockAcquire x1 x2 x3 => exact True.intro
  | lockRelease x1 x2 => exact True.intro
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

/-- Spawn-once at a classified step of `p_big`. -/
theorem pBig_spawnOnceRun_formX {M : CodeModel} {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    (fun s r => match r with
      | .spawn _ c' _ => s.started c' = false
      | _ => True) s r := by
  cases r with
  | spawn c c' d =>
    rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
      ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ |
      ⟨m', heq, -⟩ | heq |
      ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
      ⟨base', size', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
      ⟨label', kind', purpose', dd'', layout', exec', heq⟩ |
      ⟨cap', dd'', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨dst', cap', aa', heq, -⟩ | ⟨dst', cap', heq, -⟩ |
      ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ | ⟨key', purpose', dd'', cell'', heq, -⟩ |
      ⟨key', dest'', dcell', dcap', heq, -⟩ | ⟨aa'', bb', dd'', heq, -⟩ |
      ⟨o', heq, -⟩ | heq |
      heq | heq |
      heq | heq |
      heq | ⟨heq, -⟩ |
      ⟨heq, -⟩ | heq |
      ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ |
      heq | ⟨dd''', cap', aa', heq, -⟩ |
      ⟨dd''', cap', heq, -⟩ <;>
      cases heq
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | free x1 x2 x3 => exact True.intro
  | access x1 x2 x3 x4 x5 => exact True.intro
  | grant x1 x2 x3 x4 => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | crypto x1 x2 x3 x4 x5 x6 => exact True.intro
  | wrap x1 x2 x3 => exact True.intro
  | ctEq x1 x2 x3 x4 => exact True.intro
  | protect x1 x2 => exact True.intro
  | revoke x1 x2 => exact True.intro
  | erase x1 x2 => exact True.intro
  | persist x1 x2 => exact True.intro
  | share x1 x2 x3 => exact True.intro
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
  | preempt x1 x2 => exact True.intro
  | allocFail x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro

/-- Stores within label at a classified step of `p_big`. -/
theorem pBig_storesWithinLabelRun_formX {M : CodeModel} {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    (fun s r => match r with
      | .access _ via ev _ _ => ev.kind.writes = true →
          Flows ev.label ((s.cells via.loc).elim 0 Cell.label)
      | _ => True) s r := by
  cases r with
  | access c via ev a d =>
    obtain ⟨hc, ha, hUs, hcellEx, hwrite, hbound⟩ := pBig_access_formX hf
    obtain ⟨cell, hcell, hkind, hsize, hlabel, hexec, hlayout, hloc, hty, hwidth, horder,
      hevlab, hval, hdur⟩ := hcellEx
    subst hc
    intro _
    rw [hevlab, hcell]
    simp only [Flows, Nat.zero_and]
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | free x1 x2 x3 => exact True.intro
  | grant x1 x2 x3 x4 => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | crypto x1 x2 x3 x4 x5 x6 => exact True.intro
  | wrap x1 x2 x3 => exact True.intro
  | ctEq x1 x2 x3 x4 => exact True.intro
  | protect x1 x2 => exact True.intro
  | revoke x1 x2 => exact True.intro
  | erase x1 x2 => exact True.intro
  | persist x1 x2 => exact True.intro
  | share x1 x2 x3 => exact True.intro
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

/-- Shares confined at a classified step of `p_big`. -/
theorem pBig_sharesConfinedRun_formX {M : CodeModel} {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    (fun s r => match r with
      | .share c _ cap => Usable s c cap
      | _ => True) s r := by
  cases r with
  | share c dst cap =>
    rcases pBig_share_formX hf with ⟨hc, -, hUs⟩ | ⟨hc, -, hUs⟩ <;> subst hc <;> exact hUs
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | free x1 x2 x3 => exact True.intro
  | access x1 x2 x3 x4 x5 => exact True.intro
  | grant x1 x2 x3 x4 => exact True.intro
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

/-- Reads from real writes at a classified step of `p_big`. -/
theorem pBig_readsFromRealRun_formX {M : CodeModel} {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    (fun s r => match r with
      | .access _ _ ev _ _ => ∀ i, ev.rf = some i → ∃ w, s.events[i]? = some w ∧
          w.kind.writes = true ∧ w.loc = ev.loc ∧ (ev.kind = .read → ev.value = w.value)
      | _ => True) s r := by
  cases r with
  | access c via ev a d =>
    intro i hi
    obtain ⟨w, hw1, hw2, hw3, -, hw5⟩ := hf.2.1.2.2.2.1 i hi
    exact ⟨w, hw1, hw2, hw3, hw5⟩
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | free x1 x2 x3 => exact True.intro
  | grant x1 x2 x3 x4 => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | crypto x1 x2 x3 x4 x5 x6 => exact True.intro
  | wrap x1 x2 x3 => exact True.intro
  | ctEq x1 x2 x3 x4 => exact True.intro
  | protect x1 x2 => exact True.intro
  | revoke x1 x2 => exact True.intro
  | erase x1 x2 => exact True.intro
  | persist x1 x2 => exact True.intro
  | share x1 x2 x3 => exact True.intro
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

/-- Declared releases at a classified step of `p_big`. -/
theorem pBig_releaseDeclaredAt_formX {M : CodeModel} (F : PBigDeclFacts M) {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    releaseDeclaredAt (M.decl p_big) s r := by
  cases r with
  | send c m ch rl a =>
    rcases pBig_send_formX hf with ⟨hc, hch, hrl, ha, hqid, hlab⟩ |
      ⟨hc, hch, hrl, ha, hqid, hlab⟩ <;> subst hc <;> subst hch
    · subst hrl
      intro hr
      cases hr
    · subst hrl
      intro _
      exact F.release00
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | free x1 x2 x3 => exact True.intro
  | access x1 x2 x3 x4 x5 => exact True.intro
  | grant x1 x2 x3 x4 => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | crypto x1 x2 x3 x4 x5 x6 => exact True.intro
  | wrap x1 x2 x3 => exact True.intro
  | ctEq x1 x2 x3 x4 => exact True.intro
  | protect x1 x2 => exact True.intro
  | revoke x1 x2 => exact True.intro
  | erase x1 x2 => exact True.intro
  | persist x1 x2 => exact True.intro
  | share x1 x2 x3 => exact True.intro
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

/-- Declared switches at a classified step of `p_big`. -/
theorem pBig_switchDeclaredAt_formX {M : CodeModel} (F : PBigDeclFacts M) {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    switchDeclaredAt (M.decl p_big) s r := by
  cases r with
  | switchDomain c d =>
    rcases pBig_switch_formX hf with ⟨hc, hd, hdom⟩ | ⟨hc, hd, hdom⟩
    · subst hc
      subst hd
      rw [hdom]
      exact F.switches01
    · subst hc
      subst hd
      rw [hdom]
      exact F.switches10
  | spawn c c' d =>
    rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
      ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ |
      ⟨m', heq, -⟩ | heq |
      ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
      ⟨base', size', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
      ⟨label', kind', purpose', dd'', layout', exec', heq⟩ |
      ⟨cap', dd'', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨dst', cap', aa', heq, -⟩ | ⟨dst', cap', heq, -⟩ |
      ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ | ⟨key', purpose', dd'', cell'', heq, -⟩ |
      ⟨key', dest'', dcell', dcap', heq, -⟩ | ⟨aa'', bb', dd'', heq, -⟩ |
      ⟨o', heq, -⟩ | heq |
      heq | heq |
      heq | heq |
      heq | ⟨heq, -⟩ |
      ⟨heq, -⟩ | heq |
      ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ |
      heq | ⟨dd''', cap', aa', heq, -⟩ |
      ⟨dd''', cap', heq, -⟩ <;>
      cases heq
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | free x1 x2 x3 => exact True.intro
  | access x1 x2 x3 x4 x5 => exact True.intro
  | grant x1 x2 x3 x4 => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | crypto x1 x2 x3 x4 x5 x6 => exact True.intro
  | wrap x1 x2 x3 => exact True.intro
  | ctEq x1 x2 x3 x4 => exact True.intro
  | protect x1 x2 => exact True.intro
  | revoke x1 x2 => exact True.intro
  | erase x1 x2 => exact True.intro
  | persist x1 x2 => exact True.intro
  | share x1 x2 x3 => exact True.intro
  | send x1 x2 x3 x4 x5 => exact True.intro
  | recv x1 x2 => exact True.intro
  | endCtx x1 => exact True.intro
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

/-- Crash scoping at a classified step of `p_big`. -/
theorem pBig_crashScoped_formX {M : CodeModel} (F : PBigDeclFacts M) {h : Hw} {s : State}
    {r : Step} (hf : PBigFormX h s r) :
    (fun s st => ((M.decl p_big).outside st.ctx = false → ∀ cap, st.capUsed = some cap →
        cap.loc ∈ s.sinceStart ∧ ∃ cell, s.cells cap.loc = some cell ∧ cell.gen = cap.gen) ∧
      ∀ c base size label kind purpose d ly ex b n,
        st = .alloc c base size label kind purpose d ly ex →
        durableOfText p_big = some (b, n) → base < b + n → b < base + size →
        base = b ∧ size = n) s r := by
  refine ⟨fun hout cap hcap => hf.2.2.2 cap hcap hout, ?_⟩
  intro c base size label kind purpose d ly ex b n _ hdur _ _
  rw [F.durableNone] at hdur
  cases hdur

end Gabbro.Core.Goal.M1
