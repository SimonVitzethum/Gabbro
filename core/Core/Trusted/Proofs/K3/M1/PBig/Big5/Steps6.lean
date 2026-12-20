module
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Steps5
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Per-step legs at `p_big` (assignment K3-BA2), fourth batch: typing, ask-once,
  spawn-once, stores within label, shares confined, reads from real writes, declared
  releases, declared switches and crash scoping, at classified steps.
-/

/-- Typing at a classified step of `p_big`. -/
theorem pBig_typedRun_formX {M : CodeModel} {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    (fun s r => match r with
      | .access _ via ev _ _ => ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ ev.loc ∧
          cell.layout (ev.loc - via.loc) = some (ev.ty, ev.width) ∧
          (ev.kind.writes = true → cell.exec = false) ∧ 0 < ev.width ∧
          ev.loc - via.loc + ev.width ≤ cell.size
      | .devWrite _ via ev => ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ ev.loc ∧
          cell.layout (ev.loc - via.loc) = some (ev.ty, ev.width) ∧
          (ev.kind.writes = true → cell.exec = false) ∧ 0 < ev.width ∧
          ev.loc - via.loc + ev.width ≤ cell.size
      | .free _ via _ shp => via.write = true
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
    exact ⟨cell, hcell, le_of_eq hloc.symm, hlay, fun _ => hexec, by omega, by
      rw [hloc, hwidth]
      simp only [Nat.sub_self, Nat.zero_add]
      exact hsize.1⟩
  | free c via d shp =>
    obtain ⟨hc, hUs, hwrite⟩ := pBig_free_formX hf
    subst hc
    exact hwrite
  | erase c via =>
    obtain ⟨hc, hUs, hwrite⟩ := pBig_erase_formX hf
    subst hc
    exact hwrite
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 => exact True.intro
  | grant x1 x2 x3 x4 x5 => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | crypto x1 x2 x3 x4 x5 x6 => exact True.intro
  | wrap x1 x2 x3 => exact True.intro
  | ctEq x1 x2 x3 x4 => exact True.intro
  | protect x1 x2 => exact True.intro
  | revoke x1 x2 => exact True.intro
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

/-- Answer-once at a classified step of `p_big`. -/
theorem pBig_askOnceRun_formX {M : CodeModel} {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    (fun s r => match r with
      | .ask c q => s.askedBy.count (c, q) ≤
          s.received.countP (fun p => p.1 == c && p.2.qid == q)
      | _ => True) s r := by
  cases r with
  | ask c q =>
    exact hf.2.1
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

/-- Spawn-once at a classified step of `p_big`. -/
theorem pBig_spawnOnceRun_formX {M : CodeModel} {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    (fun s r => match r with
      | .spawn _ c' _ => s.started c' = false
      | _ => True) s r := by
  cases r with
  | spawn c c' d =>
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
  | devWrite x1 x2 x3 => exact True.intro
  | drainDev x1 => exact True.intro
  | flushDev x1 x2 x3 => exact True.intro

/-- Stores within label at a classified step of `p_big`. -/
theorem pBig_storesWithinLabelRun_formX {M : CodeModel} {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    (fun s r => match r with
      | .access _ via ev _ _ => ev.kind.writes = true →
          Flows ev.label (cellLabel s via)
      | .devWrite _ via ev => ev.kind.writes = true →
          Flows ev.label (cellLabel s via)
      | _ => True) s r := by
  cases r with
  | access c via ev a d =>
    obtain ⟨hc, ha, hUs, hcellEx, hwrite, hbound⟩ := pBig_access_formX hf
    obtain ⟨cell, hcell, hkind, hsize, hlabel, hexec, hlayout, hloc, hty, hwidth, horder,
      hevlab, hval, hdur⟩ := hcellEx
    subst hc
    intro _
    rw [hevlab]
    simp only [Flows, Nat.zero_and]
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

/-- Shares confined at a classified step of `p_big`. -/
theorem pBig_sharesConfinedRun_formX {M : CodeModel} {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    (fun s r => match r with
      | .share c _ cap _ => Usable s c cap
      | _ => True) s r := by
  cases r with
  | share c dst cap shp =>
    rcases pBig_share_formX hf with ⟨hc, -, hUs⟩ | ⟨hc, -, hUs⟩ <;> subst hc <;> exact hUs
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
    exact ⟨w, hw1, hw2, hw3, hw5.1⟩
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
  | devWrite x1 x2 x3 => exact True.intro
  | drainDev x1 => exact True.intro
  | flushDev x1 x2 x3 => exact True.intro

/-- Declared releases at a classified step of `p_big`. -/
theorem pBig_releaseDeclaredAt_formX {M : CodeModel} (F : PBigDeclFacts M)
    {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    releaseDeclaredAt (M.decl p_big) s r := by
  cases r with
  | send c m ch rl a =>
    rcases pBig_send_formX hf with ⟨hc, hch, hrl, ha, hqid, hlab⟩ |
      ⟨hc, hch, hrl, ha, hqid, hlab⟩ | ⟨hc, hch, hrl, ha, hqid, hlab⟩ <;> subst hc <;> subst hch
    · subst hrl
      intro hr
      cases hr
    · subst hrl
      intro _
      exact F.release00
    · subst hrl
      intro hr
      cases hr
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

/-- Declared switches at a classified step of `p_big`. -/
theorem pBig_switchDeclaredAt_formX {M : CodeModel} (F : PBigDeclFacts M)
    {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    switchDeclaredAt (M.decl p_big) s r := by
  cases r with
  | switchDomain c d =>
    rcases pBig_switch_formX hf with ⟨hc, hd, hdom⟩ | ⟨hc, hd, hdom⟩
    · subst hc
      subst hd
      show (M.decl p_big).switches (s.dom 0) 1 = true
      rw [hdom]
      exact F.switches01
    · subst hc
      subst hd
      show (M.decl p_big).switches (s.dom 0) 0 = true
      rw [hdom]
      exact F.switches10
  | spawn c c' d =>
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
  | devWrite x1 x2 x3 => exact True.intro
  | drainDev x1 => exact True.intro
  | flushDev x1 x2 x3 => exact True.intro

/-- Crash scoping at a classified step of `p_big`. -/
theorem pBig_crashScoped_formX {M : CodeModel} (F : PBigDeclFacts M) {h : Hw} {s : State}
    {r : Step} (hf : PBigFormX h s r) :
    (fun s st => ((M.decl p_big).outside st.ctx = false → ∀ cap, st.capUsed = some cap →
        cap.loc ∈ s.sinceStart ∧ ∃ cell, s.cells cap.loc = some cell ∧ cell.gen = cap.gen) ∧
      ∀ c base size label kind purpose d ly ex shp b n,
        st = .alloc c base size label kind purpose d ly ex shp →
        durableOfText p_big = some (b, n) → base < b + n → b < base + size →
        base = b ∧ size = n) s r := by
  refine ⟨fun hout cap hcap => hf.2.2 cap hcap hout, ?_⟩
  intro c base size label kind purpose d ly ex shp b n _ hdur _ _
  rw [F.durableNone] at hdur
  cases hdur


end Gabbro.Core.Goal.M1
