module

public import Core.Lang.M0a.Proofs.Port.Outside

/-
  Every event of an execution of the stage is one of its programs, of its parties or of its hardware (`Simple`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.Port

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx}

theorem simple_emits {dur : Instr → Nat} {i : Nat} {t t' : TCtl} {ins : Instr} {e : Ev} (hz : hw.zeroesFresh = true)
    (hi : TeamForm ins) (H : Emits x hw dur c i t ins e t') : Simple e := by
  cases H with
  | load r k off order ty width rf v lb =>
    obtain ⟨rfl, -, rfl⟩ := hi
    exact ⟨rfl, rfl, nofun, nofun, rfl, rfl⟩
  | store k off v order ty width auth ai b old h h2 =>
    obtain ⟨rfl, -, rfl, rfl⟩ := hi
    exact ⟨h, rfl, nofun, nofun, rfl, (if_pos (rfl : ((1 : Width).bytes t.reg) = {})).mp h2⟩
  | send q p label channel released auth ai h =>
    obtain ⟨-, -, rfl⟩ := hi
    exact h
  | free => trivial
  | ask => trivial
  | assert => trivial
  | allocS => trivial
  | allocSFail => trivial
  | allocSFresh _ _ _ _ _ _ _ _ _ _ _ _ h => exact nomatch h.symm.trans hz
  | grant k d a ai h =>
    obtain rfl : a = none := hi
    exact h
  | _ => first | exact trivial | exact hi.elim

/-- What a context of a program of the stage does is of the stage. -/
theorem simple_thread (S : StillHw hw) (hi : ∀ pc i, code.instr pc = some i → TeamForm i)
    {t : TCtl} {evs : List (Nat × Ev)} (H : Thread x code hw c t evs) :
    (∀ p ∈ evs, p.2 ≠ .crashWarm) → (∀ p ∈ evs, ∀ d, p.2 ≠ .resetDev d) → ∀ p ∈ evs, Simple p.2 := by
  have after : ∀ {dm i : Nat} {t : TCtl} {evs : List (Nat × Ev)}, Ended x hw c dm i t evs → ∀ p ∈ evs, Simple p.2 := by
    intro dm i t evs h p hp
    rcases h.1 p hp with ⟨_, h⟩ | h | h <;> rw [h] <;> trivial
  have one : ∀ {i : Nat} {e : Ev} {evs : List (Nat × Ev)}, Simple e →
      ((∀ p ∈ evs, p.2 ≠ .crashWarm) → (∀ p ∈ evs, ∀ d, p.2 ≠ .resetDev d) → ∀ p ∈ evs, Simple p.2) →
      (∀ p ∈ (i, e) :: evs, p.2 ≠ .crashWarm) → (∀ p ∈ (i, e) :: evs, ∀ d, p.2 ≠ .resetDev d) →
      ∀ p ∈ (i, e) :: evs, Simple p.2 := by
    intro i e evs h1 h2 h3 h4 p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h1
    · exact h2 (fun q hq => h3 q (List.mem_cons_of_mem _ hq)) (fun q hq => h4 q (List.mem_cons_of_mem _ hq)) p hp
  have noFault : (hw.cpuFaults = true ∨ hw.stableHw = false) → False := fun h =>
    h.elim (fun h => nomatch h.symm.trans S.cpu) fun h => nomatch h.symm.trans S.stable
  induction H with
  | done => exact fun _ _ => nofun
  | silent _ _ _ _ _ _ _ _ _ ih => exact ih
  | emit dm w h1 h2 h3 _ _ _ ih => exact one (simple_emits S.zeroes (hi _ _ h2) h3) ih
  | tick _ _ _ ih => exact one trivial ih
  | touch _ _ _ ih => exact one trivial ih
  | spec _ _ _ _ _ _ _ ih => exact one trivial ih
  | stop dm h1 h2 h3 h4 => exact one trivial fun _ _ => after h4
  | stopCrash dm h1 h2 h3 h4 h5 _ ih =>
    refine one trivial fun a b p hp => ?_
    rcases List.mem_append.mp hp with hp | hp
    · exact after h4 p hp
    · exact one (e := .crash) trivial ih (fun q hq => a q (List.mem_append_right _ hq))
        (fun q hq => b q (List.mem_append_right _ hq)) p hp
  | answer _ ih => exact one trivial ih
  | crash _ _ ih => exact one trivial ih
  | glitch h => exact (noFault h).elim
  | undSet h => exact nomatch h.symm.trans S.undeclared
  | resetDev => exact fun _ h => (h _ List.mem_cons_self _ rfl).elim
  | crashWarm => exact fun h => (h _ List.mem_cons_self rfl).elim
  | glitchPc h => exact (noFault h).elim
  | stopResetDev =>
    exact fun _ h => (h _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)) _ rfl).elim
  | stopCrashWarm =>
    exact fun h => (h _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)) rfl).elim

/-- What an outside party does is of the stage. -/
theorem simple_outside (S : StillHw hw) {outside device : Ctx → Bool} {clearance dom0 : Ctx → Nat} {p : Nat × Ev}
    (hdev : ∀ c, device c = false) (hw1 : p.2 ≠ .crashWarm) (hw2 : ∀ d, p.2 ≠ .resetDev d)
    (H : OutsideAct x hw outside device clearance dom0 c p) : Simple p.2 := by
  rcases H with ⟨m, h⟩ | ⟨h, a, h0, h1, h2, -, hp, hb, -⟩ | ⟨_, _, _, _, h, -⟩ | h | h |
    ⟨_, _, _, _, _, _, _, -, h, -⟩ | ⟨_, _, _, _, _, _, _, _, -, _, h, -⟩ | ⟨d, h, shp, h0, -⟩ | ⟨d, h, shp, h0, -⟩ |
    ⟨_, _, _, _, _, _, _, ⟨h, -⟩ | ⟨h, -⟩⟩ | ⟨l, gn, h⟩ | ⟨_, h⟩
  · rw [h]; trivial
  · rw [h0]
    refine ⟨rfl, by rw [h2]; rfl, by rw [h2]; nofun, fun h3 => ?_, hp, hb.1⟩
    rcases h1 with h1 | h1 <;> exact nomatch h1.symm.trans h3
  · exact nomatch h.symm.trans S.dma
  · rw [h]; trivial
  · exact (hw1 h).elim
  · rw [h]; trivial
  · exact nomatch h.symm.trans S.zeroes
  · rw [h0]; exact (rfl : (none : Option Nat) = none)
  · rw [h0]; trivial
  · exact nomatch h.symm.trans S.signals
  · exact nomatch h.symm.trans (hdev _)
  · rw [h]; trivial
  · exact (hw2 _ h).elim

/-- Every event of an execution of the stage is of the stage. -/
theorem simple_of (S : StillHw hw) (hf : hw.faults = false) (hi : ∀ pc i, code.instr pc = some i → TeamForm i)
    {outside device : Ctx → Bool} {clearance dom0 : Ctx → Nat} {t0 : Ctx → TCtl} {img : Nat → Nat}
    (hdev : ∀ c, device c = false) (X : ExecutionButTime code hw outside device clearance dom0 t0 img x)
    (hT : ∀ c, outside c = false → ∃ evs, x.EventsOf c evs ∧ Thread x code hw c (t0 c) evs) :
    ∀ k e, x.event k = some e → Simple e := by
  have stable : hw.stableHw = false → False := fun h => nomatch h.symm.trans S.stable
  intro k e he
  have ha := X.allowed k e he
  have warm : ∀ k, x.event k ≠ some .crashWarm := fun k h => nomatch (X.allowed k _ h).2.symm.trans S.reset
  have reset : ∀ k d, x.event k ≠ some (.resetDev d) := fun k d h => nomatch (X.allowed k _ h).symm.trans S.reset
  cases hh : e.ofHw with
  | true =>
    cases e with
    | crash => trivial
    | noise => trivial
    | writeBack => trivial
    | clockJump => trivial
    | crashWarm => exact (warm k he).elim
    | fault => exact (ha.elim (fun h => nomatch h.symm.trans hf) stable).elim
    | undRead => exact nomatch ha.1.symm.trans S.undeclared
    | undWrite =>
      exact False.elim ((X.written _ _ _ he).elim (fun h => nomatch h.symm.trans S.undeclared) fun h =>
        nomatch h.1.symm.trans S.quiet)
    | undRegRead => exact nomatch ha.1.symm.trans S.undeclared
    | undSet => exact nomatch ha.1.symm.trans S.undeclared
    | copyOut => exact nomatch ha.1.symm.trans S.resident
    | aliasPage => exact nomatch ha.1.symm.trans S.resident
    | physObs => exact nomatch ha.1.symm.trans S.physical
    | physObsCF => exact nomatch ha.1.symm.trans S.physical
    | restore => exact nomatch ha.symm.trans S.restore
    | fork => exact nomatch ha.symm.trans S.restore
    | hwFlip => exact (ha.elim stable fun h => nomatch h.2.symm.trans S.image).elim
    | drainDev => exact nomatch ha.symm.trans S.dma
    | drainDevTo => exact nomatch (X.lands _ _ _ _ he).1.symm.trans S.dma
    | resetDev => exact (reset k _ he).elim
    | _ => cases hh
  | false =>
    cases ho : outside e.ctx with
    | false =>
      obtain ⟨evs, h1, h2⟩ := hT _ ho
      exact simple_thread S hi h2 (fun p hp h => warm p.1 (h ▸ (h1.2.1 p hp).1))
        (fun p hp d h => reset p.1 d (h ▸ (h1.2.1 p hp).1)) _ (h1.1 k e he (.inl ⟨rfl, hh⟩))
    | true =>
      obtain ⟨evs, h1, -, h2⟩ := X.contexts e.ctx
      have hp := h1.1 k e he (.inl ⟨rfl, hh⟩)
      exact simple_outside S (p := (k, e)) hdev (fun h => warm k (h ▸ he)) (fun d h => reset k d (h ▸ he)) (h2 ho _ hp)

end Gabbro.Core.Lang.M0a.Port
