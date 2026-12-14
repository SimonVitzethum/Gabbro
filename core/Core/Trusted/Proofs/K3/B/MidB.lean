module

public import Core.Trusted.Proofs.K3.B.MidBExec2

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  Satisfiability of the middle-step forms on B against the genuine execution set
  `fun x => ∃ w, M0.execsB p0 {h with isolated := fun _ => false, wall := w} x`: unit paths of
  context `0` with interspersed noise and with an interspersed write-back. The path form is the
  satisfiable core: after the touch the next step of the thread is the silent tick of the jump,
  so the path does not end a unit there.
-/

/-- The predicate of the steps of a unit of `c` in machine B with execution set `E`. -/
def unitPredB (E : Execution → Prop) (outside : Ctx → Bool) (dur : Option (Nat × Nat))
    (c : Nat) : List Ev → Option (Ev × Bool) → Prop :=
  fun s l => (implB E outside dur).actor s l = some c ∧
      (implB E outside dur).error l = false ∨
    (implB E outside dur).actor s l = none ∧ ((implB E outside dur).error l = true ∨
      (implB E outside dur).probe l = some c ∨ (implB E outside dur).peek l = true ∨
      (implB E outside dur).midCan s l c = true)

/-- Satisfiable: a unit path of machine B over the genuine execution set of `p0`, with
    interspersed noise — the send, the noise, its tick and its touch group with the send as
    the counted visible step. -/
theorem implB_mid_noise_realE_erfuellbar :
    ∃ (h : Hw) (ls : List (Option (Ev × Bool))),
      M0.rowsHold p0 h ∧ ∃ n,
        UnitPath (implB (fun x => ∃ w, M0.execsB p0
            { h with isolated := fun _ => false, wall := w } x) (fun _ => false) none)
          0 (unitPredB _ _ _ 0) [] ls [sendEvN, noiseEvN, tickEvN, touchEvN] n ∧ n ≤ 1 := by
  obtain ⟨h, hrows, hdur, htouch, tcell, htouches⟩ := hwNoise_erfuellbar
  set E : Execution → Prop := fun x => ∃ w, M0.execsB p0
    { h with isolated := fun _ => false, wall := w } x with hEdef
  have hexec : E xNoise :=
    ⟨fun _ => 0, xNoise_execsB hdur htouch tcell htouches⟩
  have h1 : (implB E (fun _ => false) none).step []
      (some (sendEvN.untimed, sendEvN.shown (fun _ => false) none [])) [sendEvN] :=
    ⟨sendEvN, xNoise, hexec, fun i hi => by
      have hi' : i < 1 := hi
      interval_cases i <;> rfl, rfl, rfl⟩
  have h2 : (implB E (fun _ => false) none).step [sendEvN]
      (some (noiseEvN.untimed, noiseEvN.shown (fun _ => false) none [sendEvN]))
      [sendEvN, noiseEvN] :=
    ⟨noiseEvN, xNoise, hexec, fun i hi => by
      have hi' : i < 2 := hi
      interval_cases i <;> rfl, rfl, rfl⟩
  have h3 : (implB E (fun _ => false) none).step [sendEvN, noiseEvN]
      (some (tickEvN.untimed, tickEvN.shown (fun _ => false) none [sendEvN, noiseEvN]))
      [sendEvN, noiseEvN, tickEvN] :=
    ⟨tickEvN, xNoise, hexec, fun i hi => by
      have hi' : i < 3 := hi
      interval_cases i <;> rfl, rfl, rfl⟩
  have h4 : (implB E (fun _ => false) none).step [sendEvN, noiseEvN, tickEvN]
      (some (touchEvN.untimed, touchEvN.shown (fun _ => false) none [sendEvN, noiseEvN]))
      [sendEvN, noiseEvN, tickEvN, touchEvN] :=
    ⟨touchEvN, xNoise, hexec, fun i hi => by
      have hi' : i < 4 := hi
      interval_cases i <;> rfl, rfl, rfl⟩
  have hmid : (implB E (fun _ => false) none).midCan [sendEvN]
      (some (noiseEvN.untimed, noiseEvN.shown (fun _ => false) none [sendEvN])) 0 = true :=
    rfl
  refine ⟨h, [some (sendEvN.untimed, sendEvN.shown (fun _ => false) none []),
    some (noiseEvN.untimed, noiseEvN.shown (fun _ => false) none [sendEvN]),
    some (tickEvN.untimed, tickEvN.shown (fun _ => false) none [sendEvN, noiseEvN]),
    some (touchEvN.untimed, touchEvN.shown (fun _ => false) none
      [sendEvN, noiseEvN, tickEvN])], hrows, 1, ?_, Nat.le_refl 1⟩
  exact UnitPath.cons h1 (Or.inl ⟨rfl, rfl⟩) (UnitPath.cons h2
    (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr hmid))⟩) (UnitPath.cons h3
    (Or.inl ⟨rfl, rfl⟩) (UnitPath.cons h4 (Or.inl ⟨rfl, rfl⟩) (.nil _))))

/-- Satisfiable: a unit path of machine B over the genuine execution set of `p0`, with
    interspersed write-back — the send, the write-back, its tick and its touch group with the
    send as the counted visible step, under crashing hardware. -/
theorem implB_mid_writeBack_realE_erfuellbar :
    ∃ (h : Hw) (ls : List (Option (Ev × Bool))),
      (∀ ins w v, h.dur ins w v = 1) ∧ (∀ w ins t, h.touch w ins t = 0) ∧
      (∀ d, h.timingCell d = 0) ∧ (∀ cell, h.outsideTouches cell = true) ∧
      h.crashes = true ∧ ∃ n,
        UnitPath (implB (fun x => ∃ w, M0.execsB p0
            { h with isolated := fun _ => false, wall := w } x) (fun _ => false) none)
          0 (unitPredB _ _ _ 0) [] ls [sendEvN, wbEvN, tickEvN, touchEvN] n ∧ n ≤ 1 := by
  obtain ⟨h0, -, hdur, htouch, tcell, htouches⟩ := hwNoise_erfuellbar
  set h : Hw := { h0 with crashes := true } with hhdef
  set E : Execution → Prop := fun x => ∃ w, M0.execsB p0
    { h with isolated := fun _ => false, wall := w } x with hEdef
  have hexec : E xWB :=
    ⟨fun _ => 0, xWB_execsB hdur htouch tcell htouches rfl⟩
  have h1 : (implB E (fun _ => false) none).step []
      (some (sendEvN.untimed, sendEvN.shown (fun _ => false) none [])) [sendEvN] :=
    ⟨sendEvN, xWB, hexec, fun i hi => by
      have hi' : i < 1 := hi
      interval_cases i <;> rfl, rfl, rfl⟩
  have h2 : (implB E (fun _ => false) none).step [sendEvN]
      (some (wbEvN.untimed, wbEvN.shown (fun _ => false) none [sendEvN]))
      [sendEvN, wbEvN] :=
    ⟨wbEvN, xWB, hexec, fun i hi => by
      have hi' : i < 2 := hi
      interval_cases i <;> rfl, rfl, rfl⟩
  have h3 : (implB E (fun _ => false) none).step [sendEvN, wbEvN]
      (some (tickEvN.untimed, tickEvN.shown (fun _ => false) none [sendEvN, wbEvN]))
      [sendEvN, wbEvN, tickEvN] :=
    ⟨tickEvN, xWB, hexec, fun i hi => by
      have hi' : i < 3 := hi
      interval_cases i <;> rfl, rfl, rfl⟩
  have h4 : (implB E (fun _ => false) none).step [sendEvN, wbEvN, tickEvN]
      (some (touchEvN.untimed, touchEvN.shown (fun _ => false) none [sendEvN, wbEvN]))
      [sendEvN, wbEvN, tickEvN, touchEvN] :=
    ⟨touchEvN, xWB, hexec, fun i hi => by
      have hi' : i < 4 := hi
      interval_cases i <;> rfl, rfl, rfl⟩
  have hmid : (implB E (fun _ => false) none).midCan [sendEvN]
      (some (wbEvN.untimed, wbEvN.shown (fun _ => false) none [sendEvN])) 0 = true :=
    rfl
  refine ⟨h, [some (sendEvN.untimed, sendEvN.shown (fun _ => false) none []),
    some (wbEvN.untimed, wbEvN.shown (fun _ => false) none [sendEvN]),
    some (tickEvN.untimed, tickEvN.shown (fun _ => false) none [sendEvN, wbEvN]),
    some (touchEvN.untimed, touchEvN.shown (fun _ => false) none
      [sendEvN, wbEvN, tickEvN])], hdur, htouch, tcell, htouches, rfl, 1, ?_, Nat.le_refl 1⟩
  exact UnitPath.cons h1 (Or.inl ⟨rfl, rfl⟩) (UnitPath.cons h2
    (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr hmid))⟩) (UnitPath.cons h3
    (Or.inl ⟨rfl, rfl⟩) (UnitPath.cons h4 (Or.inl ⟨rfl, rfl⟩) (.nil _))))

end Gabbro.Core.Goal
