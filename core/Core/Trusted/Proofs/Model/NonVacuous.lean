module

public import Core.Trusted.Proofs.Model.Trace
public import Core.Trusted.Proofs.Ref.RealizationProofs

/-
  `coreRealization` is not degenerate: three small accepted programs together emit every constructor of
  `Ref.Step` at a reachable step (one of them runs in a persistence domain, so a crash occurs), and the
  empty program is rejected. With `correct_of_nonVacuous` this gives `Realization.Correct coreRealization`.
-/

@[expose] public section

namespace Gabbro.Core.Model

open Gabbro.Core.Ref

/-- Memory operations: allocate, write, read, persist, protect, erase, free,
    quarantine, revoke, take back, end. -/
def witnessMemory : Program where
  code := [.op (.alloc (.imm 10) (.imm 2) 0 .data 0 0 0), .op (.store 0 (.imm 1) .na (.imm 0) none 0),
    .op (.load 0 (.imm 0) .na 0 none 0), .op (.persist 0), .op (.protect 0 0), .op (.erase 0),
    .op (.free 0 0), .op (.alloc (.imm 20) (.imm 1) 0 .data 0 0 1), .op (.quarantine 1),
    .op (.alloc (.imm 30) (.imm 1) 0 .data 0 0 2), .op (.revoke 2),
    .op (.alloc (.imm 40) (.imm 1) 0 .data 0 0 3), .op (.takeBack 3), .op .halt]
  groups := fun _ => []
  dom0 := 0
  budget := fun _ => none
  ctDuration := 0
  persistent := false
  inputs := fun _ => 0

/-- Keys, wrapping, constant-time comparison, devices and arrival at a barrier. -/
def witnessCrypto : Program where
  code := [.op (.alloc (.imm 60) (.imm 1) 0 .key 5 0 0), .op (.alloc (.imm 70) (.imm 1) 0 .data 0 0 1),
    .op (.alloc (.imm 80) (.imm 1) 0 .device 0 0 2), .op (.crypto 0 none 5 none 0), .op (.wrap 0 1),
    .op (.ctEq 0 1 0), .op (.devicePhase 2 (.imm 1)), .op (.free 0 0), .op (.free 1 0), .op (.free 2 0),
    .op (.arrive 7), .op .halt]
  groups := fun _ => [0]
  dom0 := 0
  budget := fun _ => none
  ctDuration := 0
  persistent := false
  inputs := fun _ => 0

/-- Messages, clock, domains, locks, fences, barriers, jumps, suspension, grants and contexts, in a
    persistence domain. -/
def witnessControl : Program where
  code := [.op (.ask 1), .op (.recv 1 0 0 0), .op (.send 2 0 (.imm 0) 0 false none), .op (.clockRead 1),
    .op (.switchDomain 1), .op (.lockAcquire 3 1), .op (.lockRelease 3), .op (.fence .sc), .op (.arrive 7),
    .op (.barrier 7), .op (.declare 12), .op (.jump 12), .op .suspend, .op (.resume 0),
    .op (.alloc (.imm 50) (.imm 1) 0 .data 0 0 0), .op (.grant (.imm 0) 0 none), .take 1, .op (.free 1 0),
    .op (.spawn 21 0 2), .op (.join (.reg 2)), .op (.stopCore 0), .op .halt]
  groups := fun _ => [0]
  dom0 := 0
  budget := fun _ => none
  ctDuration := 0
  persistent := true
  inputs := fun _ => 0

/-- A program without instructions runs past its end at once. -/
def witnessRejected : Program := { witnessCrypto with code := [] }

theorem witnessMemory_accepted : Accepted witnessMemory := rfl
theorem witnessCrypto_accepted : Accepted witnessCrypto := rfl
theorem witnessControl_accepted : Accepted witnessControl := rfl

theorem witnessRejected_rejected : ¬ Accepted witnessRejected := fun h => by cases h

/-- The `j`-th step of the executed run of an accepted program is emitted at a reachable step. -/
theorem occursIdx {p : Program} (hp : Accepted p) {j i : Nat}
    (hj : ((trace p p.fuel (Sys.init p) Book.empty)[j]?).map Step.ctorIdx = some i) :
    ∃ s e t r', Reaches (MStep p) (Sys.init p) s ∧ MStep p s e t ∧ emit e = some r' ∧ r'.ctorIdx = i := by
  cases hr : (trace p p.fuel (Sys.init p) Book.empty)[j]? with
  | none =>
      rw [hr] at hj
      cases hj
  | some r =>
      rw [hr] at hj
      cases hj
      obtain ⟨s, e, t, h1, h2, h3⟩ := trace_reach _ _ _ hp (bookInv_init p) r (List.mem_of_getElem? hr)
      exact ⟨s, e, t, r, h1, h2, h3, rfl⟩

/-- A crash occurs at the start of the program in a persistence domain. -/
theorem crash_occurs : ∃ s e t r', Reaches (MStep witnessControl) (Sys.init witnessControl) s ∧
    MStep witnessControl s e t ∧ emit e = some r' ∧ r'.ctorIdx = Step.crash.ctorIdx := by
  have hp := witnessControl_accepted
  unfold Accepted at hp
  rw [show witnessControl.fuel = (witnessControl.fuel - 1) + 1 from rfl] at hp
  simp only [runOk, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨_, h2⟩, _⟩, _⟩ := hp
  have hg := guardB_sound (bookInv_init witnessControl) (right_of_imp h2 rfl)
  refine ⟨_, _, _, _, .refl _, .crash rfl ?_ hg, rfl, rfl⟩
  intro hf
  rcases hf with hh | hall
  · cases hh
  · have := hall 0 (Nat.zero_lt_one) (CtxState.start 0) rfl
    cases this

/-- Every constructor of `Ref.Step` is emitted at a reachable step of an accepted program, an accepted
    program exists and a rejected one. -/
theorem coreRealization_nonVacuous : coreRealization.NonVacuous := by
  refine ⟨⟨witnessCrypto, witnessCrypto_accepted⟩, ⟨witnessRejected, witnessRejected_rejected⟩, ?_⟩
  intro r
  cases r with
  | alloc => exact ⟨witnessMemory, witnessMemory_accepted, occursIdx witnessMemory_accepted (j := 0) rfl⟩
  | access => exact ⟨witnessMemory, witnessMemory_accepted, occursIdx witnessMemory_accepted (j := 1) rfl⟩
  | persist => exact ⟨witnessMemory, witnessMemory_accepted, occursIdx witnessMemory_accepted (j := 3) rfl⟩
  | protect => exact ⟨witnessMemory, witnessMemory_accepted, occursIdx witnessMemory_accepted (j := 4) rfl⟩
  | erase => exact ⟨witnessMemory, witnessMemory_accepted, occursIdx witnessMemory_accepted (j := 5) rfl⟩
  | free => exact ⟨witnessMemory, witnessMemory_accepted, occursIdx witnessMemory_accepted (j := 6) rfl⟩
  | quarantine =>
      exact ⟨witnessMemory, witnessMemory_accepted, occursIdx witnessMemory_accepted (j := 8) rfl⟩
  | revoke => exact ⟨witnessMemory, witnessMemory_accepted, occursIdx witnessMemory_accepted (j := 10) rfl⟩
  | takeBack =>
      exact ⟨witnessMemory, witnessMemory_accepted, occursIdx witnessMemory_accepted (j := 12) rfl⟩
  | endCtx => exact ⟨witnessMemory, witnessMemory_accepted, occursIdx witnessMemory_accepted (j := 13) rfl⟩
  | crash => exact ⟨witnessControl, witnessControl_accepted, crash_occurs⟩
  | crypto => exact ⟨witnessCrypto, witnessCrypto_accepted, occursIdx witnessCrypto_accepted (j := 3) rfl⟩
  | wrap => exact ⟨witnessCrypto, witnessCrypto_accepted, occursIdx witnessCrypto_accepted (j := 4) rfl⟩
  | ctEq => exact ⟨witnessCrypto, witnessCrypto_accepted, occursIdx witnessCrypto_accepted (j := 5) rfl⟩
  | devicePhase =>
      exact ⟨witnessCrypto, witnessCrypto_accepted, occursIdx witnessCrypto_accepted (j := 6) rfl⟩
  | ask => exact ⟨witnessControl, witnessControl_accepted, occursIdx witnessControl_accepted (j := 0) rfl⟩
  | recv => exact ⟨witnessControl, witnessControl_accepted, occursIdx witnessControl_accepted (j := 1) rfl⟩
  | send => exact ⟨witnessControl, witnessControl_accepted, occursIdx witnessControl_accepted (j := 2) rfl⟩
  | clockRead =>
      exact ⟨witnessControl, witnessControl_accepted, occursIdx witnessControl_accepted (j := 3) rfl⟩
  | switchDomain =>
      exact ⟨witnessControl, witnessControl_accepted, occursIdx witnessControl_accepted (j := 4) rfl⟩
  | lockAcquire =>
      exact ⟨witnessControl, witnessControl_accepted, occursIdx witnessControl_accepted (j := 5) rfl⟩
  | lockRelease =>
      exact ⟨witnessControl, witnessControl_accepted, occursIdx witnessControl_accepted (j := 6) rfl⟩
  | fence => exact ⟨witnessControl, witnessControl_accepted, occursIdx witnessControl_accepted (j := 7) rfl⟩
  | barrier =>
      exact ⟨witnessControl, witnessControl_accepted, occursIdx witnessControl_accepted (j := 9) rfl⟩
  | declare =>
      exact ⟨witnessControl, witnessControl_accepted, occursIdx witnessControl_accepted (j := 10) rfl⟩
  | jump => exact ⟨witnessControl, witnessControl_accepted, occursIdx witnessControl_accepted (j := 11) rfl⟩
  | suspend =>
      exact ⟨witnessControl, witnessControl_accepted, occursIdx witnessControl_accepted (j := 12) rfl⟩
  | resume =>
      exact ⟨witnessControl, witnessControl_accepted, occursIdx witnessControl_accepted (j := 13) rfl⟩
  | grant => exact ⟨witnessControl, witnessControl_accepted, occursIdx witnessControl_accepted (j := 15) rfl⟩
  | spawn => exact ⟨witnessControl, witnessControl_accepted, occursIdx witnessControl_accepted (j := 17) rfl⟩
  | join => exact ⟨witnessControl, witnessControl_accepted, occursIdx witnessControl_accepted (j := 19) rfl⟩
  | stopCore =>
      exact ⟨witnessControl, witnessControl_accepted, occursIdx witnessControl_accepted (j := 20) rfl⟩
  | arrive => exact ⟨witnessCrypto, witnessCrypto_accepted, occursIdx witnessCrypto_accepted (j := 10) rfl⟩

/-- The single claim of the whole model holds for the model machine: it is not degenerate, and every
    run of every program satisfies all guarantees on the reference run it emits. -/
theorem coreRealization_correct : Realization.Correct coreRealization :=
  Realization.correct_of_nonVacuous coreRealization coreRealization_nonVacuous

end Gabbro.Core.Model
