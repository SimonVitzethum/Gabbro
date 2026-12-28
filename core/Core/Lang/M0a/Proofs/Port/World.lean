module

public import Core.Lang.M0a.Proofs.Decls.Rows
public import Core.Trusted.Proofs.Code

/-
  What two hardware choices that hold the rows of the stage and agree on what the goal lets differ share: everything
  a program of the stage or an outside party can meet but time and transient runs (`SameWorld`). An instruction and an
  outside step of the one are an instruction and an outside step of the other, at the other's durations.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.Port

open Gabbro.Core.Ref

/-- The rows of the stage that say what the hardware and undeclared parties may not do. -/
structure StillHw (hw : Hw) : Prop where
  cpu : hw.cpuFaults = false
  mca : hw.mca = true
  dma : hw.dmaCoherent = true
  image : hw.imageIntact = true
  flush : hw.iommuFlushOnRevoke = true
  signals : hw.noSignals = true
  undeclared : hw.noUndeclaredAccess = true
  quiet : hw.deviceReadsQuiet = true
  resident : hw.residentPrivate = true
  physical : hw.noPhysicalObservation = true
  restore : hw.noRestore = true
  stable : hw.stableHw = true
  reset : hw.noPartialReset = true
  zeroes : hw.zeroesFresh = true
  pool : hw.pool = none

/-- Two hardware choices that differ, for a program of the stage, in time and transient runs only. -/
structure SameWorld (hw hw' : Hw) : Prop where
  here : StillHw hw
  there : StillHw hw'
  confined : hw.confined = hw'.confined
  faults : hw.faults = hw'.faults
  crashes : hw.crashes = hw'.crashes
  page : hw.pageWords = hw'.pageWords

/-- The premise is satisfiable: two such choices with different durations. -/
theorem sameWorld_erfuellbar : ∃ hw hw' : Hw, SameWorld hw hw' ∧ hw.dur ≠ hw'.dur := by
  let a : Hw := { hwZero with
    mca := true, dmaCoherent := true, imageIntact := true, iommuFlushOnRevoke := true, noSignals := true,
    stableHw := true, noPartialReset := true, zeroesFresh := true, deviceReadsQuiet := true }
  refine ⟨a, { a with dur := fun _ _ _ => 1 }, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, fun h => ?_⟩
  exact absurd (congrFun (congrFun (congrFun h .stop) 0) ⟨0, fun _ => 0, 0, []⟩) (Nat.zero_ne_one)

/-! ### Steps at other durations -/

/-- The same step of A but for its duration. -/
inductive Retimed : Step → Step → Prop
  | same (r : Step) : Retimed r r
  | alloc (c : Ctx) (base size : Nat) (label : Label) (kind : Kind) (purpose d d' : Nat)
      (layout : Nat → Option (Nat × Nat)) (exec : Bool) (shape : Nat) :
      Retimed (.alloc c base size label kind purpose d layout exec shape)
        (.alloc c base size label kind purpose d' layout exec shape)
  | allocFail (c : Ctx) (size : Nat) (label : Label) (kind : Kind) (purpose d d' : Nat)
      (layout : Nat → Option (Nat × Nat)) (exec : Bool) (owner : Domain) (shape : Nat) :
      Retimed (.allocFail c size label kind purpose d layout exec owner shape)
        (.allocFail c size label kind purpose d' layout exec owner shape)
  | free (c : Ctx) (via : Cap) (d d' shape : Nat) : Retimed (.free c via d shape) (.free c via d' shape)
  | access (c : Ctx) (via : Cap) (ev : Event) (auth : Option Msg) (d d' : Nat) :
      Retimed (.access c via ev auth d) (.access c via ev auth d')
  | tick (c : Ctx) (d d' : Nat) (rd : Bool) : Retimed (.tick c d rd) (.tick c d' rd)

/-- The states differ only in the measured time, that of the taking of a lock included, and in the label of the pool. -/
inductive ButClock (s : State) : State → Prop
  | mk (ticks : List (Ctx × Domain × Nat)) (archElapsed : Domain → Nat) (acquiredAt : Nat → Nat)
      (poolLab : Nat) : ButClock s { s with
        ticks := ticks, archElapsed := archElapsed, acquiredAt := acquiredAt, poolLab := poolLab }

theorem ButClock.refl (s : State) : ButClock s s := .mk s.ticks s.archElapsed s.acquiredAt s.poolLab

theorem ButClock.apply {s s' : State} (h : ButClock s s') {r r' : Step} (hr : Retimed r r') :
    ButClock (r.apply s) (r'.apply s') := by
  cases h with
  | mk e a q b =>
    cases hr with
    | same r => cases r <;> exact .mk _ _ _ _
    | _ => exact .mk _ _ _ _

/-- A step that is timing alone. -/
def onlyTime : Step → Bool
  | .touch .. | .spec .. | .noise .. | .clockJump .. => true
  | _ => false

theorem ButClock.drop {s s' : State} (h : ButClock s s') {r : Step} (hr : onlyTime r = true) :
    ButClock (r.apply s) s' := by
  cases h with
  | mk e a q b => cases r <;> first | exact .mk _ _ _ _ | cases hr

theorem ButClock.add {s s' : State} (h : ButClock s s') {r : Step} (hr : onlyTime r = true) :
    ButClock s (r.apply s') := by
  cases h with
  | mk e a q b => cases r <;> first | exact .mk _ _ _ _ | cases hr

section
variable {hw hw' : Hw} (W : SameWorld hw hw')
include W

/-- An instruction of the stage does the same on both, at any duration and with any clock. -/
theorem SameWorld.exec {s s' : State} (hs : ButClock s s') {c : Ctx} {l l' : Ctl} {d : Nat} {tl : List (Ctx × Nat)}
    {i : Instr} {r : Option Step} (hi : TeamForm i) (h : Exec hw s c l d tl i r l') (d' : Nat)
    (tl' : List (Ctx × Nat)) : ∃ r', Exec hw' s' c l d' tl' i r' l' ∧ Option.Rel Retimed r r' := by
  have hr : s.room hw = s'.room hw' := by
    rw [State.room_none W.here.pool, State.room_none W.there.pool]
    cases hs
    rfl
  cases hs with
  | mk e a q b =>
    cases h with
    | const => exact ⟨_, .const .., .none⟩
    | arith => exact ⟨_, .arith .., .none⟩
    | jump => exact ⟨_, .jump .., .none⟩
    | branchTaken _ _ h => exact ⟨_, .branchTaken _ _ h, .none⟩
    | branchNext _ _ h => exact ⟨_, .branchNext _ _ h, .none⟩
    | take => exact ⟨_, .take .., .none⟩
    | msgPresent => exact ⟨_, .msgPresent .., .none⟩
    | msgPayload => exact ⟨_, .msgPayload .., .none⟩
    | ask => exact ⟨_, .ask _, .some (.same _)⟩
    | assert => exact ⟨_, .assert _, .some (.same _)⟩
    | stop => exact ⟨_, .stop, .some (.same _)⟩
    | send => exact ⟨_, .send .., .some (.same _)⟩
    | spawn => exact ⟨_, .spawn .., .some (.same _)⟩
    | spawnFail => exact ⟨_, .spawnFail .., .some (.same _)⟩
    | join _ h => exact ⟨_, .join _ h, .some (.same _)⟩
    | lock _ _ h1 h2 => exact ⟨_, .lock _ _ h1 h2, .some (.same _)⟩
    | lockWait _ _ h => exact ⟨_, .lockWait _ _ h, .some (.same _)⟩
    | unlock => exact ⟨_, .unlock _, .some (.same _)⟩
    | mark => exact ⟨_, .mark _, .some (.same _)⟩
    | require => exact ⟨_, .require _, .some (.same _)⟩
    | share => exact ⟨_, .share .., .some (.same _)⟩
    | grant => exact ⟨_, .grant .., .some (.same _)⟩
    | pick => exact ⟨_, .pick .., .none⟩
    | free => exact ⟨_, .free _, .some (.free ..)⟩
    | load => exact ⟨_, .load .., .some (.access ..)⟩
    | store => exact ⟨_, .store .., .some (.access ..)⟩
    | allocS k st size label kind purpose layout exec base h1 h2 h3 h4 h5 h6 h7 =>
      rw [W.page] at h2
      rw [hr]
      exact ⟨_, .allocS _ _ _ _ _ _ _ _ base h1 h2 h3 h4 h5 h6 (Hw.inPool_none W.there.pool), .some (.alloc ..)⟩
    | allocSFail =>
      rw [hr]
      exact ⟨_, .allocSFail _ _ _ _ _ _ _ _ (Hw.refuses_none W.there.pool), .some (.allocFail ..)⟩
    | allocSFresh _ _ _ _ _ _ _ _ _ _ h => exact nomatch h.symm.trans W.here.zeroes
    | _ => exact hi.elim

/-- An outside step of the one is one of the other, where no question is random. -/
theorem SameWorld.outside {decl : Decl} (hq : ∀ q, decl.random q = []) {s s' : State} (hs : ButClock s s') {r : Step}
    (h : OutsideStep decl hw hw.confined hw.faults hw.crashes s r) :
    OutsideStep decl hw' hw'.confined hw'.faults hw'.crashes s' r := by
  have A := W.here
  have B := W.there
  have O : ∀ b n, hw.OffPool b n = hw'.OffPool b n := fun b n => by rw [Hw.OffPool, Hw.OffPool, A.pool, B.pool]
  cases hs with
  | mk e a q b =>
    cases r with
    | recv c m => exact ⟨h.1, h.2.1, h.2.2.1, fun hn => (hn (hq _)).elim⟩
    | drainDevTo => exact nomatch h.1.symm.trans A.dma
    | _ =>
      simp only [OutsideStep, ConfinedReach, StaleReach, StaleAllowed, OnPages, A.dma, B.dma, A.image, B.image,
        A.flush, B.flush, A.signals, B.signals, A.undeclared, B.undeclared, A.resident, B.resident, A.physical,
        A.quiet, B.quiet,
        B.physical, A.restore, B.restore, A.stable, B.stable, A.reset, B.reset, A.zeroes, B.zeroes, W.confined,
        W.faults, W.crashes, W.page, O] at h ⊢ <;> first | exact h | exact h.elim

end

end Gabbro.Core.Lang.M0a.Port
