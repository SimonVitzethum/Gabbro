module

public import Core.Trusted.Proofs.Platform.S.Satisfiable
public import Core.Trusted.Platform.S.IdealS

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.S
open Gabbro.Core.IdealRun

/-!
  Satisfiability of the middle-step forms on S (`midSCan`): the drain of a buffered store and
  samples of the last quotient and remainder standing inside a unit path behind a silent `cmp`
  of thread `0`, on the witnessed image read at a constant `cmp` code.
-/

/-- The image whose every instruction is the silent `cmp rax rax`. -/
def cmpImg : SImage := { witImg with code := fun _ => some (.cmp .rax .rax) }

/-- The hardware with sampling on, so a quotient or remainder sample stands. -/
def sampHw : SHw := { shwZero with sampling := true }

/-- Thread `0` of the buffered start state: the started thread with one buffered store. -/
def bufThread : Thread :=
  { Thread.start genericOs.startRegs genericOs.startFlags with buf := [⟨0, [1]⟩] }

/-- The start state with thread `0` carrying one buffered store of one byte at address `0`. -/
def bufState : SState :=
  { SState.start genericOs with
    threads := fun j => if j = 0 then some bufThread else none }

/-- Thread `0` after its `cmp`: advanced, flags from the comparison, buffer kept. -/
def cmpThread : Thread :=
  { bufThread.next with
    flags := cmpFlags (word (genericOs.startRegs .rax)) (word (genericOs.startRegs .rax)) }

/-- The successor of the buffered start state under the silent `cmp` of thread `0`. -/
def cmpSucc : SState :=
  ⟨fun j => if j = 0 then some cmpThread else bufState.threads j, fun _ => 0, fun _ => 0,
    [], 0, (0, 0), [], [], []⟩

/-- The predicate of the steps of a unit of `k` in machine S. -/
def unitPredS (img : SImage) (os : Os) (hw : SHw) (k : Nat) :
    SState → Option (SEv × List (Nat × Nat × Nat)) → Prop :=
  fun s l => (implS img os hw).actor s l = some k ∧ (implS img os hw).error l = false ∨
    (implS img os hw).actor s l = none ∧ ((implS img os hw).error l = true ∨
      (implS img os hw).probe l = some k ∨ (implS img os hw).peek l = true ∨
      (implS img os hw).midCan s l k = true)

/-- The silent `cmp` of thread `0` runs from the buffered start state to its successor. -/
theorem bufState_exec_cmp :
    SStep cmpImg.code genericOs sampHw bufState (.exec 0 0) cmpSucc :=
  @SStep.exec cmpImg.code genericOs sampHw bufState 0 bufThread cmpThread (.cmp .rax .rax)
    (fun _ => 0) rfl rfl rfl rfl rfl (Exec.cmp .rax .rax)
    (fun n h => by change (none : Option Nat) = some n at h; cases h)
    (by intro h; cases h)
    (by intro o r h; rcases h with h | h <;> cases h)

/-- Thread `0` has an open unit in the buffered start state: its `cmp` there is silent. -/
theorem openUnitS_bufState :
    openUnitS cmpImg genericOs sampHw bufState 0 :=
  ⟨.exec 0 0, cmpSucc, bufState_exec_cmp, rfl, rfl⟩

/-- Thread `0` still has an open unit in the successor state: the next `cmp` is silent. -/
theorem openUnitS_cmpSucc :
    openUnitS cmpImg genericOs sampHw cmpSucc 0 :=
  ⟨.exec 0 1, _, @SStep.exec cmpImg.code genericOs sampHw cmpSucc 0 cmpThread _ (.cmp .rax .rax)
    _ rfl rfl rfl rfl rfl (Exec.cmp .rax .rax)
    (fun n h => by change (none : Option Nat) = some n at h; cases h)
    (by intro h; cases h)
    (by intro o r h; rcases h with h | h <;> cases h), rfl, rfl⟩

/-- Satisfiable: a unit path on S whose silent `cmp` of thread `0` is followed by the drain of
    its buffered store standing inside the path (shown, counting not). -/
theorem implS_mid_drain_erfuellbar :
    ∃ (img : SImage) (os : Os) (hw : SHw) (s t : SState),
      UnitPath (implS img os hw) 0 (unitPredS img os hw 0) s
        [some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0)),
         some (.drain 0 ⟨0, [1]⟩,
           touchedWords cmpImg genericOs cmpSucc (.drain 0 ⟨0, [1]⟩))] t 0 := by
  have hstepDrain : ∃ w, SStep cmpImg.code genericOs sampHw cmpSucc
      (.drain 0 ⟨0, [1]⟩) w := ⟨_, SStep.drain rfl rfl⟩
  obtain ⟨w, hstepDrain⟩ := hstepDrain
  refine ⟨cmpImg, genericOs, sampHw, bufState, w, ?_⟩
  have hstepExecImpl : (implS cmpImg genericOs sampHw).step bufState
      (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) cmpSucc :=
    ⟨.exec 0 0, rfl, bufState_exec_cmp⟩
  have hpExec : unitPredS cmpImg genericOs sampHw 0 bufState
      (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) :=
    Or.inl ⟨rfl, rfl⟩
  have hstepDrainImpl : (implS cmpImg genericOs sampHw).step cmpSucc
      (some (.drain 0 ⟨0, [1]⟩, touchedWords cmpImg genericOs cmpSucc (.drain 0 ⟨0, [1]⟩))) w :=
    ⟨.drain 0 ⟨0, [1]⟩, rfl, hstepDrain⟩
  have hmid : (implS cmpImg genericOs sampHw).midCan cmpSucc
      (some (.drain 0 ⟨0, [1]⟩, touchedWords cmpImg genericOs cmpSucc (.drain 0 ⟨0, [1]⟩)))
      0 = true := by
    classical
    have h1 : (implS cmpImg genericOs sampHw).midCan cmpSucc
        (some (.drain 0 ⟨0, [1]⟩, touchedWords cmpImg genericOs cmpSucc (.drain 0 ⟨0, [1]⟩)))
        0 = decide (0 = 0 ∧ openUnitS cmpImg genericOs sampHw cmpSucc 0) := rfl
    rw [h1, decide_eq_true_eq]
    exact ⟨rfl, openUnitS_cmpSucc⟩
  have hpDrain : unitPredS cmpImg genericOs sampHw 0 cmpSucc
      (some (.drain 0 ⟨0, [1]⟩, touchedWords cmpImg genericOs cmpSucc (.drain 0 ⟨0, [1]⟩))) :=
    Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr hmid))⟩
  have hcontribDrain : (if (implS cmpImg genericOs sampHw).visible
      (some (.drain 0 ⟨0, [1]⟩, touchedWords cmpImg genericOs cmpSucc (.drain 0 ⟨0, [1]⟩))) &&
      !(implS cmpImg genericOs sampHw).midCan cmpSucc
        (some (.drain 0 ⟨0, [1]⟩, touchedWords cmpImg genericOs cmpSucc (.drain 0 ⟨0, [1]⟩)))
        0 then 1 else 0) = 0 := by
    rw [hmid]
    rfl
  have hcontribExec : (if (implS cmpImg genericOs sampHw).visible
      (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) &&
      !(implS cmpImg genericOs sampHw).midCan bufState
        (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) 0
      then 1 else 0) = 0 := rfl
  have hupDrain : UnitPath (implS cmpImg genericOs sampHw) 0
      (unitPredS cmpImg genericOs sampHw 0) cmpSucc
      [some (.drain 0 ⟨0, [1]⟩, touchedWords cmpImg genericOs cmpSucc (.drain 0 ⟨0, [1]⟩))]
      w 0 := by
    have hnil : UnitPath (implS cmpImg genericOs sampHw) 0
        (unitPredS cmpImg genericOs sampHw 0) w [] w 0 :=
      UnitPath.nil (M := implS cmpImg genericOs sampHw) (c := 0)
        (P := unitPredS cmpImg genericOs sampHw 0) w
    have h := UnitPath.cons hstepDrainImpl hpDrain hnil
    rw [hcontribDrain] at h
    exact h
  exact hcontribExec ▸ UnitPath.cons hstepExecImpl hpExec hupDrain

/-- Satisfiable: a unit path on S whose silent `cmp` of thread `0` is followed by a sample of
    the last quotient standing inside the path (shown, counting not). -/
theorem implS_mid_quot_erfuellbar :
    ∃ (img : SImage) (os : Os) (hw : SHw) (s t : SState),
      UnitPath (implS img os hw) 0 (unitPredS img os hw 0) s
        [some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0)),
         some (.sampled Src.quot 0,
           touchedWords cmpImg genericOs cmpSucc (.sampled Src.quot 0))] t 0 := by
  have hstepQuot : SStep cmpImg.code genericOs sampHw cmpSucc (.sampled Src.quot 0) cmpSucc := by
    refine @SStep.sampled cmpImg.code genericOs sampHw cmpSucc Src.quot 0 (Or.inl rfl) ?_
      (by omega) rfl
    constructor
    · intro j r h
      cases h
    · intro j h
      cases h
  refine ⟨cmpImg, genericOs, sampHw, bufState, cmpSucc, ?_⟩
  have hstepExecImpl : (implS cmpImg genericOs sampHw).step bufState
      (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) cmpSucc :=
    ⟨.exec 0 0, rfl, bufState_exec_cmp⟩
  have hpExec : unitPredS cmpImg genericOs sampHw 0 bufState
      (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) :=
    Or.inl ⟨rfl, rfl⟩
  have hstepQuotImpl : (implS cmpImg genericOs sampHw).step cmpSucc
      (some (.sampled Src.quot 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.quot 0)))
      cmpSucc :=
    ⟨.sampled Src.quot 0, rfl, hstepQuot⟩
  have hmid : (implS cmpImg genericOs sampHw).midCan cmpSucc
      (some (.sampled Src.quot 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.quot 0)))
      0 = true := by
    classical
    have hstep : (implS cmpImg genericOs sampHw).midCan cmpSucc
        (some (.sampled Src.quot 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.quot 0))) 0 =
        decide (openUnitS cmpImg genericOs sampHw cmpSucc 0) := rfl
    rw [hstep, decide_eq_true_eq]
    exact openUnitS_cmpSucc
  have hpQuot : unitPredS cmpImg genericOs sampHw 0 cmpSucc
      (some (.sampled Src.quot 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.quot 0))) :=
    Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr hmid))⟩
  have hcontribQuot : (if (implS cmpImg genericOs sampHw).visible
      (some (.sampled Src.quot 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.quot 0))) &&
      !(implS cmpImg genericOs sampHw).midCan cmpSucc
        (some (.sampled Src.quot 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.quot 0)))
        0 then 1 else 0) = 0 := by
    rw [hmid]
    rfl
  have hcontribExec : (if (implS cmpImg genericOs sampHw).visible
      (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) &&
      !(implS cmpImg genericOs sampHw).midCan bufState
        (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) 0
      then 1 else 0) = 0 := rfl
  have hupQuot : UnitPath (implS cmpImg genericOs sampHw) 0
      (unitPredS cmpImg genericOs sampHw 0) cmpSucc
      [some (.sampled Src.quot 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.quot 0))]
      cmpSucc 0 := by
    have hnil : UnitPath (implS cmpImg genericOs sampHw) 0
        (unitPredS cmpImg genericOs sampHw 0) cmpSucc [] cmpSucc 0 :=
      UnitPath.nil (M := implS cmpImg genericOs sampHw) (c := 0)
        (P := unitPredS cmpImg genericOs sampHw 0) cmpSucc
    have h := UnitPath.cons hstepQuotImpl hpQuot hnil
    rw [hcontribQuot] at h
    exact h
  exact hcontribExec ▸ UnitPath.cons hstepExecImpl hpExec hupQuot

/-- Satisfiable: a unit path on S whose silent `cmp` of thread `0` is followed by a sample of
    the last remainder standing inside the path (shown, counting not). -/
theorem implS_mid_rem_erfuellbar :
    ∃ (img : SImage) (os : Os) (hw : SHw) (s t : SState),
      UnitPath (implS img os hw) 0 (unitPredS img os hw 0) s
        [some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0)),
         some (.sampled Src.rem 0,
           touchedWords cmpImg genericOs cmpSucc (.sampled Src.rem 0))] t 0 := by
  have hstepRem : SStep cmpImg.code genericOs sampHw cmpSucc (.sampled Src.rem 0) cmpSucc := by
    refine @SStep.sampled cmpImg.code genericOs sampHw cmpSucc Src.rem 0 (Or.inl rfl) ?_
      (by omega) rfl
    constructor
    · intro j r h
      cases h
    · intro j h
      cases h
  refine ⟨cmpImg, genericOs, sampHw, bufState, cmpSucc, ?_⟩
  have hstepExecImpl : (implS cmpImg genericOs sampHw).step bufState
      (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) cmpSucc :=
    ⟨.exec 0 0, rfl, bufState_exec_cmp⟩
  have hpExec : unitPredS cmpImg genericOs sampHw 0 bufState
      (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) :=
    Or.inl ⟨rfl, rfl⟩
  have hstepRemImpl : (implS cmpImg genericOs sampHw).step cmpSucc
      (some (.sampled Src.rem 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.rem 0)))
      cmpSucc :=
    ⟨.sampled Src.rem 0, rfl, hstepRem⟩
  have hmid : (implS cmpImg genericOs sampHw).midCan cmpSucc
      (some (.sampled Src.rem 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.rem 0)))
      0 = true := by
    classical
    have hstep : (implS cmpImg genericOs sampHw).midCan cmpSucc
        (some (.sampled Src.rem 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.rem 0))) 0 =
        decide (openUnitS cmpImg genericOs sampHw cmpSucc 0) := rfl
    rw [hstep, decide_eq_true_eq]
    exact openUnitS_cmpSucc
  have hpRem : unitPredS cmpImg genericOs sampHw 0 cmpSucc
      (some (.sampled Src.rem 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.rem 0))) :=
    Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr hmid))⟩
  have hcontribRem : (if (implS cmpImg genericOs sampHw).visible
      (some (.sampled Src.rem 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.rem 0))) &&
      !(implS cmpImg genericOs sampHw).midCan cmpSucc
        (some (.sampled Src.rem 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.rem 0)))
        0 then 1 else 0) = 0 := by
    rw [hmid]
    rfl
  have hcontribExec : (if (implS cmpImg genericOs sampHw).visible
      (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) &&
      !(implS cmpImg genericOs sampHw).midCan bufState
        (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) 0
      then 1 else 0) = 0 := rfl
  have hupRem : UnitPath (implS cmpImg genericOs sampHw) 0
      (unitPredS cmpImg genericOs sampHw 0) cmpSucc
      [some (.sampled Src.rem 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.rem 0))]
      cmpSucc 0 := by
    have hnil : UnitPath (implS cmpImg genericOs sampHw) 0
        (unitPredS cmpImg genericOs sampHw 0) cmpSucc [] cmpSucc 0 :=
      UnitPath.nil (M := implS cmpImg genericOs sampHw) (c := 0)
        (P := unitPredS cmpImg genericOs sampHw 0) cmpSucc
    have h := UnitPath.cons hstepRemImpl hpRem hnil
    rw [hcontribRem] at h
    exact h
  exact hcontribExec ▸ UnitPath.cons hstepExecImpl hpExec hupRem

end Gabbro.Core.Goal
