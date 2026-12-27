module

public import Core.Trusted.Proofs.AB.Inv.VisRun
public import Core.Trusted.Proofs.AB.Runtime.Lock
public import Core.Trusted.RunGuarantees

/-
  The guarantees of a run of A the coupling with B rests on (`RunKeeps`). A run that keeps them is an execution of B
  also when it breaks another guarantee, so a refuting run of A for one of the others refutes on B as well.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- No outside party is started or forced out. -/
def InsideOnly (decl : Decl) (init : State) (run : Run) : Prop := AllSteps init run fun _ r => match r with
  | .spawn _ c' _ | .preempt _ c' _ => decl.outside c' = false
  | _ => True

theorem insideOnly_of {decl : Decl} {hw : Hw} {init : State} {run : Run} (h : OutsideCleared decl hw init run) :
    InsideOnly decl init run := by
  intro k st hk
  have h1 := h k st hk
  cases st <;> first | exact h1 | exact h1.1 | trivial

/-- What the coupling of A with B needs of a run of A. -/
structure RunKeeps (decl : Decl) (init : State) (run : Run) (hw : Hw) : Prop where
  memorySafe : MemorySafe init run
  toctouFree : ToctouFree init run
  cryptoHygienic : AllSteps init run cryptoHygienicAt
  confinement : Confinement init run
  lockTurns : LockTurns init run
  faithful : hw.dmaCoherent = true → Faithful init run
  insideOnly : InsideOnly decl init run

theorem keeps_of_guarantees {decl : Decl} {init : State} {run : Run} {hw : Hw}
    (h : RunGuarantees decl init run hw) : RunKeeps decl init run hw :=
  ⟨h.memorySafe, h.toctouFree, h.cryptoHygienic.1, h.confinement, turns_of_discipline h.lockDiscipline, h.faithful,
    insideOnly_of h.outsideCleared⟩

/-- A run whose steps are each crypto-hygienic contains no restore step. -/
theorem not_mem_restore_of_keys {init : State} {run : Run} (h : AllSteps init run cryptoHygienicAt) (snap : Snap) :
    .restore snap ∉ run := by
  intro hmem
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  obtain ⟨hklt, heq⟩ := List.getElem?_eq_some_iff.mp hk
  have hstep := allSteps_at h hklt
  rw [heq] at hstep
  exact hstep

end Gabbro.Core.AB
