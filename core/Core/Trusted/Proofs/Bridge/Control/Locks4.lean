module

public import Core.Trusted.Proofs.Bridge.Control.Locks3

/-
  The reading of every admitted run keeps B's lock discipline.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv)

theorem lockInv_kept {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {d : Nat} {budget : Domain → Option Nat} :
    Kept d0 m0 d budget LockInv := by
  intro P rd k r _ hl _ hg hadm
  cases r with
  | lockAcquire c l rank =>
      have hs := adm_step hadm
      simp only [admittedStep, Bool.and_eq_true] at hs
      exact lockInv_acquire hl (holds_of_decide hs.1) (holds_of_decide hs.2)
        (fun l' r' h => (hg.2.2.2.2.2.2.2.1).1 l' r' h)
  | lockRelease c l =>
      obtain ⟨r0, hown⟩ := hg.2.2.2.2.2.2.2.1
      exact lockInv_release hl hown
  | _ => exact lockInv_other hl (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)

theorem lockInv_start (p : Program) : LockInv [] (startReader p) Book.empty := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l c r hs
    cases hs
  · intro a c l r ha
    cases ha
  · intro a b c c' l r r' ha
    cases ha
  · intro a c l r ha
    exact absurd ha (Nat.not_lt_zero _)
  · intro i c l rank hi
    cases hi
  · intro i c l hi
    cases hi

theorem hl_to_holds {L : List Ev} {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {c l i : Nat} {e : Ev}
    (h : HL L c l i) (hi : L[i]? = some e) (hc : e.ctx = c) : (Execution.ofList L d0 m0).HoldsLock c l i := by
  obtain ⟨a, rank, ha, hacq, hrel⟩ := h
  exact ⟨a, rank, ⟨ha, _, e, hacq, hi, hc.symm⟩, hacq, fun t h1 h2 => hrel t h1.1 h2.1⟩

theorem holds_to_hl {L : List Ev} {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {c l i : Nat}
    (h : (Execution.ofList L d0 m0).HoldsLock c l i) : HL L c l i := by
  obtain ⟨s, rank, hpo, hacq, hno⟩ := h
  obtain ⟨hsi, a, b, ha, hb, hab⟩ := hpo
  have ha' := Option.some.inj (ha.symm.trans hacq)
  subst ha'
  refine ⟨s, rank, hsi, hacq, ?_⟩
  intro t hst hti heq
  exact hno t ⟨hst, _, _, hacq, heq, rfl⟩ ⟨hti, _, b, heq, hb, hab⟩ heq

/-- The reading of every admitted run keeps B's lock discipline. -/
theorem lockDiscipline_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : LockDiscipline (readB p run) := by
  obtain ⟨_, _, hl⟩ := kept_readB lockInv_kept (lockInv_start p) h
  refine ⟨?_, ?_⟩
  · intro i c l rank hi
    obtain ⟨hnot, hrk⟩ := hl.acq i c l rank hi
    refine ⟨fun hh => hnot (holds_to_hl hh), ?_⟩
    intro s l' r' hpo hsa hh
    exact hrk s l' r' hpo.1 hsa (holds_to_hl hh)
  · intro i c l hi
    exact hl_to_holds (hl.rel i c l hi) hi rfl

end Gabbro.Core.Bridge
