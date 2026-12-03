module

public import Core.Trusted.Properties2
public import Core.Trusted.Axiomatic.Secrecy
public import Core.Trusted.Axiomatic.Liveness
public import Core.Trusted.Axiomatic.OfEvents

/-
  The legs added for releases and for progress in B are not degenerate: a send marked as a release without a
  declaration breaks the release leg in A and in B and is seen by the observer; a set whose only execution
  has a context that acted and cannot act again breaks progress in B, and a set without such a context
  keeps it.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Declarations without any release. -/
def noReleaseDecl : Decl :=
  { constDuration := 0, budget := fun _ => none, memLimit := fun _ => none, holdLimit := fun _ => none,
    recover := fun _ => true, outside := fun _ => false, clearance := fun _ => 0, release := fun _ _ => false }

/-- A run of A whose only step is a send marked as a release breaks the release leg when nothing is
    declared. -/
theorem releasesDeclared_refutable :
    ¬ ReleasesDeclared noReleaseDecl (State.empty fun _ => 0) [.send 0 ⟨0, 0, 0⟩ 0 true none] := by
  intro h
  exact Bool.false_ne_true (h 0 _ List.getElem?_cons_zero rfl)

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- An execution whose only event is a send marked as a release breaks the release leg of B when nothing is
    declared. -/
theorem execution_releasesDeclared_refutable :
    ¬ (Execution.ofList [.send 0 ⟨0, 0, 0⟩ 0 true none] fun _ => 0).ReleasesDeclared fun _ _ => false := by
  intro h
  exact Bool.false_ne_true (h 0 0 ⟨0, 0, 0⟩ 0 none List.getElem?_cons_zero)

/-- A send marked as a release on a channel without a declared release is an observation. -/
theorem obsOf_undeclared_release (x : Execution) (outside conf : Ctx → Bool) (clearance : Ctx → Nat)
    (release : Ctx → Nat → Bool) (ℓ c : Nat) (m : Message) (ch : Nat) (a : Option Nat)
    (ho : outside c = false) (hch : ch ≤ ℓ) (hr : release c ch = false) :
    x.obsOf outside conf clearance release ℓ (some (.send c m ch true a)) = some (.sent c ch m.qid m.payload) := by
  show ite _ _ _ = _
  exact if_pos ⟨ho, hch, fun h => Bool.false_ne_true (hr ▸ h.2)⟩

/-- The execution in which context `0` reaches a point and nothing else happens. -/
def markOnly : Execution := Execution.ofList [.mark 0 0] fun _ => 0

/-- Progress in B can fail: in the set whose only execution is `markOnly`, context `0` acted, has not ended
    and cannot act again. -/
theorem progressesB_refutable : ¬ ProgressesB (fun x => x = markOnly) fun _ => false := by
  intro h
  have hend : ∀ i, markOnly.event i ≠ some (.endCtx 0) := by
    intro i hi
    cases i with
    | zero =>
      change [Ev.mark 0 0][0]? = some _ at hi
      rw [List.getElem?_cons_zero] at hi
      cases hi
    | succ i =>
      change [Ev.mark 0 0][i + 1]? = some _ at hi
      rw [List.getElem?_cons_succ, List.getElem?_nil] at hi
      cases hi
  have h1 : ∀ m : Message, Ev.mark 0 0 ≠ Ev.recv 0 m := fun m hm => by cases hm
  have h2 : Ev.mark 0 0 ≠ Ev.crash := fun hm => by cases hm
  have hev : markOnly.event 0 = some (Ev.mark 0 0) := List.getElem?_cons_zero
  have hact : markOnly.ActsIn 0 0 := ⟨Ev.mark 0 0, hev, rfl, h1, h2⟩
  obtain ⟨y, hy, _, _, i, hi, e, he, _⟩ := h markOnly rfl 0 rfl ⟨0, hact⟩ hend
  subst hy
  have hsize : markOnly.size = 1 := rfl
  cases i with
  | zero => omega
  | succ i =>
    change [Ev.mark 0 0][i + 1]? = some _ at he
    rw [List.getElem?_cons_succ, List.getElem?_nil] at he
    cases he

/-- Progress in B holds of a set whose only execution is empty. -/
theorem progressesB_satisfiable :
    ProgressesB (fun x => x = Execution.ofList [] fun _ => 0) fun _ => false := by
  intro x hx c _ hacts _
  subst hx
  obtain ⟨i, e, he, _⟩ := hacts
  change ([] : List Ev)[i]? = some e at he
  rw [List.getElem?_nil] at he
  cases he

end Gabbro.Core.Axiomatic
