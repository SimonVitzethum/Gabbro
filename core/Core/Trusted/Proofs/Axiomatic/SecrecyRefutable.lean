module

public import Core.Trusted.Axiomatic.Secrecy
public import Core.Trusted.Axiomatic.OfEvents

/-
  Noninterference is not degenerate: a set of executions in which a secret answer is not zero and that
  offers no other execution is not noninterferent, and a set whose secret answers are zero is.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The execution with one answer of label `1` and payload `v` to context `0`. -/
def secretAnswer (v : Nat) : Execution := Execution.ofList [.recv 0 ⟨0, 1, v⟩] (fun _ => 0)

/-- Noninterference at level `0` can fail: the only execution has a secret answer `5`. -/
theorem noninterferent_refutable (hw : Hw) :
    ¬ NoninterferentAt (fun x => x = secretAnswer 5) hw (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun _ => 0) (fun _ => false) (fun _ => false) (fun _ => 0) 0 := by
  intro h
  obtain ⟨x', hx', hz, _⟩ := h (secretAnswer 5) rfl
  subst hx'
  have h5 := hz.1 0 0 ⟨0, 1, 5⟩ rfl (by decide)
  exact absurd h5 (by decide)

/-- Noninterference at level `0` can hold of a set with an execution: its secret answer is zero. -/
theorem noninterferent_satisfiable (hw : Hw) :
    (∃ x, x = secretAnswer 0) ∧
      NoninterferentAt (fun x => x = secretAnswer 0) hw (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun _ => 0) (fun _ => false) (fun _ => false) (fun _ => 0) 0 := by
  have hrefl : (secretAnswer 0).Extends (secretAnswer 0) := by
    refine ⟨Nat.le_refl _, rfl, ?_, ?_⟩
    · intro i _
      rfl
    · intro i j _ _
      exact ⟨Iff.rfl, Iff.rfl⟩
  refine ⟨⟨_, rfl⟩, fun x hx => ⟨x, hx, ⟨?_, ?_⟩, rfl, rfl, rfl, rfl, rfl,
    fun z hz _ => by subst hz; subst hx; exact ⟨secretAnswer 0, rfl, hrefl, rfl, rfl, rfl, rfl, rfl⟩,
    fun z hz _ => by subst hz; subst hx; exact ⟨secretAnswer 0, rfl, hrefl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  · intro i c m hi _
    subst hx
    cases i with
    | zero =>
      change [Ev.recv 0 ⟨0, 1, 0⟩][0]? = some _ at hi
      rw [List.getElem?_cons_zero] at hi
      have hm : (Ev.recv 0 ⟨0, 1, 0⟩) = Ev.recv c m := Option.some.inj hi
      cases hm
      rfl
    | succ i =>
      change [Ev.recv 0 ⟨0, 1, 0⟩][i + 1]? = some _ at hi
      rw [List.getElem?_cons_succ, List.getElem?_nil] at hi
      cases hi
  · intro i h e a d hi _ _ _
    subst hx
    cases i with
    | zero =>
      change [Ev.recv 0 ⟨0, 1, 0⟩][0]? = some _ at hi
      rw [List.getElem?_cons_zero] at hi
      cases hi
    | succ i =>
      change [Ev.recv 0 ⟨0, 1, 0⟩][i + 1]? = some _ at hi
      rw [List.getElem?_cons_succ, List.getElem?_nil] at hi
      cases hi

end Gabbro.Core.Axiomatic
