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

/-- An execution stands for itself allocator-wise: equal requests at equal places get equal answers. -/
theorem sameAlloc_refl (x : Execution) : x.SameAllocatorChoices x :=
  fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))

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
  have hzero : (secretAnswer 0).SecretsZero (fun _ => false) (fun _ => 0) 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c m hi _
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
    · intro i h e a d hi hout
      cases hout
    · intro i c b s g o l k pu du ly shp _ hout
      cases hout
    · intro i c d h a shp _ hout
      cases hout
    · intro i c d h shp _ hout
      cases hout
  refine ⟨⟨_, rfl⟩, fun x hx => ?_⟩
  subst hx
  exact ⟨secretAnswer 0, rfl, hzero, (sameAlloc_refl _), rfl, rfl, rfl, rfl, rfl,
    fun z hz _ => by subst hz; exact ⟨secretAnswer 0, rfl, hrefl, hzero, (sameAlloc_refl _),
      rfl, rfl, rfl, rfl, rfl⟩,
    fun z hz _ => by subst hz; exact ⟨secretAnswer 0, rfl, hrefl, (sameAlloc_refl _),
      rfl, rfl, rfl, rfl, rfl⟩⟩


/-- An execution whose only event is a transient run of length `3` with the empty script. -/
def specExec : Execution := Execution.ofList [.spec 0 0 3 0 0 [] 0] (fun _ => 0)

/-- Noninterference of the singleton set `{specExec}`: the transient length stands in its noise record,
    so a secret-dependent transient length would have to be matched by its secret-free counterpart. -/
theorem specDuration_erfuellbar :
    NoninterferentAt (fun x => x = specExec) hwZero (fun _ => false) (fun _ => true) (fun _ => 0)
        (fun _ _ => false) (fun _ => 0) (fun _ => false) (fun _ => false) (fun _ => 0) 0 ∧
      specExec.noiseList = [.spec 0 0 3 0 0 [] 0] := by
  have hz : specExec.SecretsZero (fun _ => false) (fun _ => 0) 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c m hi _
      change [Ev.spec 0 0 3 0 0 [] 0][i]? = some _ at hi
      cases i with
      | zero =>
        rw [List.getElem?_cons_zero] at hi
        cases hi
      | succ i =>
        rw [List.getElem?_cons_succ, List.getElem?_nil] at hi
        cases hi
    · intro i h e a d hi hout
      cases hout
    · intro i c b s g o l k pu du ly shp _ hout
      cases hout
    · intro i c d h a shp _ hout
      cases hout
    · intro i c d h shp _ hout
      cases hout
  have hrefl : specExec.Extends specExec :=
    ⟨Nat.le_refl _, rfl, fun i _ => rfl, fun i j _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  refine ⟨fun x hx => ?_, rfl⟩
  subst hx
  exact ⟨specExec, rfl, hz, (sameAlloc_refl _), rfl, rfl, rfl, rfl, rfl,
    fun z hzE _ => by subst hzE; exact ⟨specExec, rfl, hrefl, hz, (sameAlloc_refl _), rfl, rfl, rfl, rfl, rfl⟩,
    fun z hzE _ => by subst hzE; exact ⟨specExec, rfl, hrefl, (sameAlloc_refl _), rfl, rfl, rfl, rfl, rfl⟩⟩

end Gabbro.Core.Axiomatic
