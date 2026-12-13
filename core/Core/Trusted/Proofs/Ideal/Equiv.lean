module

public import Core.Trusted.Goal.Legs2
public import Core.Trusted.Axiomatic.IdealB
public import Core.Trusted.Platform.S.IdealS

/- The equivalence fields of the B and S instances (machine A's transport lemmas live in
   `TransportA`/`TransportStep`). On B the enriched equivalence is inhabited by distinct lists;
   on S it is equality. -/

@[expose] public section

namespace Gabbro.Core.IdealRun

open Gabbro.Core.Ref

/-- A private clause event. -/
def clA : Gabbro.Core.Axiomatic.Ev := .clause 0 true

/-- A second private clause event. -/
def clB : Gabbro.Core.Axiomatic.Ev := .clause 0 false

/-- Machine B's enriched equivalence holds of two distinct lists: the two two-event executions, in
    either order, extend by nothing. -/
theorem implB_equiv_erfuellbar : ∃ (E : Gabbro.Core.Axiomatic.Execution → Prop) (a b : List Gabbro.Core.Axiomatic.Ev),
    a ≠ b ∧ (Gabbro.Core.Axiomatic.implB E (fun _ => false) none).equiv a b := by
  refine ⟨fun x => x = Gabbro.Core.Axiomatic.Execution.ofList [clA, clB] (fun _ => 0) ∨
      x = Gabbro.Core.Axiomatic.Execution.ofList [clB, clA] (fun _ => 0),
    [clA, clB], [clB, clA], ?_, List.Perm.swap clB clA [], ?_, ?_⟩
  · intro h
    unfold clA clB at h
    simp only [List.cons.injEq] at h
    cases h.1
  · intro es e he
    obtain ⟨x, hx, hst⟩ := he
    exfalso
    have hsize := hst.1
    simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil] at hsize
    rcases hx with rfl | rfl <;> change _ ≤ 2 at hsize <;> omega
  · intro es e he
    obtain ⟨x, hx, hst⟩ := he
    exfalso
    have hsize := hst.1
    simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil] at hsize
    rcases hx with rfl | rfl <;> change _ ≤ 2 at hsize <;> omega

/-- Machine S's equivalence is equality, so its congruence fields hold by substitution. -/
theorem implS_equiv_eq (img : Gabbro.Core.S.SImage) (os : Gabbro.Core.S.Os) (hw : Gabbro.Core.S.SHw) :
    (Gabbro.Core.S.implS img os hw).equiv = fun a b => a = b := rfl

end Gabbro.Core.IdealRun
