module

public import Core.Trusted.Goal.Legs2
public import Core.Trusted.Axiomatic.IdealB
public import Core.Trusted.Platform.S.IdealS

/- The equivalence fields of the B and S instances (machine A's transport lemmas live in
   `TransportA`/`TransportStep`). On B the equivalence is inhabited by distinct lists (two
   contexts in either order); on S it is `equivS`, equality except for the stale multiset. -/

@[expose] public section

namespace Gabbro.Core.IdealRun

open Gabbro.Core.Ref

/-- A private clause event. -/
def clA : Gabbro.Core.Axiomatic.Ev := .clause 0 true

/-- A second private clause event, of the second context. -/
def clB : Gabbro.Core.Axiomatic.Ev := .clause 1 true

/-- Machine B's equivalence (permutation and per-context equality of untimed events, with untimed
    continuations both ways) holds of two distinct lists: the two private clause events of the two
    contexts, in either order, under no execution at all. -/
theorem implB_equiv_erfuellbar : ∃ (E : Gabbro.Core.Axiomatic.Execution → Prop) (a b : List Gabbro.Core.Axiomatic.Ev),
    a ≠ b ∧ (Gabbro.Core.Axiomatic.implB (⟨fun _ => none, fun _ => 0⟩ : Gabbro.Core.Ref.Code) E (fun _ => false) none).equiv a b := by
  refine ⟨fun _ => False, [clA, clB], [clB, clA], ?_, List.Perm.swap clB clA [], ?_,
    fun _ hx _ => hx.elim, fun _ hx _ => hx.elim⟩
  · intro h
    unfold clA clB at h
    simp only [List.cons.injEq] at h
    cases h.1
  · intro c
    cases c with
    | zero => rfl
    | succ c =>
        cases c with
        | zero => rfl
        | succ c => rfl

/-- Machine S's equivalence is `equivS`: equality on every field except `stale`, which agrees as
    a multiset. -/
theorem implS_equiv (img : Gabbro.Core.S.SImage) (os : Gabbro.Core.S.Os) (hw : Gabbro.Core.S.SHw) :
    (Gabbro.Core.S.implS img os hw).equiv = Gabbro.Core.S.equivS := rfl


/-- Machine S's equivalence holds of two distinct states: the start state with two stale entries
    in either order, as a fault hoisted over a drain ends. -/
theorem implS_equiv_erfuellbar (os : Gabbro.Core.S.Os) :
    ∃ a b : Gabbro.Core.S.SState, a ≠ b ∧ Gabbro.Core.S.equivS a b := by
  refine ⟨{ Gabbro.Core.S.SState.start os with stale := [(none, 0, 0, []), (some 0, 8, 1, [])] },
    { Gabbro.Core.S.SState.start os with stale := [(some 0, 8, 1, []), (none, 0, 0, [])] }, ?_, ?_⟩
  · intro h
    have hst := congrArg Gabbro.Core.S.SState.stale h
    dsimp only [] at hst
    simp only [List.cons.injEq, Prod.mk.injEq] at hst
    cases hst.1.1
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Perm.refl _, List.Perm.swap _ _ []⟩

end Gabbro.Core.IdealRun
