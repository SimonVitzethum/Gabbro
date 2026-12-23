module

public import Core.Trusted.Axiomatic.ProbB
public import Core.Trusted.Axiomatic.Thread.Base

/- What an event of the hardware shows, and what a pick must be: an event of the hardware is no act of a context, so the
  adversary's choice in it is compared whole; and where nothing is drawn a valid pick is the pick itself. -/

public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- An event of the hardware is no act of a context. -/
theorem Ev.acts_ofHw {e : Ev} (h : e.ofHw = true) : e.acts = false := by
  cases e with
  | _ => first | rfl | exact nomatch h

/-- Two events of the hardware the comparison of choices takes for the same are shown alike. -/
theorem PickMatchB.hardware {decl : Decl} {ℓ : Nat} {x x' : Execution} {e e' : Ev} (he : e.ofHw = true)
    (h : PickMatchB decl ℓ x x' (some e) (some e')) : pickB decl ℓ x e = pickB decl ℓ x' e' := by
  have h1 : (some e).bind (progCtx decl) = none := by
    show progCtx decl e = none
    unfold progCtx programEv
    rw [Ev.acts_ofHw he, Bool.and_false]
    rfl
  have h2 : (some e).bind glitchOfB = none := by
    cases e with
    | _ => first | rfl | exact nomatch he
  exact Option.some.inj (h.2.2.2.2.1 h1 h2)

/-- Two jumps of the clock the comparison takes for the same are the same jump. -/
theorem PickMatchB.clockJump {decl : Decl} {ℓ : Nat} {x x' : Execution} {c d c' d' : Nat}
    (h : PickMatchB decl ℓ x x' (some (.clockJump c d)) (some (.clockJump c' d'))) : c = c' ∧ d = d' := by
  have shown : ∀ (z : Execution) (a b : Nat), pickB decl ℓ z (.clockJump a b) = .clockJump a b :=
    fun z a b => if_pos (Or.inr rfl)
  have k := h.hardware rfl
  rw [shown, shown] at k
  injection k with k1 k2
  exact ⟨k1, k2⟩

/-- No jump of the clock is taken for an act of a program's context. -/
theorem PickMatchB.clockJump_act {decl : Decl} {ℓ : Nat} {x x' : Execution} {c d : Nat} {e : Ev}
    (he : programEv decl e = true) : ¬ PickMatchB decl ℓ x x' (some (.clockJump c d)) (some e) := by
  intro h
  have h1 : progCtx decl (.clockJump c d) = progCtx decl e := h.1
  unfold progCtx at h1
  rw [if_pos he] at h1
  rw [if_neg (by unfold programEv; rw [Ev.acts_ofHw rfl, Bool.and_false]; exact Bool.false_ne_true)] at h1
  exact nomatch h1

/-- Where the pick draws nothing, the draw does not change it: an adversary may answer a question that is not random. -/
theorem pickBF_plain {fresh : Bool} {decl : Decl} {dom0 : Ctx → Nat} {A : AdversaryB} {h : List Execution}
    (hn : rndBF fresh decl dom0 h (A h) = none) (d : Nat) : pickBF fresh decl dom0 A h d = A h := by
  unfold pickBF
  rw [hn]

end Gabbro.Core.Axiomatic
