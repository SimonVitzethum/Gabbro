module

public import Core.Lang.M0a.Proofs.Decls.Taken

/-
  A program whose entry takes no lock has none: context `0` makes the place of every lock, and holds each one meanwhile.
  So no context of it executes an instruction of a lock.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {p : Prog}

theorem numbered_none {l : List LockDecl} {n : Nat} (h : numbered n l = []) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l => cases h

/-- Lines of context `0` that take no lock are those of a program without one. -/
theorem Prog.locks_none (h : p.code.latched = []) : p.locks = [] := by
  rw [Prog.code, p.no_statics, openLines] at h
  cases hl : p.locks with
  | nil => rfl
  | cons a l =>
    have h1 : p.places = (1, a.value) :: (numbered 2 l).map fun l => (l.2, l.1.value) := by
      rw [Prog.places, Prog.latches, hl]
      rfl
    rw [h1, placeAll] at h
    cases h

/-- No instruction of the program is one of a lock. -/
theorem Prog.Ok.lockfree (hp : p.Ok) (hl : p.locks = []) (a l r : Nat) :
    (elaborateText p.text).instr a ≠ some (.lock l r) := by
  intro h
  rw [show p.text = coreText p.headLines p.whole from rfl, instr_core headLines_ne] at h
  split at h
  · cases h
  · obtain ⟨x, hx, h2⟩ := Option.map_eq_some_iff.mp h
    have h3 := instrs_all (Q := fun i => i ≠ .lock l r) (P := Atom.Tame) (wordReg (coreText p.headLines p.whole))
      (tempBase (coreText p.headLines p.whole)) (fun {i} hi => ?_) (fun {a} ha => ?_) p.whole
      (Prog.whole_tame (hp.lockless hl)) _ _ x (List.mem_of_getElem? hx)
    · exact h3 h2
    · rintro rfl; exact hi
    · cases a with
      | more x on => cases x <;> first | exact ha.elim | exact nofun
      | _ => exact nofun

end Gabbro.Core.Lang.M0a
