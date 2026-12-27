module

public import Core.Lang.M0a.Proofs.Refuted.Well
public import Core.Lang.M0a.Proofs.Decls.Program

/-
  The checker of this syntax refuses every text over register numbers: the text of a program names its registers, so an
  instruction line with a number as a register is no line of one. The runs that show a requirement to be needed are runs
  of such texts; the requirement refuses them too, and this is not what these lemmas say.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The register operands of an instruction line of a program are names. -/
theorem Atom.named (a : Atom) : ∀ o ∈ stmtOperands a.stmt, isNumber o = false := by
  have h : ∀ {l : List Operand}, l.all (fun o => !isNumber o) = true → ∀ o ∈ l, isNumber o = false :=
    fun h o ho => (Bool.not_eq_true' _).mp (List.all_eq_true.mp h o ho)
  cases a with
  | more x p => cases x <;> exact h rfl
  | _ => exact h rfl

/-- A text over register numbers is no text of a program. -/
theorem refText_ne {ds : List DeclLine} {ss : List Stmt} (R : Readable ds ss) {s : Stmt} (hs : s ∈ ss)
    (hn : stmtOperands s ≠ []) (p : Prog) : p.text ≠ refText ds ss := by
  intro ht
  have h1 : LineForm.atom s ∈ lineForms (refText ds ss) := by
    rw [R.lineForms]
    exact List.mem_append_right _ (List.mem_map_of_mem hs)
  rw [← ht] at h1
  have hh : p.headLines ≠ [] := headerWith_ne
  rw [Prog.text, lineForms_core hh] at h1
  rcases List.mem_append.mp h1 with h1 | h1
  · obtain ⟨_, _, h1⟩ := List.mem_map.mp h1
    cases h1
  · obtain ⟨l, _, h1⟩ := List.mem_map.mp h1
    cases l with
    | atom a =>
      obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ hn
      have h1 : a.stmt = s := LineForm.atom.inj h1
      obtain ⟨n, rfl⟩ := (R.code _ hs).num ho
      exact Bool.false_ne_true ((a.named _ (h1 ▸ ho)).symm.trans rfl)
    | _ => cases h1

/-- The checker refuses every text over register numbers. -/
theorem refText_refused {ds : List DeclLine} {ss : List Stmt} (h : refOk ds ss = true) {s : Stmt} (hs : s ∈ ss)
    (hn : stmtOperands s ≠ []) : accepts (refText ds ss) = false := by
  cases ha : accepts (refText ds ss) with
  | false => rfl
  | true =>
    obtain ⟨p, _, ht⟩ := accepts_program ha
    exact absurd ht (refText_ne (readable_of h) hs hn p)

end Gabbro.Core.Lang.M0a
