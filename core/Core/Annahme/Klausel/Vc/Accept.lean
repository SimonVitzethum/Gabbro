/-
  File:      core/Core/Annahme/Klausel/Vc/Accept.lean
  Subject:   Acceptance of a function from its verification conditions.

  A program is accepted exactly when every generated condition is decided valid; otherwise the
  first invalid condition refuses it with the falsifying assignment produced by the complete
  decision procedure. The two tiny programs below exercise both outcomes on finite domains.
-/
module

public import Core.Annahme.Klausel.Vc.Sound

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vc

open Gabbro.Core.Annahme.Klausel

/-- Walk the conditions in generation order and return the first refusal, or acceptance. -/
def acceptVcs : VCList → ClauseDecision
  | [] => .accepted
  | vc :: rest =>
      match Gabbro.Core.Annahme.Klausel.decide vc.formula with
      | .valid => acceptVcs rest
      | .counterexample e => .refused ⟨vc.kind, e⟩

/-- Acceptance is equivalent to validity of every condition. -/
theorem accepted_iff_vcs_valid (vcs : VCList) :
    acceptVcs vcs = .accepted ↔ VCsValid vcs := by
  induction vcs with
  | nil =>
      constructor
      · intro _ vc mem; cases mem
      · intro _; rfl
  | cons vc rest ih =>
      constructor
      · intro accepted
        cases decided : Gabbro.Core.Annahme.Klausel.decide vc.formula with
        | valid =>
            simp only [acceptVcs, decided] at accepted
            intro w mem
            simp only [List.mem_cons] at mem
            rcases mem with rfl | mem
            · exact decided
            · exact (ih.mp accepted) w mem
        | counterexample e =>
            simp only [acceptVcs, decided] at accepted
            cases accepted
      · intro hv
        have headValid : Gabbro.Core.Annahme.Klausel.decide vc.formula = Decision.valid :=
          hv vc ((by exact List.mem_cons_self))
        have tailValid : VCsValid rest := by
          intro w mem
          exact hv w (List.mem_cons_of_mem vc mem)
        simp only [acceptVcs, headValid]
        exact ih.mpr tailValid

/-- A refusal carries a witness that falsifies a condition of the list. -/
theorem refused_has_counterexample (vcs : VCList) (r : Refusal)
    (h : acceptVcs vcs = .refused r) :
    ∃ vc ∈ vcs, r.kind = vc.kind ∧
      Gabbro.Core.Annahme.Klausel.decide vc.formula = .counterexample r.witness ∧
      r.witness ∈ environments vc.formula.sig ∧ ¬ Holds r.witness vc.formula := by
  induction vcs with
  | nil => simp only [acceptVcs] at h; cases h
  | cons vc rest ih =>
      cases decided : Gabbro.Core.Annahme.Klausel.decide vc.formula with
      | valid =>
          simp only [acceptVcs, decided] at h
          rcases ih h with ⟨w, mem, kind, cex, dom, bad⟩
          exact ⟨w, List.mem_cons_of_mem vc mem, kind, cex, dom, bad⟩
      | counterexample e =>
          simp only [acceptVcs, decided] at h
          cases h
          have facts := Gabbro.Core.Annahme.Klausel.decide_counterexample vc.formula e decided
          exact ⟨vc, (by exact List.mem_cons_self), rfl, decided, facts.1, facts.2⟩

/-- A loop condition whose invariant and measure are valid on the written finite domain: the
    measure slot starts at 1 and the next-snapshot slot at 0. -/
def loopWithInvariant : VCList :=
  [⟨.loopInvariant, ⟨⟨[.int 1 1, .int 0 0], []⟩, .ltF (.intVar 1) (.intVar 0)⟩⟩]

/-- The same loop shape with the invariant written in the wrong direction. -/
def loopWithFalseInvariant : VCList :=
  [⟨.loopInvariant, ⟨⟨[.int 0 0, .int 1 1], []⟩, .ltF (.intVar 1) (.intVar 0)⟩⟩]

/-- The falsifying assignment of the wrong invariant. -/
def falseInvariantWitness : Env := ⟨[.int 0, .int 1], [.int 0, .int 1], []⟩

theorem loop_accepted : acceptVcs loopWithInvariant = .accepted := by
  rfl

theorem loop_refused : acceptVcs loopWithFalseInvariant =
    .refused ⟨.loopInvariant, falseInvariantWitness⟩ := by
  rfl

/-- The good loop is accepted and the bad one is refused with a concrete witness. Both programs
    are represented by their generated conditions, so no compiler is run. -/
theorem vc_satisfiable :
    (∃ vcs : VCList, acceptVcs vcs = .accepted) ∧
    (∃ vcs : VCList, ∃ e : Env, acceptVcs vcs = .refused ⟨.loopInvariant, e⟩) := by
  constructor
  · exact ⟨loopWithInvariant, loop_accepted⟩
  · exact ⟨loopWithFalseInvariant, falseInvariantWitness, loop_refused⟩

end Gabbro.Core.Annahme.Klausel.Vc
