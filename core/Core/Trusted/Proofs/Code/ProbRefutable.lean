module

public import Core.Trusted.Runs.Prob
public import Mathlib.Tactic.NormNum

/-
  The probabilistic guarantees are not degenerate: a declaration that bounds the probability of not having
  ended after no step by zero is broken by every adversary, here the one that only waits; and a program that
  declares no probabilistic bound keeps them.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Code without instructions. -/
def emptyCode : Code := { instr := fun _ => none, entry := fun _ => 0 }

/-- A hardware choice with unit durations, one shared timing cell, nothing confined and no faults. -/
def plainHw : Hw :=
  { dur := fun _ _ => 1, timingCell := fun _ => 0, touch := fun w _ _ => w, isolated := fun _ => false,
    hash := fun a b => a + b, confined := fun _ => false, faults := false,
    outsideTouches := fun _ => false, wall := fun _ => 0, cpuFaults := false, crashes := false, specBarrier := false, mca := false }

/-- Declarations with the given probabilistic bounds and nothing else. -/
def probDecl (ends : List (Ctx × Nat × Nat × Nat)) : Decl :=
  { constDuration := none, budget := fun _ => none, memLimit := fun _ => none, holdLimit := fun _ => none,
    recover := fun _ => true, outside := fun _ => false, clearance := fun _ => 0, release := fun _ _ => false,
    level := fun _ => 0, deterministic := false, random := fun _ => [], ends := ends,
    terminates := fun _ => false, expected := fun _ => none, privacy := fun _ => none, guess := fun _ => none, protocol := fun _ => none, share := fun _ => none, session := fun _ => none, reach := fun _ => none, faults := none }

/-- The adversary that only waits. -/
def waitAdversary (u₀ : CSys) : Adversary := fun h => (none, lastState u₀ h)

theorem waitAdversary_valid (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) :
    (waitAdversary u₀).Valid code decl hw u₀ :=
  fun _ _ _ _ => Or.inr ⟨rfl, rfl⟩

theorem waitAdversary_once (decl : Decl) (u₀ : CSys) : (waitAdversary u₀).OncePerAsk decl u₀ :=
  fun _ _ _ _ _ hd => by cases hd

open Classical in
/-- The probabilistic guarantees can fail: context `0` has not ended after no step with probability one,
    above the declared bound zero. -/
theorem probGuarantees_refutable :
    ¬ ProbGuarantees emptyCode (probDecl [(0, 0, 1, 1)]) plainHw (codeInit emptyCode fun _ => 0) 0 := by
  intro h
  obtain ⟨h1, -⟩ := h (fun q ws hq hne => absurd hq.symm hne) (waitAdversary _) (waitAdversary_valid _ _ _ _) (waitAdversary_once _ _)
  have hb := h1 0 0 1 1 (List.mem_singleton_self _) 0
  have hp : probOf (probDecl [(0, 0, 1, 1)]) (codeInit emptyCode fun _ => 0) (waitAdversary (codeInit emptyCode fun _ => 0))
      (fun h => StepsWithoutEnd emptyCode (probDecl [(0, 0, 1, 1)]) plainHw (codeInit emptyCode fun _ => 0) 0 0 (beforeHw h)) 0 = 1 := by
    show (if StepsWithoutEnd emptyCode (probDecl [(0, 0, 1, 1)]) plainHw (codeInit emptyCode fun _ => 0) 0 0 [] then (1 : ℚ) else 0) = 1
    rw [if_pos ⟨Or.inl (Nat.zero_le _), fun _ h => absurd h List.not_mem_nil⟩]
  rw [hp] at hb
  norm_num at hb

/-- The probabilistic guarantees hold of a program that declares no probabilistic bound. -/
theorem probGuarantees_satisfiable (code : Code) (hw : Hw) (u₀ : CSys) (ℓ : Nat) :
    ProbGuarantees code (probDecl []) hw u₀ ℓ := by
  intro _ A _ _
  refine ⟨fun c n p r hm => ?_, fun c hc => ?_, fun c b hb => ?_, fun q p r A' hq => ?_, fun q p r b hq => ?_⟩
  · cases hm
  · cases hc
  · cases hb
  · cases hq
  · cases hq

/-- Declarations whose every random question carries the single weight `1`. -/
def probDeclWeighted (es : List (Ctx × Nat × Nat × Nat)) : Decl :=
  { probDecl es with random := fun _ => [1] }

/-- The weights premise of `ProbGuarantees` (and of `ProbGuaranteesB`, over the same `decl.random`) has a
    witness in which the premise is met non-trivially: a declaration whose every random question carries the
    nonempty weight list `[1]`, whose weights sum to one. -/
theorem probDecl_weights_erfuellbar (es : List (Ctx × Nat × Nat × Nat)) :
    ∀ q ws, (probDeclWeighted es).random q = ws → ws ≠ [] → 0 < ws.sum := by
  intro q ws hq _
  rw [← hq]
  show 0 < [1].sum
  exact Nat.zero_lt_one

end Gabbro.Core.Ref
