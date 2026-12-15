module

public import Core.Trusted.Proofs.K3.M1.Programs2
public import Core.Trusted.Goal.Legs2

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref

/-!
  The declarations of the four probabilistic programs (assignment K3-W8): every field at
  its default except the declared probabilistic bounds. The bundles are the shapes the
  B legs read: no outside context, no device, labels and domains zero, answers at label
  `0`, and the random, ending, termination, expectation, privacy and guessing data of
  `Programs2.lean` in `∀`-form over the question or context.
-/

/-- The declarations of `p_ends` in the form the B legs read. -/
theorem pEnds_declB :
    (∀ c, (Decl.ofText p_ends).outside c = false) ∧
    (∀ c, (Decl.ofText p_ends).clearance c = 0) ∧ (∀ d, (Decl.ofText p_ends).level d = 0) ∧
    (∀ q, (Decl.ofText p_ends).qlabel q = 0) ∧ (Decl.ofText p_ends).deterministic = false ∧
    (Decl.ofText p_ends).faults = none ∧
    (∀ q, (Decl.ofText p_ends).random q = if 0 = q then [1, 1] else []) ∧
    (Decl.ofText p_ends).ends = [(0, 100, 1, 2)] ∧
    (∀ c, (Decl.ofText p_ends).terminates c = false) ∧
    (∀ c, (Decl.ofText p_ends).expected c = none) ∧
    (∀ q, (Decl.ofText p_ends).privacy q = none) ∧ (∀ q, (Decl.ofText p_ends).guess q = none) ∧
    (∀ ch, (Decl.ofText p_ends).protocol ch = none) ∧
    (∀ ch, (Decl.ofText p_ends).session ch = none) ∧ (∀ c, (Decl.ofText p_ends).reach c = none) ∧
    (∀ d, (Decl.ofText p_ends).share d = none) ∧
    (∀ d, (Decl.ofText p_ends).budget d = none) ∧ (∀ d, (Decl.ofText p_ends).memLimit d = none) ∧
    (∀ l, (Decl.ofText p_ends).holdLimit l = none) ∧ (Decl.ofText p_ends).constDuration = none ∧
    (∀ w, (Decl.ofText p_ends).recover w = true) ∧
    (∀ c ch, (Decl.ofText p_ends).release c ch = false) ∧
    (∀ d e, (Decl.ofText p_ends).switches d e = decide (d = e)) ∧
    (∀ c, (Decl.ofText p_ends).device c = false) ∧ durableOfText p_ends = none ∧
    (∀ c, domainsOfText p_ends c = 0) ∧ (∀ q, labelOfText p_ends q = 0) := by
  have hdl : declLines p_ends = pEndsD := pEnds_text.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Decl.ofText, hdl, domainsOfText, labelOfText, durableOfText, pEndsD,
      List.foldl_cons, List.foldl_nil, List.any_cons, List.any_nil, List.all_cons, List.all_nil,
      List.filterMap_cons, List.filterMap_nil, Bool.false_or, Bool.or_false, Bool.false_eq_true,
      ite_false] <;>
    first
      | exact True.intro
      | rfl
      | (intro _; first | exact True.intro | rfl)
      | (intro _ _; first | exact True.intro | rfl)

/-- `p_ends` draws question `0` fairly and no other question. -/
theorem pEnds_random : (Decl.ofText p_ends).random 0 = [1, 1] ∧
    ∀ q, q ≠ 0 → (Decl.ofText p_ends).random q = [] := by
  refine ⟨?_, ?_⟩
  · have h := pEnds_declB.2.2.2.2.2.2.1 0
    simp only [↓reduceIte] at h
    exact h
  · intro q hq
    have h := pEnds_declB.2.2.2.2.2.2.1 q
    have hne : ¬ ((0 : Nat) = q) := fun hh => hq hh.symm
    simp only [hne, ↓reduceIte] at h
    exact h

/-- The declarations of `p_term` in the form the B legs read. -/
theorem pTerm_declB :
    (∀ c, (Decl.ofText p_term).outside c = false) ∧
    (∀ c, (Decl.ofText p_term).clearance c = 0) ∧ (∀ d, (Decl.ofText p_term).level d = 0) ∧
    (∀ q, (Decl.ofText p_term).qlabel q = 0) ∧ (Decl.ofText p_term).deterministic = false ∧
    (Decl.ofText p_term).faults = none ∧
    (∀ q, (Decl.ofText p_term).random q = if 0 = q then [1, 1] else []) ∧
    (Decl.ofText p_term).ends = [] ∧
    (∀ c, (Decl.ofText p_term).terminates c = (0 == c)) ∧
    (∀ c, (Decl.ofText p_term).expected c = if 0 = c then some 1000 else none) ∧
    (∀ q, (Decl.ofText p_term).privacy q = none) ∧ (∀ q, (Decl.ofText p_term).guess q = none) ∧
    (∀ ch, (Decl.ofText p_term).protocol ch = none) ∧
    (∀ ch, (Decl.ofText p_term).session ch = none) ∧ (∀ c, (Decl.ofText p_term).reach c = none) ∧
    (∀ d, (Decl.ofText p_term).share d = none) ∧
    (∀ d, (Decl.ofText p_term).budget d = none) ∧ (∀ d, (Decl.ofText p_term).memLimit d = none) ∧
    (∀ l, (Decl.ofText p_term).holdLimit l = none) ∧ (Decl.ofText p_term).constDuration = none ∧
    (∀ w, (Decl.ofText p_term).recover w = true) ∧
    (∀ c ch, (Decl.ofText p_term).release c ch = false) ∧
    (∀ d e, (Decl.ofText p_term).switches d e = decide (d = e)) ∧
    (∀ c, (Decl.ofText p_term).device c = false) ∧ durableOfText p_term = none ∧
    (∀ c, domainsOfText p_term c = 0) ∧ (∀ q, labelOfText p_term q = 0) := by
  have hdl : declLines p_term = pTermD := pTerm_text.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Decl.ofText, hdl, domainsOfText, labelOfText, durableOfText, pTermD,
      List.foldl_cons, List.foldl_nil, List.any_cons, List.any_nil, List.all_cons, List.all_nil,
      List.filterMap_cons, List.filterMap_nil, Bool.false_or, Bool.or_false, Bool.false_eq_true,
      ite_false] <;>
    first
      | exact True.intro
      | rfl
      | (intro _; first | exact True.intro | rfl)
      | (intro _ _; first | exact True.intro | rfl)

/-- `p_term` draws question `0` fairly and no other question. -/
theorem pTerm_random : (Decl.ofText p_term).random 0 = [1, 1] ∧
    ∀ q, q ≠ 0 → (Decl.ofText p_term).random q = [] := by
  refine ⟨?_, ?_⟩
  · have h := pTerm_declB.2.2.2.2.2.2.1 0
    simp only [↓reduceIte] at h
    exact h
  · intro q hq
    have h := pTerm_declB.2.2.2.2.2.2.1 q
    have hne : ¬ ((0 : Nat) = q) := fun hh => hq hh.symm
    simp only [hne, ↓reduceIte] at h
    exact h

/-- The declarations of `p_priv` in the form the B legs read. -/
theorem pPriv_declB :
    (∀ c, (Decl.ofText p_priv).outside c = false) ∧
    (∀ c, (Decl.ofText p_priv).clearance c = 0) ∧ (∀ d, (Decl.ofText p_priv).level d = 0) ∧
    (∀ q, (Decl.ofText p_priv).qlabel q = 0) ∧ (Decl.ofText p_priv).deterministic = false ∧
    (Decl.ofText p_priv).faults = none ∧
    (∀ q, (Decl.ofText p_priv).random q =
      if 2 = q then [1, 1] else if 1 = q then [1, 1] else []) ∧
    (Decl.ofText p_priv).ends = [] ∧
    (∀ c, (Decl.ofText p_priv).terminates c = false) ∧
    (∀ c, (Decl.ofText p_priv).expected c = none) ∧
    (∀ q, (Decl.ofText p_priv).privacy q = if 0 = q then some (4, 2) else none) ∧
    (∀ q, (Decl.ofText p_priv).guess q = none) ∧
    (∀ ch, (Decl.ofText p_priv).protocol ch = none) ∧
    (∀ ch, (Decl.ofText p_priv).session ch = none) ∧ (∀ c, (Decl.ofText p_priv).reach c = none) ∧
    (∀ d, (Decl.ofText p_priv).share d = none) ∧
    (∀ d, (Decl.ofText p_priv).budget d = none) ∧ (∀ d, (Decl.ofText p_priv).memLimit d = none) ∧
    (∀ l, (Decl.ofText p_priv).holdLimit l = none) ∧ (Decl.ofText p_priv).constDuration = none ∧
    (∀ w, (Decl.ofText p_priv).recover w = true) ∧
    (∀ c ch, (Decl.ofText p_priv).release c ch = false) ∧
    (∀ d e, (Decl.ofText p_priv).switches d e = decide (d = e)) ∧
    (∀ c, (Decl.ofText p_priv).device c = false) ∧ durableOfText p_priv = none ∧
    (∀ c, domainsOfText p_priv c = 0) ∧ (∀ q, labelOfText p_priv q = 0) := by
  have hdl : declLines p_priv = pPrivD := pPriv_text.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Decl.ofText, hdl, domainsOfText, labelOfText, durableOfText, pPrivD,
      List.foldl_cons, List.foldl_nil, List.any_cons, List.any_nil, List.all_cons, List.all_nil,
      List.filterMap_cons, List.filterMap_nil, Bool.false_or, Bool.or_false, Bool.false_eq_true,
      ite_false] <;>
    first
      | exact True.intro
      | rfl
      | (intro _; first | exact True.intro | rfl)
      | (intro _ _; first | exact True.intro | rfl)

/-- `p_priv` draws questions `1` and `2` fairly and no other question. -/
theorem pPriv_random : (Decl.ofText p_priv).random 1 = [1, 1] ∧
    (Decl.ofText p_priv).random 2 = [1, 1] ∧ (Decl.ofText p_priv).random 0 = [] ∧
    ∀ q, q ≠ 1 → q ≠ 2 → (Decl.ofText p_priv).random q = [] := by
  have hr := pPriv_declB.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hr 1
    simp only [show ¬ ((2 : Nat) = 1) from by omega, ↓reduceIte] at h
    exact h
  · have h := hr 2
    simp only [↓reduceIte] at h
    exact h
  · have h := hr 0
    simp only [show ¬ ((2 : Nat) = 0) from by omega, show ¬ ((1 : Nat) = 0) from by omega,
      ↓reduceIte] at h
    exact h
  · intro q h1 h2
    have h := hr q
    have hd2 : ¬ ((2 : Nat) = q) := fun hh => h2 hh.symm
    have hd1 : ¬ ((1 : Nat) = q) := fun hh => h1 hh.symm
    simp only [hd2, hd1, ↓reduceIte] at h
    exact h

/-- The declarations of `p_guess` in the form the B legs read. -/
theorem pGuess_declB :
    (∀ c, (Decl.ofText p_guess).outside c = false) ∧
    (∀ c, (Decl.ofText p_guess).clearance c = 0) ∧ (∀ d, (Decl.ofText p_guess).level d = 0) ∧
    (∀ q, (Decl.ofText p_guess).qlabel q = 0) ∧ (Decl.ofText p_guess).deterministic = false ∧
    (Decl.ofText p_guess).faults = none ∧
    (∀ q, (Decl.ofText p_guess).random q =
      if 1 = q then [1, 1] else if 0 = q then [1, 1] else []) ∧
    (Decl.ofText p_guess).ends = [] ∧
    (∀ c, (Decl.ofText p_guess).terminates c = false) ∧
    (∀ c, (Decl.ofText p_guess).expected c = none) ∧
    (∀ q, (Decl.ofText p_guess).privacy q = none) ∧
    (∀ q, (Decl.ofText p_guess).guess q = if 0 = q then some (1, 2, 2) else none) ∧
    (∀ ch, (Decl.ofText p_guess).protocol ch = none) ∧
    (∀ ch, (Decl.ofText p_guess).session ch = none) ∧ (∀ c, (Decl.ofText p_guess).reach c = none) ∧
    (∀ d, (Decl.ofText p_guess).share d = none) ∧
    (∀ d, (Decl.ofText p_guess).budget d = none) ∧ (∀ d, (Decl.ofText p_guess).memLimit d = none) ∧
    (∀ l, (Decl.ofText p_guess).holdLimit l = none) ∧ (Decl.ofText p_guess).constDuration = none ∧
    (∀ w, (Decl.ofText p_guess).recover w = true) ∧
    (∀ c ch, (Decl.ofText p_guess).release c ch = false) ∧
    (∀ d e, (Decl.ofText p_guess).switches d e = decide (d = e)) ∧
    (∀ c, (Decl.ofText p_guess).device c = false) ∧ durableOfText p_guess = none ∧
    (∀ c, domainsOfText p_guess c = 0) ∧ (∀ q, labelOfText p_guess q = 0) := by
  have hdl : declLines p_guess = pGuessD := pGuess_text.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Decl.ofText, hdl, domainsOfText, labelOfText, durableOfText, pGuessD,
      List.foldl_cons, List.foldl_nil, List.any_cons, List.any_nil, List.all_cons, List.all_nil,
      List.filterMap_cons, List.filterMap_nil, Bool.false_or, Bool.or_false, Bool.false_eq_true,
      ite_false] <;>
    first
      | exact True.intro
      | rfl
      | (intro _; first | exact True.intro | rfl)
      | (intro _ _; first | exact True.intro | rfl)

/-- `p_guess` draws questions `0` and `1` fairly and no other question. -/
theorem pGuess_random : (Decl.ofText p_guess).random 0 = [1, 1] ∧
    (Decl.ofText p_guess).random 1 = [1, 1] ∧
    ∀ q, q ≠ 0 → q ≠ 1 → (Decl.ofText p_guess).random q = [] := by
  have hr := pGuess_declB.2.2.2.2.2.2.1
  refine ⟨?_, ?_ , ?_⟩
  · have h := hr 0
    simp only [show ¬ ((1 : Nat) = 0) from by omega, ↓reduceIte] at h
    exact h
  · have h := hr 1
    simp only [↓reduceIte] at h
    exact h
  · intro q h0 h1
    have h := hr q
    have hd1 : ¬ ((1 : Nat) = q) := fun hh => h1 hh.symm
    have hd0 : ¬ ((0 : Nat) = q) := fun hh => h0 hh.symm
    simp only [hd1, hd0, ↓reduceIte] at h
    exact h

end Gabbro.Core.Goal.M1.ProbB
