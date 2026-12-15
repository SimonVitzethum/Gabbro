module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.EndsReached

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The bound function for the ending probability of `p_ends` on S (assignment K3-W9): `1`
  once the first answer to question `0` is `1` (the sending loop may run past `100` steps),
  `0` once it is anything else (the invariant bound of `EndsReached` excludes
  `WithoutEndS 0 100`), and `1/2` before the first answer (the fair draw). Plus the
  append facts for the first answer before the first hardware choice, and the shape of a
  drawn pick of `p_ends`.
-/

/-- The bound on the not-ending probability of `p_ends` along a history. -/
def endsB {M : CodeModel} (h : List S.SChoice) : ℚ :=
  if S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) = some 1 then 1
  else if (S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h)).isNone then 1 / 2
  else 0

/-- The bound is `1` after the first answer `1`. -/
theorem endsB_of_some_one {M : CodeModel} {h : List S.SChoice}
    (hfa : S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) = some 1) :
    endsB (M := M) h = 1 := by
  simp only [endsB, if_pos hfa]

/-- The bound is `0` after a first answer other than `1`. -/
theorem endsB_of_some_ne_one {M : CodeModel} {h : List S.SChoice} {v : Nat} (hv : v ≠ 1)
    (hfa : S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) = some v) :
    endsB (M := M) h = 0 := by
  have hne : S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) ≠ some 1 := by
    rw [hfa]
    intro hh
    exact hv (Option.some.inj hh).symm
  simp only [endsB, if_neg hne, hfa, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]

/-- The bound is `1/2` before the first answer. -/
theorem endsB_of_none {M : CodeModel} {h : List S.SChoice}
    (hfa : S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) = none) :
    endsB (M := M) h = 1 / 2 := by
  have hne : S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) ≠ some 1 := by
    rw [hfa]
    intro hh
    cases hh
  simp only [endsB, if_neg hne, hfa, Option.isNone_none, ↓reduceIte]

/-- The bound is nonnegative. -/
theorem endsB_nonneg {M : CodeModel} (h : List S.SChoice) : 0 ≤ endsB (M := M) h := by
  cases hfa : S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) with
  | none =>
      rw [endsB_of_none hfa]
      exact div_nonneg zero_le_one (Nat.cast_nonneg 2)
  | some v =>
      by_cases hv : v = 1
      · subst hv
        rw [endsB_of_some_one hfa]
        exact zero_le_one
      · rw [endsB_of_some_ne_one hv hfa]

/-- No crash or fault in a history, from the absence of a bad choice. -/
theorem not_bad_all_of_not_exists {h : List S.SChoice}
    (hbad : ¬ ∃ ch ∈ h, ch.1 = some .crash ∨ ∃ a v, ch.1 = some (.fault a v)) :
    ∀ c ∈ h, c.1 ≠ some .crash ∧ ∀ a v, c.1 ≠ some (.fault a v) := by
  intro c hc
  refine ⟨fun hh => hbad ⟨c, hc, Or.inl hh⟩, fun a v hh => hbad ⟨c, hc, Or.inr ⟨a, v, hh⟩⟩⟩

/-- After a crash or fault somewhere in the history, appending one choice keeps the first
    answer before the hardware choice. -/
theorem firstAnswer_beforeHwS_append_of_bad {img : S.SImage} {h : List S.SChoice}
    {ch : S.SChoice}
    (hbad : ∃ ch' ∈ h, ch'.1 = some .crash ∨ ∃ a v, ch'.1 = some (.fault a v)) :
    S.firstAnswerS img 0 (S.beforeHwS (h ++ [ch])) =
      S.firstAnswerS img 0 (S.beforeHwS h) := by
  rw [beforeHwS_append_of_bad hbad]

/-- With no crash or fault before the append and none in the appended choice, the first
    answer before the hardware choice extends by the appended choice. -/
theorem firstAnswer_beforeHwS_append_of_not_bad {img : S.SImage} {h : List S.SChoice}
    {ch : S.SChoice}
    (hh : ∀ c ∈ h, c.1 ≠ some .crash ∧ ∀ a v, c.1 ≠ some (.fault a v))
    (hc : ch.1 ≠ some .crash ∧ ∀ a v, ch.1 ≠ some (.fault a v)) :
    S.firstAnswerS img 0 (S.beforeHwS (h ++ [ch])) =
      (S.firstAnswerS img 0 (S.beforeHwS h)).or (match ch.1 with
        | some (.call _ n args r _) => if img.io.input n args = some 0 then some r else none
        | _ => none) := by
  rw [beforeHwS_append hh hc, firstAnswerS_append]

/-- An appended choice never changes an existing first answer before the hardware choice. -/
theorem firstAnswer_beforeHwS_append_some {img : S.SImage} {h : List S.SChoice}
    {ch : S.SChoice} {v : Nat}
    (hfa : S.firstAnswerS img 0 (S.beforeHwS h) = some v) :
    S.firstAnswerS img 0 (S.beforeHwS (h ++ [ch])) = some v := by
  by_cases hbad : ∃ ch' ∈ h, ch'.1 = some .crash ∨ ∃ a v, ch'.1 = some (.fault a v)
  · rw [firstAnswer_beforeHwS_append_of_bad hbad, hfa]
  · have hh := not_bad_all_of_not_exists hbad
    by_cases hc : ch.1 = some .crash ∨ ∃ a v, ch.1 = some (.fault a v)
    · rw [beforeHwS_append_bad_singleton hh hc, hfa]
    · have hcc : ch.1 ≠ some .crash ∧ ∀ a v, ch.1 ≠ some (.fault a v) :=
        ⟨fun hh2 => hc (Or.inl hh2), fun a v hh2 => hc (Or.inr ⟨a, v, hh2⟩)⟩
      rw [firstAnswer_beforeHwS_append_of_not_bad hh hcc, hfa]
      rfl

/-- A pick that draws nothing does not introduce a first answer to question `0` of
    `p_ends`. -/
theorem firstAnswer_beforeHwS_append_of_draw_none {M : CodeModel}
    (hf : M.srules.forms p_ends = [p_ends]) {h : List S.SChoice} {ch : S.SChoice}
    (hfa : S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) = none)
    (hdraw : S.drawS (M.simage p_ends) ch = none) :
    S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS (h ++ [ch])) = none := by
  by_cases hbad : ∃ ch' ∈ h, ch'.1 = some .crash ∨ ∃ a v, ch'.1 = some (.fault a v)
  · rw [firstAnswer_beforeHwS_append_of_bad hbad, hfa]
  · have hh := not_bad_all_of_not_exists hbad
    by_cases hc : ch.1 = some .crash ∨ ∃ a v, ch.1 = some (.fault a v)
    · rw [beforeHwS_append_bad_singleton hh hc, hfa]
    · have hcc : ch.1 ≠ some .crash ∧ ∀ a v, ch.1 ≠ some (.fault a v) :=
        ⟨fun hh2 => hc (Or.inl hh2), fun a v hh2 => hc (Or.inr ⟨a, v, hh2⟩)⟩
      rw [firstAnswer_beforeHwS_append_of_not_bad hh hcc, hfa]
      simp only [Option.none_or]
      cases h1 : ch.1 with
      | none => rfl
      | some e =>
          cases e with
          | call k n args r ps =>
              cases hin : (M.simage p_ends).io.input n args with
              | none =>
                  simp only [h1, hin, ↓reduceIte]
                  rfl
              | some q =>
                  by_cases hq : q = 0
                  · subst hq
                    exfalso
                    have hsome : S.drawS (M.simage p_ends) ch = some [1, 1] := by
                      simp only [S.drawS, h1, hin, ends_random_decl hf]
                      rfl
                    rw [hsome] at hdraw
                    cases hdraw
                  · simp only [h1, hin]
                    rw [if_neg (fun hh2 => hq (Option.some.inj hh2))]
          | _ => rfl

/-- A drawn pick of `p_ends` asks question `0` with weights `[1, 1]`. -/
theorem drawS_some_ends {M : CodeModel} (hf : M.srules.forms p_ends = [p_ends])
    {ch : S.SChoice} {ws : List Nat} (hdraw : S.drawS (M.simage p_ends) ch = some ws) :
    ws = [1, 1] ∧ ∃ k n args r ps, ch.1 = some (.call k n args r ps) ∧
      (M.simage p_ends).io.input n args = some 0 := by
  cases h1 : ch.1 with
  | none =>
      simp only [S.drawS, h1] at hdraw
      cases hdraw
  | some e =>
      cases e with
      | call k n args r ps =>
          cases hin : (M.simage p_ends).io.input n args with
          | none =>
              simp only [S.drawS, h1, hin] at hdraw
              cases hdraw
          | some q =>
              by_cases hq : (M.simage p_ends).decl.random q = []
              · simp only [S.drawS, h1, hin, hq, ↓reduceIte] at hdraw
                cases hdraw
              · have hws : (M.simage p_ends).decl.random q = ws := by
                  have hh := hdraw
                  simp only [S.drawS, h1, hin, if_neg hq, Option.some.injEq] at hh
                  exact hh
                by_cases hq0 : q = 0
                · subst hq0
                  refine ⟨?_, k, n, args, r, ps, h1, hin⟩
                  rw [ends_random_decl hf] at hws
                  simp only [↓reduceIte] at hws
                  exact hws.symm
                · exfalso
                  apply hq
                  rw [ends_random_decl hf]
                  simp only [hq0, ↓reduceIte]
      | _ =>
          simp only [S.drawS, h1] at hdraw
          cases hdraw

end Gabbro.Core.Goal.M1
