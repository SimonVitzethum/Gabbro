module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.EndsHist

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Base facts for the preservation of the history invariant of `p_ends` (assignment K3-W9):
  appending a non-stop choice keeps a history unstopped, the random declaration of
  `p_ends`, and the absence of crash and fault choices in a history equal to its own
  hardware-free prefix.
-/


/-- Appending a choice that is no stop call and no trap keeps a history unstopped, given a
    live thread `0` of context `0` at the end of the history and no other thread after it. -/
theorem stopped_append {img : S.SImage} {os : S.Os} {h : List S.SChoice} {ch : S.SChoice}
    (hstop : ¬ S.StoppedS img os 0 h)
    (hex : ∃ t, (S.lastS os h).threads 0 = some t ∧ img.decl.ctxOf t.entry = some 0)
    (honly : ∀ j, j ≠ 0 → ch.2.threads j = none)
    (hch : (∀ j k n args r ps, ch.1 = some (.call k n args r ps) →
      os.stops n args ≠ some j) ∧ ∀ k, ch.1 ≠ some (.trap k)) :
    ¬ S.StoppedS img os 0 (h ++ [ch]) := by
  rintro ⟨j, t, hj, hctx, i, ch', hi, hstopcall, u, hpre, hpre2⟩
  have hlast : S.lastS os (h ++ [ch]) = ch.2 := by
    simp only [S.lastS, List.getLast?_append, List.getLast?_singleton, Option.map_some,
      Option.getD_some] <;> rfl
  rw [hlast] at hj
  have hlen : i < (h ++ [ch]).length := (List.getElem?_eq_some_iff.mp hi).1
  by_cases hi2 : i < h.length
  · apply hstop
    obtain ⟨t0, ht0, hctx0⟩ := hex
    have hj0 : j = 0 := by
      by_contra hj0
      rw [honly j hj0] at hj
      cases hj
    subst hj0
    refine ⟨0, t0, ht0, hctx0, i, ch', ?_, ?_, u, ?_, hpre2⟩
    · rwa [List.getElem?_append_left hi2] at hi
    · rcases hstopcall with ⟨k, n, args, r, ps, hch1, hstops⟩ | ⟨k, hch1⟩
      · exact Or.inl ⟨k, n, args, r, ps, hch1, hstops⟩
      · exact Or.inr ⟨k, hch1⟩
    · have htake : (h ++ [ch]).take i = h.take i :=
        List.take_append_of_le_length (by omega)
      rw [htake] at hpre
      exact hpre
  · have hilen : i = h.length := by
      simp only [List.length_append, List.length_singleton] at hlen
      omega
    subst hilen
    rw [List.getElem?_append_right (Nat.le_refl _)] at hi
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    rcases hstopcall with ⟨k, n, args, r, ps, hch1, hstops⟩ | ⟨k, hch1⟩
    · exact hch.1 j k n args r ps hch1 hstops
    · exact hch.2 k hch1

/-- The random declaration of `p_ends`: question `0` is a fair coin, others are not random. -/
theorem ends_random_decl {M : CodeModel} (hf : M.srules.forms p_ends = [p_ends]) :
    ∀ q, (M.simage p_ends).decl.random q = if q = 0 then [1, 1] else [] := by
  intro q
  have himage : (M.simage p_ends).decl.random q = (Decl.ofText p_ends).random q := rfl
  rw [himage]
  by_cases hq : q = 0
  · subst hq
    exact pEnds_decl.2
  · have h0q : (0 : Nat) ≠ q := fun hh => hq hh.symm
    simp only [p_ends, decl_random_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
    simp only [pEndsD, hq, h0q, List.foldl_cons, List.foldl_nil, ↓reduceIte]

/-- A history equal to its hardware-free prefix contains no crash or fault choice. -/
theorem notbad_of_beforeHwS_eq_self {h : List S.SChoice} (hfrozen : S.beforeHwS h = h) :
    ∀ c ∈ h, c.1 ≠ some .crash ∧ ∀ a v, c.1 ≠ some (.fault a v) := by
  have hlt : ∀ {l : List S.SChoice},
      (∃ ch ∈ l, ch.1 = some .crash ∨ ∃ a v, ch.1 = some (.fault a v)) →
      S.beforeHwS l ≠ l := by
    intro l hl
    induction l with
    | nil =>
        obtain ⟨ch, hch, -⟩ := hl
        cases hch
    | cons x xs ih =>
        cases hx : x.1 with
        | none =>
            simp only [S.beforeHwS, List.takeWhile_cons, hx, if_true]
            intro heq
            apply ih
            · obtain ⟨ch, hch, hbad⟩ := hl
              refine ⟨ch, ?_, hbad⟩
              simp only [List.mem_cons] at hch
              rcases hch with rfl | hch
              · rw [hx] at hbad
                rcases hbad with hbad | ⟨a, v, hbad⟩ <;> cases hbad
              · exact hch
            · exact congrArg List.tail heq
        | some e =>
            cases e with
            | crash =>
                simp only [S.beforeHwS, List.takeWhile_cons, hx, Bool.false_eq_true,
                  ↓reduceIte]
                intro heq
                cases heq
            | fault a' v =>
                simp only [S.beforeHwS, List.takeWhile_cons, hx, Bool.false_eq_true,
                  ↓reduceIte]
                intro heq
                cases heq
            | _ =>
                simp only [S.beforeHwS, List.takeWhile_cons, hx, if_true]
                intro heq
                apply ih
                · obtain ⟨ch, hch, hbad⟩ := hl
                  refine ⟨ch, ?_, hbad⟩
                  simp only [List.mem_cons] at hch
                  rcases hch with rfl | hch
                  · rw [hx] at hbad
                    rcases hbad with hbad | ⟨a, v, hbad⟩ <;>
                      simp only [Option.some.injEq] at hbad <;> cases hbad
                  · exact hch
                · exact congrArg List.tail heq
  intro c hc
  by_contra hbad
  exact (hlt ⟨c, hc, by
    push_neg at hbad
    by_cases hc1 : c.1 = some .crash
    · exact Or.inl hc1
    · exact Or.inr (hbad hc1)⟩) hfrozen
end Gabbro.Core.Goal.M1
