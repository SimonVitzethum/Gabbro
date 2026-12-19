module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.ExpLemmas

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  History invariants for the probabilistic leg of `p_ends` on S (assignment K3-W9): the
  append lemmas for `beforeHwS`, `stepsOfS` and `firstAnswerS`, and preservation of the
  history invariant (the drawn answer, the saved registers, a step bound off the long loop,
  and no stopped context) along every valid adversary's reached histories.
-/

/-- `beforeHwS` of an append after a crash or fault in the history is the prefix. -/
theorem beforeHwS_append_of_bad {h : List S.SChoice} {l : List S.SChoice}
    (hh : ∃ ch ∈ h, ch.1 = some .crash ∨ ∃ a v, ch.1 = some (.fault a v)) :
    S.beforeHwS (h ++ l) = S.beforeHwS h := by
  induction h with
  | nil =>
      obtain ⟨ch, hch, -⟩ := hh
      cases hch
  | cons a h ih =>
      cases ha : a.1 with
      | none =>
          obtain ⟨ch, hch, hbad⟩ := hh
          have hch' : ch ∈ h := by
            simp only [List.mem_cons] at hch
            rcases hch with rfl | hch
            · rw [ha] at hbad
              rcases hbad with hbad | ⟨x, y, hbad⟩ <;> cases hbad
            · exact hch
          simp only [S.beforeHwS, List.cons_append, List.takeWhile_cons, ha, Bool.false_eq_true,
            ↓reduceIte]
          exact congrArg (a :: ·) (ih ⟨ch, hch', hbad⟩)
      | some e =>
          cases e with
          | crash =>
              simp only [S.beforeHwS, List.cons_append, List.takeWhile_cons, ha, Bool.false_eq_true,
            ↓reduceIte]
          | fault a' v =>
              simp only [S.beforeHwS, List.cons_append, List.takeWhile_cons, ha, Bool.false_eq_true,
            ↓reduceIte]
          | _ =>
              simp only [S.beforeHwS, List.cons_append, List.takeWhile_cons, ha, Bool.false_eq_true,
            ↓reduceIte]
              exact congrArg (a :: ·) (ih (by
                obtain ⟨ch, hch, hbad⟩ := hh
                refine ⟨ch, ?_, hbad⟩
                simp only [List.mem_cons] at hch
                rcases hch with h1 | h1
                · subst h1
                  rw [ha] at hbad
                  rcases hbad with hbad | ⟨x, y, hbad⟩ <;>
                    simp only [Option.some.injEq] at hbad <;> cases hbad
                · exact h1))

/-- `beforeHwS` of an append ending in a crash or fault, over a history with none, is the prefix. -/
theorem beforeHwS_append_bad_singleton {h : List S.SChoice} {ch : S.SChoice}
    (hh : ∀ c ∈ h, c.1 ≠ some .crash ∧ ∀ a v, c.1 ≠ some (.fault a v))
    (hc : ch.1 = some .crash ∨ ∃ a v, ch.1 = some (.fault a v)) :
    S.beforeHwS (h ++ [ch]) = S.beforeHwS h := by
  induction h with
  | nil =>
      simp only [S.beforeHwS, List.nil_append, List.takeWhile_cons, List.takeWhile_nil]
      rcases hc with hc | ⟨a, v, hc⟩ <;>
        simp only [S.beforeHwS, List.takeWhile_cons, hc, Bool.false_eq_true, ↓reduceIte,
          List.takeWhile_nil]
  | cons a h ih =>
      have ha := hh a List.mem_cons_self
      have hh' : ∀ c ∈ h, c.1 ≠ some .crash ∧ ∀ a' v, c.1 ≠ some (.fault a' v) :=
        fun c hc' => hh c (List.mem_cons_of_mem _ hc')
      cases ha1 : a.1 with
      | none =>
          simp only [S.beforeHwS, List.cons_append, List.takeWhile_cons, ha1, if_true]
          exact congrArg (a :: ·) (ih hh')
      | some e =>
          cases e with
          | crash => exact absurd ha1 ha.1
          | fault a' v => exact absurd ha1 (ha.2 a' v)
          | _ =>
              simp only [S.beforeHwS, List.cons_append, List.takeWhile_cons, ha1, if_true]
              exact congrArg (a :: ·) (ih hh')

/-- `beforeHwS` of an append with no crash or fault anywhere is the append of prefixes (no
    operating system parameter occurs). -/
theorem beforeHwS_append {h : List S.SChoice} {ch : S.SChoice}
    (hh : ∀ c ∈ h, c.1 ≠ some .crash ∧ ∀ a v, c.1 ≠ some (.fault a v))
    (hc : ch.1 ≠ some .crash ∧ ∀ a v, ch.1 ≠ some (.fault a v)) :
    S.beforeHwS (h ++ [ch]) = S.beforeHwS h ++ [ch] := by
  induction h with
  | nil =>
      simp only [S.beforeHwS, List.takeWhile_cons, List.nil_append]
      cases hc1 : ch.1 with
      | none => simp only [hc1, if_true, List.takeWhile_nil, List.nil_append]
      | some e =>
          cases e with
          | crash => exact absurd hc1 hc.1
          | fault a v => exact absurd hc1 (hc.2 a v)
          | _ => simp only [hc1, if_true, List.takeWhile_nil, List.nil_append]
  | cons a h ih =>
      have ha := hh a (List.mem_cons_self)
      have hh' : ∀ c ∈ h, c.1 ≠ some .crash ∧ ∀ a' v, c.1 ≠ some (.fault a' v) :=
        fun c hc' => hh c (List.mem_cons_of_mem _ hc')
      cases ha1 : a.1 with
      | none =>
          simp only [S.beforeHwS, List.takeWhile_cons, ha1, List.cons_append]
          exact congrArg (a :: ·) (ih hh')
      | some e =>
          cases e with
          | crash => exact absurd ha1 ha.1
          | fault a' v => exact absurd ha1 (ha.2 a' v)
          | _ =>
              simp only [S.beforeHwS, List.takeWhile_cons, ha1, List.cons_append]
              exact congrArg (a :: ·) (ih hh')

/-- `beforeHwS h = h` when no choice of `h` is a crash or fault. -/
theorem beforeHwS_of_not_bad {h : List S.SChoice}
    (hh : ∀ c ∈ h, c.1 ≠ some .crash ∧ ∀ a v, c.1 ≠ some (.fault a v)) :
    S.beforeHwS h = h := by
  induction h with
  | nil => rfl
  | cons a h ih =>
      have ha := hh a (List.mem_cons_self)
      have hh' : ∀ c ∈ h, c.1 ≠ some .crash ∧ ∀ a' v, c.1 ≠ some (.fault a' v) :=
        fun c hc' => hh c (List.mem_cons_of_mem _ hc')
      cases ha1 : a.1 with
      | none =>
          simp only [S.beforeHwS, List.takeWhile_cons, ha1, if_true]
          exact congrArg (a :: ·) (ih hh')
      | some e =>
          cases e with
          | crash => exact absurd ha1 ha.1
          | fault a' v => exact absurd ha1 (ha.2 a' v)
          | _ =>
              simp only [S.beforeHwS, List.takeWhile_cons, ha1, if_true]
              exact congrArg (a :: ·) (ih hh')

/-- The first answer of an appended history. -/
theorem firstAnswerS_append {img : S.SImage} {q : Nat}
    {h : List S.SChoice} {ch : S.SChoice} :
    S.firstAnswerS img q (h ++ [ch]) =
      (S.firstAnswerS img q h).or (match ch.1 with
        | some (.call _ n args r _) => if img.io.input n args = some q then some r else none
        | _ => none) := by
  simp only [S.firstAnswerS, List.findSome?_append, List.findSome?_singleton]
  cases h1 : ch.1 with
  | none => rfl
  | some e => cases e <;> rfl

/-- The step count of an appended history. -/
theorem stepsOfS_append {img : S.SImage} {os : S.Os} {c : Nat}
    {h : List S.SChoice} {ch : S.SChoice} :
    S.stepsOfS img os c (h ++ [ch]) = S.stepsOfS img os c h +
      (if (match ch.1.bind S.SEv.thread with
        | some k => ((S.lastS os h).threads k).bind (fun t => img.decl.ctxOf t.entry) ==
            some c
        | none => false) = true
      then 1 else 0) := by
  simp only [S.stepsOfS]
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
    List.length_append]
  have hget : (h ++ [ch])[h.length]? = some ch := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero]
  have htake : (h ++ [ch]).take h.length = h := List.take_left' rfl
  simp only [List.filter_cons, List.filter_nil, hget, htake]
  have hfilter : (List.range h.length).filter (fun j =>
        match (h ++ [ch])[j]?.bind fun ch => ch.1.bind S.SEv.thread with
        | some k =>
          (((S.lastS os (List.take j (h ++ [ch]))).threads k).bind
            fun t => img.decl.ctxOf t.entry) == some c
        | none => false) =
      (List.range h.length).filter (fun j =>
        match h[j]?.bind fun ch => ch.1.bind S.SEv.thread with
        | some k =>
          (((S.lastS os (List.take j h)).threads k).bind
            fun t => img.decl.ctxOf t.entry) == some c
        | none => false) := by
    apply List.filter_congr
    intro j hj
    have hjlt : j < h.length := List.mem_range.mp hj
    rw [List.getElem?_append_left hjlt, List.take_append_of_le_length (by omega)]
  by_cases hinc : (match ch.1.bind S.SEv.thread with
      | some k => ((S.lastS os h).threads k).bind (fun t => img.decl.ctxOf t.entry) ==
          some c
      | none => false) = true
  · rw [if_pos hinc]
    simp only [hinc, Option.bind_some, ↓reduceIte, List.length_singleton]
    split
    · simp only [List.length_singleton]
      exact congrArg (fun x => x + 1) (congrArg List.length hfilter)
    · rename_i hneg
      exact absurd hinc hneg
  · rw [if_neg hinc]
    simp only [hinc, Option.bind_some, ↓reduceIte, List.length_nil, Nat.add_zero]
    split
    · rename_i hpos
      exact absurd hpos hinc
    · exact congrArg List.length hfilter

/-- The history invariant for the probabilistic leg of `p_ends`. -/
def endsHistInv {M : CodeModel} {os : S.Os} {hw : S.SHw} (A : S.SAdversary)
    (h : List S.SChoice) : Prop :=
  S.ReachedSF (M.simage p_ends) os hw A h ∧
  endsInv (S.lastS os (S.beforeHwS h)) ∧
  (∀ t, (S.lastS os (S.beforeHwS h)).threads 0 = some t →
    (S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) = none ↔ t.rip ≤ 2) ∧
    (∀ v, S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) = some v → v = 0 ∨ v = 1) ∧
    (∀ v, S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) = some v →
      3 ≤ t.rip → t.rip ≤ 7 → t.reg .rax = v) ∧
    (∀ v, S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) = some v →
      4 ≤ t.rip → t.reg .r12 = v) ∧
    (9 ≤ t.rip → t.done = false →
      S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) = some 1) ∧
    (S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) ≠ some 1 →
      S.stepsOfS (M.simage p_ends) os 0 (S.beforeHwS h) ≤
        2 * t.rip + 4 + (if t.blocked then 2 else 1))) ∧
  ¬ S.StoppedS (M.simage p_ends) os 0 (S.beforeHwS h)
