module

public import Core.Trusted.Runs.Forms
public import Core.Lang.M0a.Proofs.Place.Code
public import Core.Lang.M0a.Proofs.Decls.Rows

/-
  The sites of a core text and the addresses that perform them: every line with an effect is one site, its instruction
  is at one address, and no other instruction has an effect (`sites_core`). No machine is named here.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The effect an instruction of the stage names, if it names one. -/
def _root_.Gabbro.Core.Ref.Instr.names : Instr → Option Effect
  | .allocS .. => some .alloc
  | .free _ => some .free
  | .send .. => some .send
  | .ask _ => some .ask
  | .assert _ => some .clause
  | .spawn .. => some .spawn
  | .join _ => some .join
  | .preempt _ => some .preempt
  | .lock .. => some .lock
  | .unlock _ => some .unlock
  | .share .. => some .share
  | .grant .. => some .grant
  | _ => none

/-- The effect a line names. -/
def KLine.names : KLine → Option Effect
  | .atom a => (a.instr id).names
  | _ => none

theorem Atom.names_instr (a : Atom) (ρ : Nat → Reg) : (a.instr ρ).names = (a.instr id).names := by
  cases a with
  | more x _ => cases x <;> rfl
  | _ => rfl

theorem names_expr (ρ : Nat → Reg) (e : KExpr) : ∀ d t, ∀ i ∈ e.instrs ρ d t, i.names = none := by
  induction e with
  | lit n => intro d t i hi; rw [List.mem_singleton.mp hi]; rfl
  | reg r => intro d t i hi; rw [List.mem_singleton.mp hi]; rfl
  | bin o a b iha ihb =>
    intro d t i hi
    rcases List.mem_append.mp hi with hi | hi
    · rcases List.mem_append.mp hi with hi | hi
      · exact iha _ _ i hi
      · exact ihb _ _ i hi
    · rw [List.mem_singleton.mp hi]; rfl

/-! ### The words -/

theorem effects_atom (a : Atom) : ∃ w ws, a.words = w :: ws ∧ effectsOfWord w = (a.instr id).names.toList := by
  cases a
  case more x on => rcases Extra.on_cases on with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
      | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
      exact ⟨_, _, rfl, rfl⟩
  all_goals refine ⟨_, _, rfl, ?_⟩ <;>
  simp only [effectsOfWord, List.foldl_cons, List.foldl_nil, beq_iff_eq, String.reduceToList, List.cons.injEq,
    Char.reduceEq, List.cons_ne_nil, List.nil_eq, reduceCtorEq, and_false, false_and, and_true, true_and,
    ↓reduceIte] <;> rfl

theorem lineSites_text (l : KLine) : lineSites l.text = l.names.toList.map fun e => [e] := by
  unfold lineSites
  rw [classifyLine_text]
  cases l with
  | atom a =>
    obtain ⟨w, ws, h1, h2⟩ := effects_atom a
    show (match splitChars (fun ch => !isWordChar ch) (joinWords a.words) with
      | w :: _ => (effectsOfWord w).map fun e => [e]
      | [] => []) = _
    rw [splitChars_words (alnum_atom a), h1]
    show (effectsOfWord w).map _ = _
    rw [h2]
    rfl
  | _ => rfl

/-! ### Positions in a list -/

section list

variable {β : Type} {g : β → Option Effect} {ls xs ys : List β} {x l : β} {n m : Nat}

theorem at_left (h : xs[n]? = some x) : (xs ++ ys)[n]? = some x := by
  obtain ⟨hn, -⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem?_append_left hn]
  exact h

theorem at_right (h : n = xs.length + m) : (xs ++ ys)[n]? = ys[m]? := by
  subst h
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem at_cases (h : (xs ++ ys)[n]? = some x) : xs[n]? = some x ∨ ∃ m, n = xs.length + m ∧ ys[m]? = some x := by
  rcases Nat.lt_or_ge n xs.length with hn | hn
  · rw [List.getElem?_append_left hn] at h
    exact .inl h
  · rw [List.getElem?_append_right hn] at h
    exact .inr ⟨_, (Nat.add_sub_cancel' hn).symm, h⟩

theorem at_cons (h : (l :: xs)[n]? = some x) : l = x ∨ ∃ m, n = m + 1 ∧ xs[m]? = some x := by
  cases n with
  | zero => exact .inl (Option.some.inj h)
  | succ m => exact .inr ⟨m, rfl, h⟩

/-- The sites the lines before line `n` name. -/
def sitesBefore (g : β → Option Effect) (ls : List β) (n : Nat) : Nat :=
  ((ls.take n).flatMap fun l => (g l).toList.map fun e => [e]).length

theorem sitesBefore_succ (h : ls[n]? = some l) : sitesBefore g ls (n + 1) = sitesBefore g ls n + (g l).toList.length
    := by
  rw [sitesBefore, List.take_add_one, h, List.flatMap_append, List.length_append, ← sitesBefore]
  show _ + (((g l).toList.map fun e => [e]) ++ []).length = _
  rw [List.append_nil, List.length_map]

theorem sitesBefore_mono (h : n ≤ m) : sitesBefore g ls n ≤ sitesBefore g ls m := by
  induction m with
  | zero => cases Nat.le_zero.mp h; exact Nat.le_refl _
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · refine Nat.le_trans (ih (Nat.le_of_lt_succ h)) ?_
      rw [sitesBefore, sitesBefore, List.take_add_one, List.flatMap_append, List.length_append]
      exact Nat.le_add_right _ _
    · exact Nat.le_refl _

/-- Two lines with an effect are two sites. -/
theorem sitesBefore_inj {l' : β} (h : ls[n]? = some l) (h' : ls[m]? = some l') (hl : g l ≠ none) (hl' : g l' ≠ none)
    (he : sitesBefore g ls n = sitesBefore g ls m) : n = m := by
  have key : ∀ {n m : Nat} {l : β}, ls[n]? = some l → g l ≠ none → sitesBefore g ls n = sitesBefore g ls m → ¬ n < m
    := by
    intro n m l h hl he hlt
    have h1 := sitesBefore_mono (g := g) (ls := ls) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_eq_add_one, sitesBefore_succ h] at h1
    cases hg : g l with
    | none => exact hl hg
    | some e =>
      rw [hg] at h1
      have : (some e).toList.length = 1 := rfl
      omega
  have h1 := key h hl he
  have h2 := key h' hl' he.symm
  omega

/-- The site of a line with an effect names it. -/
theorem sitesBefore_get {e : Effect} (h : ls[n]? = some l) (hl : g l = some e) :
    (ls.flatMap fun l => (g l).toList.map fun e => [e])[sitesBefore g ls n]? = some [e] := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have h1 : ls = ls.take n ++ ls[n] :: ls.drop (n + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have h2 : (ls.flatMap fun l => (g l).toList.map fun e => [e]) = ((ls.take n).flatMap fun l => (g l).toList.map fun e
    => [e])
      ++ ([[e]] ++ ((ls.drop (n + 1)).flatMap fun l => (g l).toList.map fun e => [e])) := by
    rw [congrArg (fun z => List.flatMap (fun l => (g l).toList.map fun e => [e]) z) h1, List.flatMap_append,
      List.flatMap_cons, hl]
    rfl
  rw [h2]
  exact at_right (m := 0) rfl

/-- Every site is that of a line. -/
theorem sitesBefore_onto : ∀ {ls : List β} {s : Nat},
    s < (ls.flatMap fun l => (g l).toList.map fun e => [e]).length →
      ∃ n l, ls[n]? = some l ∧ g l ≠ none ∧ sitesBefore g ls n = s
  | [], s, h => absurd h (Nat.not_lt_zero s)
  | l :: ls, s, h => by
    have step : ∀ n, sitesBefore g (l :: ls) (n + 1) = (g l).toList.length + sitesBefore g ls n := fun n => by
      rw [sitesBefore, List.take_succ_cons, List.flatMap_cons, List.length_append, List.length_map]
      rfl
    rw [List.flatMap_cons, List.length_append, List.length_map] at h
    rcases Nat.lt_or_ge s (g l).toList.length with h1 | h1
    · refine ⟨0, l, rfl, fun hn => ?_, ?_⟩
      · rw [hn] at h1
        exact Nat.not_lt_zero _ h1
      · cases hg : g l with
        | none => rw [hg] at h1; exact absurd h1 (Nat.not_lt_zero _)
        | some e => rw [hg] at h1; exact (Nat.lt_one_iff.mp h1).symm
    · obtain ⟨n, l', h2, h3, h4⟩ := sitesBefore_onto (ls := ls) (s := s - (g l).toList.length) (by omega)
      exact ⟨n + 1, l', h2, h3, by rw [step, h4]; omega⟩

end list

end Gabbro.Core.Lang.M0a
