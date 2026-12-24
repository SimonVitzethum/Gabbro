module

public import Core.Lang.M0a.Proofs.Decls.Program
public import Core.Lang.M0a.Proofs.Place.Code
public import Core.Lang.M0a.Proofs.Run.Carries
public import Core.Trusted.Runs.Forms

/-
  The sites of a core text: every instruction with an effect stands at one address, the address of its line, and is the
  site of that line; what the other instructions do has no effect. Both machines read these facts.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The effect an instruction of the stage names. -/
def Instr.names : Instr → Option Effect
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

/-- The instruction lines among `ls` with their numbers, the first line being line `j`. -/
def tagged (ρ : Nat → Reg) : List KLine → Nat → List (Instr × Nat)
  | [], _ => []
  | .atom a :: ls, j => (a.instr ρ, j) :: tagged ρ ls (j + 1)
  | _ :: ls, j => tagged ρ ls (j + 1)

variable {ρ : Nat → Reg}

theorem tagged_append : ∀ (xs ys : List KLine) (j : Nat), tagged ρ (xs ++ ys) j = tagged ρ xs j ++ tagged ρ ys
    (j + xs.length)
  | [], _, _ => rfl
  | x :: xs, ys, j => by
    have h := tagged_append xs ys (j + 1)
    rw [show j + 1 + xs.length = j + (x :: xs).length by rw [List.length_cons]; omega] at h
    cases x with
    | atom a => exact congrArg _ h
    | _ => exact h

theorem tagged_mem : ∀ {ls : List KLine} {j : Nat} {x : Instr × Nat}, x ∈ tagged ρ ls j →
    ∃ m a, x.2 = j + m ∧ ls[m]? = some (.atom a) ∧ x.1 = a.instr ρ
  | [], _, _, h => by cases h
  | l :: ls, j, x, h => by
    have on : x ∈ tagged ρ ls (j + 1) → ∃ m a, x.2 = j + m ∧ (l :: ls)[m]? = some (.atom a) ∧ x.1 = a.instr ρ :=
      fun h =>
      let ⟨m, a, h1, h2, h3⟩ := tagged_mem h
      ⟨m + 1, a, by omega, h2, h3⟩
    cases l with
    | atom a =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨0, a, rfl, rfl, rfl⟩
      · exact on h
    | _ => exact on h

theorem tagged_get : ∀ {ls : List KLine} {j m : Nat} {a : Atom}, ls[m]? = some (.atom a) →
    (a.instr ρ, j + m) ∈ tagged ρ ls j
  | [], _, _, _, h => by cases h
  | l :: ls, j, 0, a, h => by
    cases h
    exact List.mem_cons_self
  | l :: ls, j, m + 1, a, h => by
    have h' := tagged_get (j := j + 1) (ls := ls) (m := m) h
    rw [show j + 1 + m = j + (m + 1) by omega] at h'
    cases l with
    | atom b => exact List.mem_cons_of_mem _ h'
    | _ => exact h'

theorem tagged_sorted : ∀ (ls : List KLine) (j : Nat), (tagged ρ ls j).Pairwise fun x y => x.2 < y.2
  | [], _ => .nil
  | l :: ls, j => by
    have h := tagged_sorted ls (j + 1)
    cases l with
    | atom a => exact .cons (fun y hy => let ⟨m, _, h1, _⟩ := tagged_mem hy; (by show j < y.2; omega)) h
    | _ => exact h

theorem lines_len (k : KCode) : k.lines.length = k.len := by
  rw [← length_forms, KCode.forms, List.length_map]

/-- The instructions of a tree with a line are those of its instruction lines. -/
theorem instrs_tagged (t : Reg) (k : KCode) : ∀ j a,
    (k.instrs ρ t j a).filterMap (fun x => x.2.map fun n => (x.1, n)) = tagged ρ k.lines j := by
  have bare : ∀ is : List Instr,
    (is.map fun i => (i, (none : Option Nat))).filterMap (fun x => x.2.map fun n => (x.1, n)) = [] :=
    fun is => List.filterMap_eq_nil_iff.mpr fun x hx => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      rfl
  have cons : ∀ (i : Instr) (xs : List (Instr × Option Nat)),
      ((i, none) :: xs).filterMap (fun x => x.2.map fun n => (x.1, n)) = xs.filterMap (fun x => x.2.map fun n =>
        (x.1, n)) :=
    fun _ _ => rfl
  induction k with
  | done => exact fun _ _ => rfl
  | set r e k ih =>
    intro j a
    rw [KCode.instrs, List.filterMap_append, ih, bare]
    rfl
  | atom s k ih =>
    intro j a
    rw [KCode.instrs, List.filterMap_cons, ih]
    rfl
  | cond r b k ihb ih | loop r b k ihb ih =>
    intro j a
    rw [KCode.instrs, List.cons_append, List.cons_append, cons, cons, List.filterMap_append, cons, ihb, ih, KCode.lines,
      List.cons_append]
    show _ = tagged ρ (b.lines ++ .endL :: k.lines) (j + 1)
    rw [tagged_append, lines_len, show j + b.len + 2 = j + 1 + b.len + 1 by omega]
    rfl
  | alt r b e k ihb ihe ih =>
    intro j a
    rw [KCode.instrs, List.append_assoc, List.cons_append, List.cons_append, cons, cons, List.filterMap_append,
      List.cons_append, cons, List.filterMap_append, cons, ihb, ihe, ih, KCode.lines, List.cons_append]
    show _ = tagged ρ (b.lines ++ .elseL :: (e.lines ++ .endL :: k.lines)) (j + 1)
    rw [tagged_append, lines_len]
    show _ = _ ++ tagged ρ (e.lines ++ .endL :: k.lines) (j + 1 + b.len + 1)
    rw [tagged_append, lines_len, show j + b.len + 2 = j + 1 + b.len + 1 by omega,
      show j + b.len + e.len + 3 = j + 1 + b.len + 1 + e.len + 1 by omega]
    rfl

theorem silent_expr (e : KExpr) : ∀ d t, ∀ i ∈ e.instrs ρ d t, Silent i := by
  induction e with
  | lit n => intro d t i hi; rw [List.mem_singleton.mp hi]; exact trivial
  | reg r => intro d t i hi; rw [List.mem_singleton.mp hi]; exact trivial
  | bin o a b iha ihb =>
    intro d t i hi
    rcases List.mem_append.mp hi with hi | hi
    · rcases List.mem_append.mp hi with hi | hi
      · exact iha _ _ i hi
      · exact ihb _ _ i hi
    · rw [List.mem_singleton.mp hi]
      exact trivial

/-- An instruction without a line computes. -/
theorem instrs_silent (t : Reg) (k : KCode) : ∀ j a, ∀ x ∈ k.instrs ρ t j a, x.2 = none → Silent x.1 := by
  have two : ∀ {x y : Instr × Option Nat} {xs : List (Instr × Option Nat)}, Silent y.1 →
    (x ∈ xs → x.2 = none → Silent x.1) →
      x ∈ y :: xs → x.2 = none → Silent x.1 := fun h h' hx => (List.mem_cons.mp hx).elim (fun h1 _ => h1 ▸ h) h'
  have app : ∀ {x : Instr × Option Nat} {xs ys : List (Instr × Option Nat)}, (x ∈ xs → x.2 = none → Silent x.1) →
      (x ∈ ys → x.2 = none → Silent x.1) → x ∈ xs ++ ys → x.2 = none → Silent x.1 :=
    fun h h' hx => (List.mem_append.mp hx).elim h h'
  induction k with
  | done => intro _ _ _ h; cases h
  | set r e k ih =>
    exact fun j a x => app (fun hx _ => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact silent_expr e _ _ i hi) (ih _ _ x)
  | atom s k ih =>
    intro j a x hx hn
    rcases List.mem_cons.mp hx with rfl | hx
    · cases hn
    · exact ih _ _ x hx hn
  | cond r b k ihb ih | loop r b k ihb ih =>
    intro j a x
    rw [KCode.instrs, List.cons_append, List.cons_append]
    exact two trivial (two trivial (app (ihb _ _ x) (two trivial (ih _ _ x))))
  | alt r b e k ihb ihe ih =>
    intro j a x
    rw [KCode.instrs, List.append_assoc, List.cons_append, List.cons_append, List.cons_append]
    exact two trivial (two trivial (app (ihb _ _ x) (two trivial (app (ihe _ _ x) (two trivial (ih _ _ x))))))

theorem names_silent {i : Instr} (h : Silent i) : Instr.names i = none := by
  cases i <;> first | rfl | exact h.elim

/-- The sites of a line of a tree: the effect of its instruction. -/
theorem lineSites_form (l : KLine) : lineSites l.text = match l with
    | .atom a => ((Instr.names (a.instr ρ)).map fun e => [e]).toList
    | _ => [] := by
  rw [lineSites, classifyLine_text]
  cases l with
  | atom a =>
    show (match splitChars (fun ch => !isWordChar ch) (joinWords a.words) with
      | w :: _ => (effectsOfWord w).map fun e => [e]
      | [] => []) = _
    rw [splitChars_words (alnum_atom a)]
    cases a
    case more x on => rcases Extra.on_cases on with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
      | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
        rfl
    all_goals rfl
  | _ => rfl

section count

variable {α β : Type} {f : α → List β}

/-- The place of a line's sites among all of them. -/
theorem count_get : ∀ {ls : List α} {m : Nat} {l : α} {e : β}, ls[m]? = some l → f l = [e] →
    (ls.flatMap f)[((ls.take m).flatMap f).length]? = some e
  | [], _, _, _, h, _ => by cases h
  | l :: ls, 0, _, e, h, he => by
    cases h
    rw [List.flatMap_cons, he]
    rfl
  | l :: ls, m + 1, _, e, h, he => by
    have := count_get (ls := ls) (m := m) h he
    rw [List.take_succ_cons, List.flatMap_cons, List.flatMap_cons, List.length_append,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact this

theorem count_lt {ls : List α} {m n : Nat} {l : α} {e : β} (h : ls[m]? = some l) (he : f l = [e]) (hn : m < n) :
    ((ls.take m).flatMap f).length < ((ls.take n).flatMap f).length := by
  have h1 : (ls.take n)[m]? = some l := by rw [List.getElem?_take, if_pos hn]; exact h
  have h2 := (List.getElem?_eq_some_iff.mp (count_get h1 he)).1
  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hn)] at h2
  exact h2

/-- Every site is the first of a line, where a line has at most one. -/
theorem count_all (h1 : ∀ l, (f l).length ≤ 1) : ∀ {ls : List α} {s : Nat}, s < (ls.flatMap f).length →
    ∃ m l e, ls[m]? = some l ∧ f l = [e] ∧ ((ls.take m).flatMap f).length = s
  | [], _, h => by cases h
  | l :: ls, s, h => by
    rw [List.flatMap_cons, List.length_append] at h
    have on : ∀ {n}, (f l).length = n → n ≤ s → ∃ m l' e, (l :: ls)[m]? = some l' ∧ f l' = [e] ∧
        (((l :: ls).take m).flatMap f).length = s := fun {n} hn hs => by
      obtain ⟨m, l', e, h2, h3, h4⟩ := count_all h1 (ls := ls) (s := s - n) (by omega)
      refine ⟨m + 1, l', e, h2, h3, ?_⟩
      rw [List.take_succ_cons, List.flatMap_cons, List.length_append, h4, hn]
      omega
    cases hf : f l with
    | nil => exact on (by rw [hf]; rfl) (Nat.zero_le _)
    | cons e es =>
      have h5 := h1 l
      rw [hf, List.length_cons] at h5
      have h6 : es = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst h6
      cases s with
      | zero => exact ⟨0, l, e, rfl, hf, rfl⟩
      | succ s => exact on (n := 1) (by rw [hf]; rfl) (by omega)

end count

end Gabbro.Core.Lang.M0a
