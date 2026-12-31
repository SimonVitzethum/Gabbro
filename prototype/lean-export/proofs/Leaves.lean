import Grammar
/-! # What the small functions of the reader give -/
open Gab' Spec Source Grammar

abbrev V := Prog.«parse.values».expression

theorem sign_is (t : Int) (s : Fin 18) (h : IsSign t s) : Prog.«parse.values».sign t = Prog.source.PLUS + s.val := by
  unfold IsSign signs at h
  revert h; revert s
  have : ∀ n : Nat, n < 18 → signs[n]? = some t → Prog.«parse.values».sign t = Prog.source.PLUS + n := by
    intro n hn h
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _
    | 15, _ | 16, _ | 17, _ => cases h; rfl
  exact fun s h => this s.val s.isLt h

theorem sign_some (t : Int) (h : Prog.«parse.values».sign t ≠ Prog.source.EXPRESSION) : ∃ s, IsSign t s := by
  by_cases h' : ∃ s, IsSign t s
  · exact h'
  · refine absurd ?_ h
    have k : ∀ (n : Nat) (hn : n < 18) (c : Int), signs[n]? = some c → t ≠ c := by
      intro n hn c h1 h2; subst h2; exact h' ⟨⟨n, hn⟩, h1⟩
    unfold Prog.«parse.values».sign
    refine body_of (Q := fun x => x = _) ?_
    rw [wp_ite]; refine ⟨fun h => absurd h (k 0 (by decide) _ rfl), fun _ => ?_⟩
    rw [wp_ite]; refine ⟨fun h => absurd h (k 1 (by decide) _ rfl), fun _ => ?_⟩
    rw [wp_ite]; refine ⟨fun h => absurd h (k 2 (by decide) _ rfl), fun _ => ?_⟩
    rw [wp_ite]; refine ⟨fun h => absurd h (k 3 (by decide) _ rfl), fun _ => ?_⟩
    rw [wp_ite]; refine ⟨fun h => absurd h (k 4 (by decide) _ rfl), fun _ => ?_⟩
    rw [wp_ite]; refine ⟨fun h => absurd h (k 5 (by decide) _ rfl), fun _ => ?_⟩
    rw [wp_ite]; refine ⟨fun h => absurd h (k 6 (by decide) _ rfl), fun _ => ?_⟩
    rw [wp_ite]; refine ⟨fun h => absurd h (k 7 (by decide) _ rfl), fun _ => ?_⟩
    rw [wp_ite]; refine ⟨fun h => absurd h (k 8 (by decide) _ rfl), fun _ => ?_⟩
    rw [wp_ite]; refine ⟨fun h => absurd h (k 9 (by decide) _ rfl), fun _ => ?_⟩
    rw [wp_ite]; refine ⟨fun h => absurd h (k 10 (by decide) _ rfl), fun _ => ?_⟩
    rw [wp_ite]; refine ⟨fun h => absurd h (k 11 (by decide) _ rfl), fun _ => ?_⟩
    rw [wp_ite]; refine ⟨fun h => absurd h (k 12 (by decide) _ rfl), fun _ => ?_⟩
    rw [wp_ite]; refine ⟨fun h => absurd h (k 13 (by decide) _ rfl), fun _ => ?_⟩
    rw [wp_ite]; refine ⟨fun h => absurd h (k 14 (by decide) _ rfl), fun _ => ?_⟩
    rw [wp_ite]; refine ⟨fun h => absurd h (k 15 (by decide) _ rfl), fun _ => ?_⟩
    rw [wp_ite]; refine ⟨fun h => absurd h (k 16 (by decide) _ rfl), fun _ => ?_⟩
    rw [wp_ite]; refine ⟨fun h => absurd h (k 17 (by decide) _ rfl), fun _ => ?_⟩
    tidy

theorem no_sign (t : Int) (h : Prog.«parse.values».sign t = Prog.source.EXPRESSION) (s : Fin 18) : ¬ IsSign t s := by
  intro hs
  rw [sign_is t s hs] at h
  have : (Prog.source.PLUS : Int) + 18 ≤ Prog.source.EXPRESSION ∨ Prog.source.EXPRESSION < Prog.source.PLUS :=
    of_decide_eq_true rfl
  have := s.isLt; omega

theorem family_is (s : Fin 18) (h : s.val < 10) : (Prog.«parse.values».family (Prog.source.PLUS + s.val) = 1 ↔ family s = 1) ∧
    ∀ s' : Fin 18, s'.val < 10 → (Prog.«parse.values».family (Prog.source.PLUS + s.val) =
      Prog.«parse.values».family (Prog.source.PLUS + s'.val) ↔ family s = family s') := by
  revert s; decide

section
variable {L : Env} {i : Int} {r : Reading} (h : Stand L i r) (D : Desk)
include h

theorem long_is (k : Int) : Prog.«parse.types».is_long D r k = true ↔ Long D L k := by
  unfold Prog.«parse.types».is_long Long
  refine body_of (Q := fun x => x = true ↔ _) ?_
  rw [local_eq h, wp_ite]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · tidy; exact ⟨fun k => (nomatch k), fun k => absurd k.1 (by omega)⟩
  rw [wp_ite]
  refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · tidy; refine ⟨fun k => (nomatch k), fun ⟨_, a, b, c, _⟩ => ?_⟩
    rcases h2 with h2 | h2 | h2
    · exact absurd a h2
    · exact absurd b h2
    · exact absurd c h2
  · tidy
    rw [not_or, not_or, Decidable.not_not, Decidable.not_not, Decidable.not_not] at h2
    unfold Gab'.dec
    rw [decide_eq_true_iff, Bool.not_eq_true]
    exact ⟨fun ⟨a, b⟩ => ⟨by omega, h2.1, h2.2.1, h2.2.2, a, b⟩, fun ⟨_, _, _, _, a, b⟩ => ⟨a, b⟩⟩

omit h in
theorem name_kind {D : Desk} {k : Int} (h : kind D.t k = Prog.desk.NAME) : k < Prog.desk.TOKENS := by
  refine Int.not_le.1 fun h1 => ?_
  have : kind D.t k = Prog.desk.END := by
    unfold kind Prog.«parse.read».kind; rw [ite_eq_left (.inr h1)]; rfl
  rw [this] at h; exact absurd h (of_decide_eq_true rfl)

/-- What `declared` gives: the declaration that is meant, or `ITEMS`. -/
theorem declared_is (k : Int) : (Prog.«parse.types».declared D r k < Prog.desk.ITEMS ∧
    ∃ j, Means D L k (Prog.«parse.types».declared D r k) j) ∨
    (Prog.«parse.types».declared D r k = Prog.desk.ITEMS ∧ MeansNone D L k) := by
  unfold Prog.«parse.types».declared
  refine body_of (Q := fun x => (x < _ ∧ ∃ j, Means D L k x j) ∨ (x = _ ∧ _)) ?_
  rw [wp_ite]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · tidy; refine .inr ⟨by trivial, fun c j m => ?_⟩
    have : kind D.t k = Prog.desk.NAME := by cases m with | short a => exact a | long a => exact a.2.1
    exact h1.elim (fun h2 => absurd (name_kind this) (by omega)) (fun h2 => h2 this)
  rw [not_or, Decidable.not_not] at h1
  rw [local_eq h]; dsimp only
  by_cases hl : Long D L k
  · rw [(long_is h D k).2 hl, ite_eq_left (c := true = true) rfl]
    rw [wp_ite]
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · tidy; exact .inl ⟨h2.1, _, .long hl h2.1 h2.2⟩
    · tidy; refine .inr ⟨by trivial, fun c j m => ?_⟩
      cases m with
      | short _ a => exact a hl
      | long _ a b => exact h2 ⟨a, b⟩
  · rw [show Prog.«parse.types».is_long D r k = false from Bool.eq_false_iff.2 fun k => hl ((long_is h D _).1 k),
      ite_eq_right Bool.false_ne_true]
    cases hk : known D L k with
    | true =>
      rw [ite_eq_right (c := ¬ true = true) (fun k => k rfl)]
      rw [ite_eq_right (fun k => absurd k.1 (Int.lt_irrefl _))]
      tidy; refine .inr ⟨by trivial, fun c j m => ?_⟩
      cases m with
      | short _ _ a => rw [hk] at a; cases a
      | long a => exact hl a
    | false =>
      rw [ite_eq_left Bool.false_ne_true]
      rw [wp_ite]
      refine ⟨fun h2 => ?_, fun h2 => ?_⟩
      · tidy; exact .inl ⟨h2.1, _, .short h1.2 hl hk h2.1 h2.2⟩
      · tidy; refine .inr ⟨by trivial, fun c j m => ?_⟩
        cases m with
        | short _ _ _ a b => exact h2 ⟨a, b⟩
        | long a => exact hl a

/-- Past a name: one token, or three. -/
theorem name_owes : Owes (Prog.«parse.types».pass_name D r) fun (_ : Unit) r' => kind D.t i = Prog.desk.NAME ∧
    ((Long D L i ∧ Stand L (i + 3) r') ∨ (¬ Long D L i ∧ Stand L (i + 1) r')) := by
  unfold Prog.«parse.types».pass_name
  refine owes_body ?_
  have hl := long_is h D i
  rw [h.place]
  generalize Prog.«parse.types».is_long D r i = b at hl ⊢
  read take_owes h D Prog.desk.NAME with v r1 ⟨-, h2, h1⟩
  cases b with
  | true =>
    rw [ite_eq_left (c := true = true) rfl]
    read step_owes h1 D with v r2 ⟨-, h3⟩
    read step_owes h3 D with v r3 ⟨-, h4⟩
    done; rw [Int.add_assoc, Int.add_assoc] at h4; exact ⟨h2, .inl ⟨hl.1 rfl, h4⟩⟩
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    done; exact ⟨h2, .inr ⟨fun k => (nomatch hl.2 k), h1⟩⟩

theorem name_after {c : Item} {j : Int} (m : Means D L i c j) :
    Owes (Prog.«parse.types».pass_name D r) fun (_ : Unit) r' => Stand L j r' := by
  intro v hv
  obtain ⟨-, h1⟩ := name_owes h D v hv
  rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · cases m with
    | short _ a => exact absurd h1 a
    | long => exact h2
  · cases m with
    | short _ a => exact h2
    | long a => exact absurd a h1

omit h in
theorem Grammar.Means.det {D : Desk} {L : Env} {i : Int} {c c' : Item} {j j' : Int} (m : Means D L i c j) (m' : Means D L i c' j') :
    c = c' ∧ j = j' := by
  cases m with
  | short _ a => cases m' with
    | short => exact ⟨rfl, rfl⟩
    | long b => exact absurd b a
  | long a => cases m' with
    | short _ b => exact absurd a b
    | long => exact ⟨rfl, rfl⟩

/-- What `called` gives: the declaration that is meant where a bracket stands behind it, or `ITEMS`. -/
theorem called_is : (Prog.«parse.values».called D r < Prog.desk.ITEMS ∧
    ∃ j, Called D L i (Prog.«parse.values».called D r) j) ∨
    (Prog.«parse.values».called D r = Prog.desk.ITEMS ∧ CalledNone D L i) := by
  unfold Prog.«parse.values».called
  refine body_of (Q := fun x => (x < _ ∧ ∃ j, Called D L i x j) ∨ (x = _ ∧ _)) ?_
  have hd := declared_is h D i
  have hl := long_is h D i
  rw [h.place]
  generalize Prog.«parse.types».declared D r i = c at hd ⊢
  generalize Prog.«parse.types».is_long D r i = b at hl ⊢
  dsimp only
  rcases hd with ⟨h1, j, m⟩ | ⟨h1, h2⟩
  · rw [ite_eq_right (by omega)]
    have hp : ∀ n : Int, 0 ≤ n → n < Prog.desk.TOKENS → Prog.«parse.read».peek D.t r n = kind D.t (i + n) := by
      intro n _ hn; unfold Prog.«parse.read».peek; rw [ite_eq_right (by omega), h.place]; rfl
    have hj : Prog.«parse.read».peek D.t r (if b then 3 else 1) = kind D.t j := by
      cases b with
      | true => rw [ite_eq_left rfl, hp 3 (by decide) (of_decide_eq_true rfl)]; cases m with
        | short _ a => exact absurd (hl.1 rfl) a
        | long => rfl
      | false => rw [ite_eq_right Bool.false_ne_true, hp 1 (by decide) (of_decide_eq_true rfl)]; cases m with
        | short _ a => rfl
        | long a => exact nomatch hl.2 a
    show Flow.wp (if Prog.«parse.read».peek D.t r (if b then 3 else 1) ≠ _ then _ else _) _ _ _ _
    rw [hj, wp_ite]
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · tidy; refine .inr ⟨by trivial, fun c' j' k => ?_⟩
      obtain ⟨-, rfl⟩ := m.det k.1; exact h3 k.2
    · tidy; exact .inl ⟨h1, j, m, Decidable.not_not.1 h3⟩
  · rw [ite_eq_left h1]; tidy; exact .inr ⟨by trivial, fun c' j' k => h2 _ _ k.1⟩

theorem whole_owes : Owes (Prog.«parse.values».pass_type D r) fun (_ : Unit) r' =>
    Prog.«parse.types».is_whole_number D i = true ∧ Stand L (i + 1) r' := by
  unfold Prog.«parse.values».pass_type
  refine owes_body ?_
  rw [h.place, wp_ite]
  refine ⟨fun _ => by done, fun h1 => ?_⟩
  read step_owes h D with v r1 ⟨-, h2⟩
  done; exact ⟨Decidable.not_not.1 h1, h2⟩
end
