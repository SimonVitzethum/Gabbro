import Lexed
/-!
# A text has one list of tokens
-/
open Spec
namespace Lexer
variable {b : Int → Int} {e : Int}

theorem Run.det {P : Int → Prop} {i j k : Int} (h : Run b e P i j) (g : Run b e P i k) : j = k := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := g
  by_cases h5 : j < k
  · exact absurd (g3 j h1 h5) (h4 (by omega))
  by_cases h6 : k < j
  · exact absurd (h3 k g1 h6) (g4 (by omega))
  omega

theorem Quoted.det {q i j : Int} (h : Quoted b e q i j) : ∀ {k}, Quoted b e q i k → j = k := by
  induction h with
  | stop _ h =>
    intro k g
    cases g with
    | stop => rfl
    | plain _ g => exact absurd h g
    | escaped _ g => exact absurd h g
  | plain _ h _ h' _ ih =>
    intro k g
    cases g with
    | stop _ g => exact absurd g h
    | plain _ _ _ _ g => exact ih g
    | escaped _ _ g => exact absurd g h'
  | escaped _ h h' _ _ ih =>
    intro k g
    cases g with
    | stop _ g => exact absurd g h
    | plain _ _ _ g => exact absurd h' g
    | escaped _ _ _ _ g => exact ih g

theorem Spells.det : ∀ {s t : List Char} {i : Int}, Spells b i s → Spells b i t → s.length = t.length → s = t
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, h => nomatch h
  | _ :: _, [], _, _, _, h => nomatch h
  | c :: s, d :: t, i, ⟨h1, h2⟩, ⟨g1, g2⟩, h => by
    rw [List.length_cons, List.length_cons] at h
    have h3 : c = d := Char.toNat_inj.mp (by show c.toNat = d.toNat; omega)
    have h4 : s = t := Spells.det h2 g2 (by omega)
    rw [h3, h4]

/-- What a sign starts with starts nothing else. -/
def Sign (c : Int) : Prop := ¬ Letter c ∧ ¬ Digit c ∧ ¬ Blank c ∧ c ≠ 34 ∧ c ≠ 39

theorem sign_first {i : Int} {s : List Char} (h : s ∈ signs) (g : Spells b i s) : Sign (b i) := by
  have h1 : ∀ s ∈ signs, ∃ c, s.head? = some c ∧ 33 ≤ c.toNat ∧ c.toNat ≠ 34 ∧ c.toNat ≠ 39 ∧ ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∧
      ¬ (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∧ c.toNat ≠ 95 ∧ ¬ (97 ≤ c.toNat ∧ c.toNat ≤ 122) := by
    intro s hs
    have h2 : ∀ s ∈ signs, (s.head?.any fun c => decide (33 ≤ c.toNat ∧ c.toNat ≠ 34 ∧ c.toNat ≠ 39 ∧ ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∧
      ¬ (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∧ c.toNat ≠ 95 ∧ ¬ (97 ≤ c.toNat ∧ c.toNat ≤ 122))) = true := by decide
    have h3 := h2 s hs
    cases s with
    | nil => cases h3
    | cons c s => exact ⟨c, rfl, of_decide_eq_true h3⟩
  obtain ⟨c, h2, h3⟩ := h1 s h
  cases s with
  | nil => cases h2
  | cons d s =>
    cases h2
    have h4 := g.1
    unfold Sign Letter Digit Blank
    omega

theorem Between.det {i j k : Int} (h : Between b e i j) (g : Between b e i k) : j = k := by
  cases h with
  | blank _ h =>
    cases g with
    | blank => rfl
    | comment _ g => unfold Blank at h; omega
  | comment _ h _ h' =>
    cases g with
    | blank _ g => unfold Blank at g; omega
    | comment _ _ _ g => exact h'.det g

theorem TokAt.between {i j k l : Int} (h : TokAt b e i k j) (g : Between b e i l) : False := by
  have h1 : Blank (b i) ∨ (b i = 47 ∧ b (i + 1) = 47) := by
    cases g with
    | blank _ g => exact .inl g
    | comment _ g g' => exact .inr ⟨g, g'⟩
  cases h with
  | word _ h => unfold Letter Blank at *; omega
  | number _ h => unfold Digit Blank at *; omega
  | string _ h => unfold Blank at *; omega
  | letter _ h => unfold Blank at *; omega
  | sign _ h g _ n => exact h1.elim (sign_first h g).2.2.1 n

theorem TokAt.det {i k j k' j' : Int} (h : TokAt b e i k j) (g : TokAt b e i k' j') : k = k' ∧ j = j' := by
  cases h with
  | word _ h h' =>
    cases g with
    | word _ _ g => cases h'.det g; exact ⟨rfl, rfl⟩
    | number _ g => unfold Letter Digit at *; omega
    | string _ g => unfold Letter at *; omega
    | letter _ g => unfold Letter at *; omega
    | sign _ g g' => exact absurd h (sign_first g g').1
  | number _ h h' =>
    cases g with
    | word _ g => unfold Letter Digit at *; omega
    | number _ _ g => exact ⟨rfl, h'.det g⟩
    | string _ g => unfold Digit at *; omega
    | letter _ g => unfold Digit at *; omega
    | sign _ g g' => exact absurd h (sign_first g g').2.1
  | string _ h h' =>
    cases g with
    | word _ g => unfold Letter at *; omega
    | number _ g => unfold Digit at *; omega
    | string _ _ g => exact ⟨rfl, h'.det g⟩
    | letter _ g => omega
    | sign _ g g' => exact absurd h (sign_first g g').2.2.2.1
  | letter _ h h' =>
    cases g with
    | word _ g => unfold Letter at *; omega
    | number _ g => unfold Digit at *; omega
    | string _ g => omega
    | letter _ _ g => exact ⟨rfl, h'.det g⟩
    | sign _ g g' => exact absurd h (sign_first g g').2.2.2.2
  | sign _ h h' l =>
    cases g with
    | word _ g => exact absurd g (sign_first h h').1
    | number _ g => exact absurd g (sign_first h h').2.1
    | string _ g => exact absurd g (sign_first h h').2.2.2.1
    | letter _ g => exact absurd g (sign_first h h').2.2.2.2
    | sign _ g g' l' =>
      cases h'.det g' (Nat.le_antisymm (l' _ h h') (l _ g g'))
      exact ⟨rfl, rfl⟩

theorem TokAt.starts {i k j : Int} (h : TokAt b e i k j) : i < e := by cases h <;> assumption
theorem Between.starts {i j : Int} (h : Between b e i j) : i < e := by cases h <;> assumption

/-- **A text has one list of tokens.** -/
theorem LexAt.det {a i : Int} {ts : List Tok} (h : LexAt b e a i ts) : ∀ {us}, LexAt b e a i us → ts = us := by
  induction h with
  | stop h =>
    intro us g
    cases g with
    | stop => rfl
    | skip g => have := g.starts; omega
    | tok g => have := g.starts; omega
  | skip h _ ih =>
    intro us g
    cases g with
    | stop g => have := h.starts; omega
    | skip g g' => cases h.det g; exact ih g'
    | tok g => exact (g.between h).elim
  | tok h _ ih =>
    intro us g
    cases g with
    | stop g => have := h.starts; omega
    | skip g => exact (h.between g).elim
    | tok g g' => obtain ⟨h1, h2⟩ := h.det g; subst h1; subst h2; rw [ih g']
end Lexer

#print axioms Lexer.LexAt.det
