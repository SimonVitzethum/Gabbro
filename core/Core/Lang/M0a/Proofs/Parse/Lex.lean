module

public import Core.Lang.M0a.Proofs.Parse.Print
import Mathlib.Tactic.IntervalCases

/-
  The characters of tokens, each with a space behind it, and the lexer, which reads them back.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The decimal digits of a number, the first one not empty. -/
def decimals (n : Nat) : List Nat := if n < 10 then [n] else decimals (n / 10) ++ [n % 10]
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.lt_of_lt_of_le (Nat.succ_pos 9) (Nat.le_of_not_lt ‹_›)) (by omega)

/-- The character of a numeral. -/
def numeral (d : Nat) : Char := Char.ofNat (48 + d)

/-- The characters of a token. -/
def Tok.chars : Tok → List Char
  | .ident x => x
  | .key w => w.toList
  | .int n => (decimals n).map numeral
  | .mark m => m.toList

/-- The characters of tokens. -/
def render (ts : List Tok) : List Char := ts.flatMap fun t => t.chars ++ [' ']

/-- The character begins a mark and nothing else. -/
def isMark (c : Char) : Bool :=
  !(c == ' ' || c == '\n' || c == '\t' || c == '\r') && !isLetter c && !isNum c && decide (c.toNat < 128)

/-- The lexer reads the token back. -/
def Tok.Good : Tok → Prop
  | .ident x => NameOk x
  | .key w => ∃ c r, w.toList = c :: r ∧ isLetter c = true ∧ r.all isNamePart = true ∧ reserved.contains w = true
  | .int n => n < wordBound
  | .mark m => (∃ c, m = String.ofList [c] ∧ isMark c = true ∧ marks1.contains c = true ∧ marks2.contains
      (c, ' ') = false) ∨
      ∃ c d, m = String.ofList [c, d] ∧ isMark c = true ∧ (d == '/') = false ∧ d.toNat < 128 ∧ marks2.contains
          (c, d) = true

theorem numeral_read {d : Nat} (h : d < 10) : isNum (numeral d) = true ∧ isLetter (numeral d) = false ∧
    (numeral d).toNat - 48 = d ∧ (numeral d).toNat < 128 := by
  interval_cases d <;> exact ⟨rfl, rfl, rfl, Nat.le_of_ble_eq_true rfl⟩

theorem decimals_lt (n : Nat) : ∀ d ∈ decimals n, d < 10 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro d hd
    rw [decimals] at hd
    split at hd
    · rw [List.mem_singleton.mp hd]; assumption
    · rename_i h
      rcases List.mem_append.mp hd with hd | hd
      · exact ih _ (Nat.div_lt_self (by omega) (by omega)) d hd
      · rw [List.mem_singleton.mp hd]; exact Nat.mod_lt _ (Nat.succ_pos 9)

theorem decimals_value (n : Nat) : (decimals n).foldl (fun a d => 10 * a + d) 0 = n ∧ decimals n ≠ [] := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [decimals]
    split
    · exact ⟨by rw [List.foldl_cons, List.foldl_nil]; omega, nofun⟩
    · rename_i h
      refine ⟨?_, fun h => nomatch (List.append_eq_nil_iff.mp h).2⟩
      rw [List.foldl_append, (ih _ (Nat.div_lt_self (by omega) (by omega))).1]
      exact Nat.div_add_mod n 10

theorem readInt_digits (R : List Char) : ∀ (ds : List Nat) (v : Nat), (∀ d ∈ ds, d < 10) →
    readInt v (ds.map numeral ++ ' ' :: R) = (ds.foldl (fun a d => 10 * a + d) v, ' ' :: R) := by
  intro ds
  induction ds with
  | nil =>
    intro v _
    cases R <;> rfl
  | cons d ds ih =>
    intro v hd
    obtain ⟨h1, _, h2, _⟩ := numeral_read (hd d List.mem_cons_self)
    have h3 := ih (10 * v + d) fun e h => hd e (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.cons_append]
    cases hc : ds.map numeral ++ ' ' :: R with
    | nil => exact absurd hc (by cases ds <;> exact nofun)
    | cons c r =>
      rw [readInt, if_pos h1, h2, ← hc, h3]
      rfl

theorem take_word {r : List Char} (R : List Char) (h : r.all isNamePart = true) :
    (r ++ ' ' :: R).takeWhile isNamePart = r ∧ (r ++ ' ' :: R).dropWhile isNamePart = ' ' :: R := by
  induction r with
  | nil => exact ⟨rfl, rfl⟩
  | cons c r ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := ih h.2
    rw [List.cons_append, List.takeWhile_cons, List.dropWhile_cons, if_pos h.1, if_pos h.1, h1, h2]
    exact ⟨rfl, rfl⟩

theorem letter_plain {c : Char} (h : isLetter c = true) :
    (c == ' ' || c == '\n' || c == '\t' || c == '\r') = false ∧ (c == '/') = false := by
  have h1 : ∀ d, isLetter d = false → (c == d) = false := fun d hd => beq_eq_false_iff_ne.mpr fun e => by
    rw [e, hd] at h
    cases h
  rw [h1 ' ' rfl, h1 '\n' rfl, h1 '\t' rfl, h1 '\r' rfl, h1 '/' rfl]
  exact ⟨rfl, rfl⟩

theorem num_plain {c : Char} (h : isNum c = true) :
    (c == ' ' || c == '\n' || c == '\t' || c == '\r') = false ∧ (c == '/') = false := by
  have h1 : ∀ d, isNum d = false → (c == d) = false := fun d hd => beq_eq_false_iff_ne.mpr fun e => by
    rw [e, hd] at h
    cases h
  rw [h1 ' ' rfl, h1 '\n' rfl, h1 '\t' rfl, h1 '\r' rfl, h1 '/' rfl]
  exact ⟨rfl, rfl⟩

theorem lex_word {c : Char} {r : List Char} (R : List Char) (h1 : isLetter c = true) (h2 : r.all isNamePart = true)
    (f : Nat) : lexFrom (f + 2) (c :: r ++ ' ' :: R) = (lexFrom f R >>= fun ts => pure (wordTok (c :: r) :: ts)) := by
  obtain ⟨h3, h4⟩ := letter_plain h1
  obtain ⟨h5, h6⟩ := take_word R h2
  rw [List.cons_append, lexFrom.eq_def]
  dsimp only
  rw [h3, h4, Bool.false_and, if_neg nofun, if_neg nofun, if_pos h1, h5, h6]
  rfl

/-- A token with its space is read as the token. -/
theorem lex_tok {t : Tok} (h : t.Good) (R : List Char) (f : Nat) :
    lexFrom (f + 2) (t.chars ++ ' ' :: R) = (lexFrom f R >>= fun ts => pure (t :: ts)) := by
  cases t with
  | ident x =>
    obtain ⟨c, r, rfl, h1, h2, h3⟩ := h
    show lexFrom (f + 2) (c :: r ++ ' ' :: R) = _
    rw [lex_word R h1 h2, wordTok, h3]
    rfl
  | key w =>
    obtain ⟨c, r, h0, h1, h2, h3⟩ := h
    show lexFrom (f + 2) (w.toList ++ ' ' :: R) = _
    rw [h0, lex_word R h1 h2, wordTok, ← h0, String.ofList_toList, h3]
    rfl
  | int n =>
    obtain ⟨h1, h2⟩ := decimals_value n
    have h3 := decimals_lt n
    show lexFrom (f + 2) ((decimals n).map numeral ++ ' ' :: R) = _
    cases hd : decimals n with
    | nil => exact absurd hd h2
    | cons d ds =>
      rw [hd] at h1 h3
      obtain ⟨g1, g2, g3, _⟩ := numeral_read (h3 d List.mem_cons_self)
      obtain ⟨g4, g5⟩ := num_plain g1
      have h4 : (d :: ds).foldl (fun a d => 10 * a + d) 0 = ds.foldl (fun a d => 10 * a + d) d := by
        rw [List.foldl_cons, Nat.mul_zero, Nat.zero_add]
      rw [h4] at h1
      rw [List.map_cons, List.cons_append, lexFrom.eq_def]
      dsimp only
      rw [g4, g5, Bool.false_and, if_neg nofun, if_neg nofun, if_neg (by rw [g2]; exact nofun), if_pos g1, g3,
        readInt_digits R ds d fun e he => h3 e (List.mem_cons_of_mem _ he), h1]
      have h5 : need (decide (n < wordBound)) .overflowPossible = .ok () := by
        rw [decide_eq_true (show n < wordBound from h)]; rfl
      dsimp only
      rw [h5]
      rfl
  | mark m =>
    rcases h with ⟨c, rfl, h1, h2, h3⟩ | ⟨c, d, rfl, h1, h2, _, h3⟩
    · rw [isMark, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
        Bool.not_eq_true'] at h1
      obtain ⟨⟨⟨g1, g2⟩, g3⟩, _⟩ := h1
      show lexFrom (f + 2) ((String.ofList [c]).toList ++ ' ' :: R) = _
      rw [String.toList_ofList, List.cons_append, List.nil_append, lexFrom.eq_def]
      dsimp only
      have g4 : (c == '/' && (' ' :: R).head? == some '/') = false := by
        rw [show ((' ' :: R).head? == some '/') = false from rfl, Bool.and_false]
      rw [g1, g4, g2, g3, h2, h3]
      rfl
    · rw [isMark, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
        Bool.not_eq_true'] at h1
      obtain ⟨⟨⟨g1, g2⟩, g3⟩, _⟩ := h1
      show lexFrom (f + 2) ((String.ofList [c, d]).toList ++ ' ' :: R) = _
      rw [String.toList_ofList, List.cons_append, List.cons_append, List.nil_append, lexFrom.eq_def]
      dsimp only
      have g4 : (c == '/' && (d :: ' ' :: R).head? == some '/') = false := by
        rw [show ((d :: ' ' :: R).head? == some '/') = (d == '/') from rfl, h2, Bool.and_false]
      rw [g1, g4, g2, g3, h3]
      rfl

theorem chars_pos {t : Tok} (h : t.Good) : 1 ≤ t.chars.length := by
  cases t with
  | ident x => obtain ⟨c, r, rfl, _⟩ := h; exact Nat.succ_le_succ (Nat.zero_le _)
  | key w =>
    obtain ⟨c, r, h, _⟩ := h
    show 1 ≤ w.toList.length
    rw [h]; exact Nat.succ_le_succ (Nat.zero_le _)
  | int n =>
    show 1 ≤ ((decimals n).map numeral).length
    rw [List.length_map]
    exact List.length_pos_iff.mpr (decimals_value n).2
  | mark m =>
    show 1 ≤ m.toList.length
    rcases h with ⟨c, rfl, _⟩ | ⟨c, d, rfl, _⟩ <;> (rw [String.toList_ofList]; exact Nat.succ_le_succ (Nat.zero_le _))

theorem lexFrom_render : ∀ (ts : List Tok), (∀ t ∈ ts, t.Good) → ∀ f, (render ts).length ≤ f →
    lexFrom f (render ts) = .ok ts := by
  intro ts
  induction ts with
  | nil => intro _ f _; cases f <;> rfl
  | cons t ts ih =>
    intro h f hf
    have h1 : render (t :: ts) = t.chars ++ ' ' :: render ts := by
      rw [render, List.flatMap_cons, List.append_assoc]; rfl
    have h2 := chars_pos (h t List.mem_cons_self)
    rw [h1, List.length_append, List.length_cons] at hf
    obtain ⟨f, rfl⟩ : ∃ m, f = m + 2 := ⟨f - 2, by omega⟩
    rw [h1, lex_tok (h t List.mem_cons_self), ih (fun t h' => h t (List.mem_cons_of_mem _ h')) f (by omega)]
    rfl

theorem letter_ascii {c : Char} (h : isLetter c = true) : c.toNat < 128 := by
  have key : ∀ d : Char, d.toNat < 128 → c ≤ d → c.toNat < 128 := fun d h1 h2 =>
    Nat.lt_of_le_of_lt (UInt32.le_iff_toNat_le.mp h2) h1
  rw [isLetter, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · exact key 'z' (Nat.le_of_ble_eq_true rfl) (decide_eq_true_iff.mp h)
  · exact key 'Z' (Nat.le_of_ble_eq_true rfl) (decide_eq_true_iff.mp h)

theorem part_ascii {c : Char} (h : isNamePart c = true) : c.toNat < 128 := by
  rw [isNamePart, Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact letter_ascii h
  · rw [isNum, Bool.and_eq_true] at h
    exact Nat.lt_of_le_of_lt (UInt32.le_iff_toNat_le.mp (decide_eq_true_iff.mp h.2 : c ≤ '9'))
        (Nat.le_of_ble_eq_true rfl)
  · rw [beq_iff_eq.mp h]
    exact Nat.le_of_ble_eq_true rfl

theorem chars_ascii {t : Tok} (h : t.Good) : ∀ c ∈ t.chars, c.toNat < 128 := by
  have word : ∀ {c : Char} {r : List Char}, isLetter c = true → r.all isNamePart = true → ∀ d ∈ c :: r,
      d.toNat < 128 := by
    intro c r h1 h2 d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact letter_ascii h1
    · exact part_ascii (List.all_eq_true.mp h2 d hd)
  intro c hc
  cases t with
  | ident x => obtain ⟨_, _, rfl, h1, h2, _⟩ := h; exact word h1 h2 c hc
  | key w =>
    obtain ⟨_, _, h0, h1, h2, _⟩ := h
    have hc : c ∈ w.toList := hc
    rw [h0] at hc
    exact word h1 h2 c hc
  | int n =>
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact (numeral_read (decimals_lt n d hd)).2.2.2
  | mark m =>
    have hc : c ∈ m.toList := hc
    rcases h with ⟨a, rfl, h1, _⟩ | ⟨a, b, rfl, h1, _, h2, _⟩
    · rw [String.toList_ofList] at hc
      rw [List.mem_singleton.mp hc]
      rw [isMark, Bool.and_eq_true] at h1
      exact decide_eq_true_iff.mp h1.2
    · rw [String.toList_ofList] at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [isMark, Bool.and_eq_true] at h1
        exact decide_eq_true_iff.mp h1.2
      · rw [List.mem_singleton.mp hc]; exact h2

/-- The lexer reads the characters of tokens back. -/
theorem lex_render {ts : List Tok} (h : ∀ t ∈ ts, t.Good) : lex (render ts) = .ok ts := by
  have h1 : ((render ts).all fun c => decide (c.toNat < 128)) = true := by
    refine List.all_eq_true.mpr fun c hc => decide_eq_true ?_
    obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp hc
    rcases List.mem_append.mp hc with hc | hc
    · exact chars_ascii (h t ht) c hc
    · rw [List.mem_singleton.mp hc]
      exact Nat.le_of_ble_eq_true rfl
  rw [lex, h1]
  exact lexFrom_render ts h _ (Nat.le_refl _)

end Gabbro.Core.Lang.M0a
