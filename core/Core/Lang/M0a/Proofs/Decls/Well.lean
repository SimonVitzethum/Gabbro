module

public import Core.Lang.M0a.Proofs.Decls.Entries
public import Core.Lang.M0a.Instr

/-
  The declarations of a core text are well formed.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- A line whose first word begins with an ASCII letter other than `d` is no mistyped declaration. -/
theorem declareLine_false {line w : List Char} {c : Char} {ws : List (List Char)} (h : wordsOf line = (c :: w) :: ws)
    (h1 : c.isAlpha = true) (h2 : (c.toLower == 'd') = false) : declareLine line = false := by
  have h3 : decide (127 < c.toNat) = false := by
    refine decide_eq_false fun h => ?_
    have h5 : c.isAlphanum = true := by simp only [Char.isAlphanum, h1, Bool.true_or]
    have := (toNat_alnum h5).2
    omega
  have h4 : ('d' == c.toLower) = false := by rw [beq_eq_false_iff_ne] at h2 ⊢; exact fun h => h2 h.symm
  simp only [declareLine, h, List.filter_cons, h1, ↓reduceIte, List.map_cons, String.reduceToList, List.isPrefixOf, h4,
    Bool.false_and, List.take_succ_cons, List.zip_cons_cons, List.all_cons, h3, h2, Bool.or_self, Bool.and_false]

theorem declareLine_text (l : KLine) : declareLine l.text = false := by
  cases l with
  | set r e =>
    refine declareLine_false (c := 'r') (w := decimal r) (ws := splitChars isSepChar ('=' :: ' ' :: e.text)) ?_ rfl rfl
    refine splitChars_word (sep := isSepChar) (w := regName r) _ (List.cons_ne_nil _ _) (fun c hc => ?_) rfl
    rw [not_isSepChar (isAlphanum_regName r c hc)]
    exact Bool.false_ne_true
  | atom a =>
    have h := wordsOf_words (alnum_atom a)
    cases a
    case more x hx => cases x <;> exact declareLine_false h rfl rfl
    all_goals exact declareLine_false h rfl rfl
  | ifL r =>
    refine declareLine_false (c := 'i') (w := ['f']) (ws := splitChars isSepChar (regName r ++ [' ', '{'])) ?_ rfl rfl
    refine splitChars_word (sep := isSepChar) (w := ['i', 'f']) _ (List.cons_ne_nil _ _) (fun c hc => ?_) rfl
    rw [not_isSepChar ((Alnum.lit (w := ['i', 'f']) rfl).2 c hc)]
    exact Bool.false_ne_true
  | whileL r =>
    refine declareLine_false (c := 'w') (w := ['h', 'i', 'l', 'e'])
      (ws := splitChars isSepChar (regName r ++ [' ', '{'])) ?_ rfl rfl
    refine splitChars_word (sep := isSepChar) (w := ['w', 'h', 'i', 'l', 'e']) _ (List.cons_ne_nil _ _)
      (fun c hc => ?_) rfl
    rw [not_isSepChar ((Alnum.lit (w := ['w', 'h', 'i', 'l', 'e']) rfl).2 c hc)]
    exact Bool.false_ne_true
  | elseL => rfl
  | endL => rfl

theorem rowsNamed_ok {i : Nat} (h : i ∈ rowsNamed) : i < 64 ∧ i % 32 ≠ 4 ∧ i % 32 ≠ 6 ∧ i % 32 ≠ 16 ∧
    i % 32 ∈ rowKinds ∧ (i / 32 = 0 ∨ i = 56) := by
  simp only [rowsNamed, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [rowKinds, List.mem_cons, Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, Nat.reduceEqDiff, OfNat.ofNat_ne_zero,
    ne_eq, not_false_eq_true, true_or, or_true, false_or, and_self]

section decls

variable {limit parties : Nat} {links questions es : List Nat} {b : Bool × Option Nat}

theorem headerWith_ne : headerWith limit parties links questions es b ≠ [] := by
  rw [headerWith, headerLines_eq]
  exact List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) _

theorem shape_decls {k : KCode} {d : DeclLine}
    (h : some d ∈ declsOf (coreText (headerWith limit parties links questions es b) k)) :
    HeadShape limit parties links questions es d := by
  rw [declsOf_core headerWith_ne] at h
  obtain ⟨l, hl, he⟩ := List.mem_map.mp h
  cases he
  exact shape_with hl

theorem mem_decls {k : KCode} {l : HLine} (h : l ∈ headerWith limit parties links questions es b) :
    some l.toDecl ∈ declsOf (coreText (headerWith limit parties links questions es b) k) := by
  rw [declsOf_core headerWith_ne]
  exact List.mem_map.mpr ⟨l, h, rfl⟩

theorem declLines_core (k : KCode) : declLines (coreText (headerWith limit parties links questions es b) k) =
    (headerWith limit parties links questions es b).map HLine.toDecl := by
  rw [declLines, declsOf_core headerWith_ne]
  generalize headerWith limit parties links questions es b = h
  induction h with
  | nil => rfl
  | cons l h ih => rw [List.map_cons, List.filterMap_cons, ih, List.map_cons]; rfl

/-- What a header says of the end of the entry, and nothing else. -/
theorem end_decls {k : KCode} {d : DeclLine}
    (h : some d ∈ declsOf (coreText (headerWith limit parties links questions es b) k)) :
    (∀ c, d = .terminates c → b.1 = true) ∧ ∀ c n, d = .expected c n → b.2 = some n := by
  rw [declsOf_core headerWith_ne] at h
  obtain ⟨l, hl, he⟩ := List.mem_map.mp h
  obtain rfl := Option.some.inj he
  rcases List.mem_append.mp hl with hl | hl
  · exact ⟨fun c h => absurd h ((front_ends hl).1 c), fun c n h => absurd h ((front_ends hl).2 c n)⟩
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨_, _, _, hl⟩ := mem_crewLines hl
    constructor <;> intros <;> rcases hl with rfl | rfl | rfl | hl <;> simp_all only [HLine.toDecl, reduceCtorEq]
  · rcases mem_boundLines hl with ⟨h1, h2⟩ | ⟨n, h1, h2⟩ <;> rw [h1]
    · exact ⟨fun _ _ => h2, fun _ _ h => (nomatch h)⟩
    · exact ⟨fun _ h => (nomatch h), fun _ _ h => by cases h; exact h2⟩

theorem most_decls {k : KCode} (c n : Nat)
    (h : some (DeclLine.expected c n) ∈ declsOf (coreText (headerWith limit parties links questions es b) k)) :
    b.2 = some n := (end_decls h).2 c n rfl

/-- A text whose declarations are those of a header is well declared. -/
theorem declsWellFormed_of (hf : HeadFits limit parties links questions es b) {text : String}
    (cls : ∀ {d}, some d ∈ declsOf text → HeadShape limit parties links questions es d)
    (hsome : ∀ d ∈ declsOf text, d.isSome = true)
    (hmost : ∀ c n, some (DeclLine.expected c n) ∈ declsOf text → b.2 = some n)
    (hout : ∀ p, 1 ≤ p ∧ p ≤ parties → some (DeclLine.outside p 0) ∈ declsOf text)
    (hsends : some (DeclLine.sends 0 ((List.range links.length).map (· + 1))) ∈ declsOf text)
    (hasks : some (DeclLine.asks 0 questions) ∈ declsOf text)
    (hcrew : ∀ c, parties < c → c ≤ parties + es.length →
      some (DeclLine.sends c ((List.range links.length).map (· + 1))) ∈ declsOf text ∧
        some (DeclLine.asks c questions) ∈ declsOf text)
    (hentry : ∀ e ∈ es, ((splitCharsAll (· == '\n') (stripText 0 text.toList)).takeWhile headerLine).length ≤ e ∧
      e < (splitCharsAll (· == '\n') (stripText 0 text.toList)).length)
    (hkeys : ((declLines text).filterMap DeclLine.key).Nodup)
    (hafter : ∀ line ∈ (splitChars (· == '\n') (stripText 0 text.toList)).dropWhile headerLine,
      declareLine line = false ∨ isAssignHead line = true) :
    DeclsWellFormed text := by
  have row : ∀ {i}, some (DeclLine.row i) ∈ declsOf text →
      i < 2 ^ 64 ∧ i % 32 ∈ rowKinds ∧ i % 32 ≠ 4 ∧ i % 32 ≠ 6 ∧ i % 32 ≠ 16 ∧
        (i % 32 = 0 ∨ i / 32 = 0 ∨ i = 56) := by
    intro i h
    rcases (cls h : i ∈ rowsNamed ∨ _) with h | ⟨p, h1, h2, rfl⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rowsNamed_ok h
      exact ⟨by omega, h5, h2, h3, h4, .inr h6⟩
    · rw [Nat.mul_mod_right]
      exact ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 32 h2) hf.parties_lt, List.mem_cons_self, by omega, by omega, by
          omega, .inl rfl⟩
  have hp := hf.parties_lt
  have z : ∀ {d : Nat}, d = 0 → d < 2 ^ 64 := by intro d h; omega
  have le : ∀ {d : Nat}, d ≤ parties → d < 2 ^ 64 :=
    fun h => Nat.lt_of_le_of_lt (h.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 31))) hp
  have lc : ∀ {c : Nat}, (c = 0 ∨ parties < c ∧ c ≤ parties + es.length) → c < 2 ^ 64 := by
    intro c h
    have := hf.crew_lt
    omega
  have ll : ∀ {d : Nat}, d ≤ links.length → d < 2 ^ 64 := by
    intro d h
    have := hf.links_lt
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact fun _ h => (cls h).elim
    | exact fun _ _ h => (cls h).elim
    | exact fun _ _ _ h => (cls h).elim
    | exact fun _ _ _ _ h => (cls h).elim
    | exact fun _ _ _ _ _ _ h => (cls h).elim
    | exact fun _ _ h _ => (cls h).elim
    | skip
  · exact hsome
  · intro c₁ l c₂ _ _ h1 h2
    obtain ⟨_, h1, h3⟩ := cls h1
    obtain ⟨_, h2, h4⟩ := cls h2
    have := (List.getElem?_inj (List.getElem?_eq_some_iff.mp h3).1 hf.entries).mp (h3.trans h4.symm)
    omega
  · intro c l n h
    obtain ⟨rfl, h1, h2⟩ := cls h
    have h3 := (List.getElem?_eq_some_iff.mp h2).1
    have h4 := hf.crew_lt
    have h5 : c ≤ parties + es.length := by omega
    exact ⟨Nat.one_pos, Nat.succ_le_of_lt (Nat.lt_of_le_of_lt h5 h4), fun _ => rfl,
      fun _ _ q _ h5 h6 => ⟨Nat.le_antisymm (Nat.le_of_lt_succ h6) h5,
        fun h => absurd h (Nat.lt_irrefl 1)⟩⟩
  · intro k h
    exact Nat.not_succ_le_zero 0 (cls h).1
  · intro c l n k h h'
    exact Nat.not_lt.mpr (cls h').2.1 (cls h).2.1
  · intro c l n h
    exact hentry l (List.mem_of_getElem? (cls h).2.2)
  · intro i h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := row h
    refine ⟨h1, h2, fun h => ?_, fun h => absurd h h5, ?_⟩
    · rcases h with h | h
      · exact absurd h h3
      · exact absurd h h4
    · rcases h6 with h6 | h6 | h6
      · exact .inl h6
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h6))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h6)))))))))
  · intro i j h1 h2
    exact ⟨fun h => absurd h (row h1).2.2.2.1, fun h => absurd h (row h1).2.2.2.1⟩
  · intro i h1 h
    exact absurd h (row h1).2.2.2.1
  · intro d n h
    obtain ⟨h1, h2⟩ := cls h
    exact ⟨z h1, Nat.lt_of_le_of_lt (Nat.le_of_eq h2) hf.limit_lt⟩
  · intro d n h
    obtain ⟨h1, h2, h3⟩ := cls h
    exact ⟨le h2, z h3⟩
  · intro d n h
    rcases cls h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact ⟨lc h1, z h2⟩
    · exact ⟨le h2, le (Nat.le_trans (Nat.le_of_eq h3) h2)⟩
  · intro d n h
    obtain ⟨h1, h2⟩ := cls h
    exact ⟨z h1, z h2⟩
  · exact fun c h => z (cls h)
  · exact fun c n h => ⟨z (cls h), hf.most_lt n (hmost c n h)⟩
  · intro c cs h
    obtain ⟨h1, h2⟩ := cls h
    refine ⟨lc h1, fun ch hc => ?_⟩
    rw [h2] at hc
    exact ll (mem_numbers hc).2
  · intro c cs h
    obtain ⟨h1, h2⟩ := cls h
    refine ⟨lc h1, fun ch hc => ?_⟩
    rw [h2] at hc
    exact ll (hf.question ch hc).2
  · intro c l n h
    obtain ⟨_, h1, h2⟩ := cls h
    have h3 := (List.getElem?_eq_some_iff.mp h2).1
    exact ⟨lc (.inr ⟨h1, by omega⟩), hf.entry_lt l (List.mem_of_getElem? h2)⟩
  · intro n p l h
    obtain ⟨h1, h2, h3, h4⟩ := cls h
    have hp := hf.party p (List.mem_of_getElem? h3)
    subst h4
    exact ⟨ll h2, le hp.2, z rfl, .inl ⟨0, hout p hp, rfl⟩⟩
  · exact hkeys
  · intro q p r c k h
    rcases h with h | ⟨g, h⟩ <;> exact (cls h).elim
  · intro q p r h
    rcases h with h | ⟨g, h⟩ <;> exact (cls h).elim
  · intro c
    constructor
    · rintro ⟨cs, h⟩
      rcases (cls h).1 with rfl | ⟨h1, h2⟩
      · exact ⟨_, hasks⟩
      · exact ⟨_, (hcrew c h1 h2).2⟩
    · rintro ⟨cs, h⟩
      rcases (cls h).1 with rfl | ⟨h1, h2⟩
      · exact ⟨_, hsends⟩
      · exact ⟨_, (hcrew c h1 h2).1⟩
  · exact hafter

/-- The declarations of a core text are well formed. -/
theorem declsWellFormed_core (hf : HeadFits limit parties links questions es b) {k : KCode}
    (he : ∀ e ∈ es, (headerWith limit parties links questions es b).length ≤ e ∧
      e < (headerWith limit parties links questions es b).length + k.lines.length) :
    DeclsWellFormed (coreText (headerWith limit parties links questions es b) k) := by
  have hh := @headerWith_ne limit parties links questions es
  refine declsWellFormed_of hf shape_decls ?_ most_decls (fun p hp => mem_decls (List.mem_append_left _
      (mem_head_outside hp)))
    (mem_decls (List.mem_append_left _ mem_head_sends.1))
    (mem_decls (List.mem_append_left _ mem_head_sends.2)) (fun c h1 h2 => ?_) ?_ ?_ ?_
  · intro d hd
    rw [declsOf_core hh] at hd
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hd
    rfl
  · obtain ⟨i, rfl⟩ : ∃ i, c = parties + 1 + i := ⟨c - parties - 1, by omega⟩
    obtain ⟨_, h3, h4⟩ := crewLines_has (links := (List.range links.length).map (· + 1)) (questions := questions)
      (c := parties + 1) (i := i) (es := es) (by omega)
    exact ⟨mem_decls (List.mem_append_right _ (List.mem_append_left _ h3)),
      mem_decls (List.mem_append_right _ (List.mem_append_left _ h4))⟩
  · intro e hm
    show ((rawLines _).takeWhile headerLine).length ≤ e ∧ e < (rawLines _).length
    rw [rawLines_core hh, takeWhile_core, List.length_map, coreLines, List.length_append, List.length_map,
      List.length_map]
    exact he e hm
  · rw [declLines_core]
    exact nodup_with _ _ _ _ _ _
  · rw [pieces_core hh, dropWhile_core]
    intro line hl
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hl
    exact .inl (declareLine_text l)

end decls

end Gabbro.Core.Lang.M0a
