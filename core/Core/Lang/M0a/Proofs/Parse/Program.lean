module

public import Core.Lang.M0a.Proofs.Decls.Accepted
public import Core.Lang.M0a.Proofs.Parse.Body
public import Core.Lang.M0a.Proofs.Parse.Lex

/-
  Every program that can be written has a source text, and the parser reads the program back from it; so the compiler
  turns the text of a written program in order into its core text.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The source text of a program. -/
def Prog.source (p : Prog) : String := String.ofList (render p.toks)

/-! ## The lexer reads every token of a program -/

/-- Every token is read back. -/
def Goods (ts : List Tok) : Prop := ∀ t ∈ ts, t.Good

theorem goods_nil : Goods [] := fun _ h => nomatch h

theorem goods_cons {t : Tok} {ts : List Tok} (h : t.Good) (h' : Goods ts) : Goods (t :: ts) := fun u hu => by
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h
  · exact h' u hu

theorem goods_app {ts ts' : List Tok} (h : Goods ts) (h' : Goods ts') : Goods (ts ++ ts') := fun u hu =>
  (List.mem_append.mp hu).elim (h u) (h' u)

theorem goods_ite {b : Bool} {ts ts' : List Tok} (h : Goods ts) (h' : Goods ts') : Goods (if b then ts else ts') := by
  cases b
  · exact h'
  · exact h

theorem goods_flat {α : Type} {f : α → List Tok} {l : List α} (h : ∀ a ∈ l, Goods (f a)) : Goods (l.flatMap f) :=
  fun u hu => by
    obtain ⟨a, ha, hu⟩ := List.mem_flatMap.mp hu
    exact h a ha u hu

theorem good_mark {c : Char} (h1 : isMark c = true) (h2 : marks1.contains c = true)
    (h3 : marks2.contains (c, ' ') = false) : (Tok.mark (String.ofList [c])).Good := .inl ⟨c, rfl, h1, h2, h3⟩

theorem good_marks {c d : Char} (h1 : isMark c = true) (h2 : (d == '/') = false) (h3 : d.toNat < 128)
    (h4 : marks2.contains (c, d) = true) : (Tok.mark (String.ofList [c, d])).Good := .inr ⟨c, d, rfl, h1, h2, h3, h4⟩

theorem good_key {w : String} {c : Char} {r : List Char} (h : w.toList = c :: r) (h1 : isLetter c = true)
    (h2 : r.all isNamePart = true) (h3 : reserved.contains w = true) : (Tok.key w).Good := ⟨c, r, h, h1, h2, h3⟩

theorem good_name {w : String} {c : Char} {r : List Char} (h : w.toList = c :: r) (h1 : isLetter c = true)
    (h2 : r.all isNamePart = true) (h3 : reserved.contains w = false) : (Tok.ident w.toList).Good :=
  ⟨c, r, h, h1, h2, by rw [String.ofList_toList]; exact h3⟩

theorem good_op (o : Op) : (Tok.mark o.sign).Good := by
  cases o <;> first
    | exact good_mark (c := '+') rfl rfl rfl
    | exact good_mark (c := '-') rfl rfl rfl
    | exact good_mark (c := '*') rfl rfl rfl
    | exact good_mark (c := '/') rfl rfl rfl
    | exact good_mark (c := '%') rfl rfl rfl
    | exact good_marks (c := '+') (d := '%') rfl rfl (Nat.le_of_ble_eq_true rfl) rfl
    | exact good_marks (c := '-') (d := '%') rfl rfl (Nat.le_of_ble_eq_true rfl) rfl
    | exact good_marks (c := '*') (d := '%') rfl rfl (Nat.le_of_ble_eq_true rfl) rfl

theorem good_cmp (o : CmpOp) : (Tok.mark o.sign).Good := by
  cases o <;> first
    | exact good_mark (c := '<') rfl rfl rfl
    | exact good_mark (c := '>') rfl rfl rfl
    | exact good_marks (c := '=') (d := '=') rfl rfl (Nat.le_of_ble_eq_true rfl) rfl
    | exact good_marks (c := '!') (d := '=') rfl rfl (Nat.le_of_ble_eq_true rfl) rfl
    | exact good_marks (c := '<') (d := '=') rfl rfl (Nat.le_of_ble_eq_true rfl) rfl
    | exact good_marks (c := '>') (d := '=') rfl rfl (Nat.le_of_ble_eq_true rfl) rfl

theorem good_and : (Tok.mark "&&").Good :=
  good_marks (c := '&') (d := '&') rfl rfl (Nat.le_of_ble_eq_true rfl) rfl
theorem good_colons : (Tok.mark "::").Good :=
  good_marks (c := ':') (d := ':') rfl rfl (Nat.le_of_ble_eq_true rfl) rfl

/-- The marks of one character a program is written with. -/
theorem good_one : ∀ m ∈ [";", ":", ",", ".", "(", ")", "[", "]", "{", "}", "="], (Tok.mark m).Good := by
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hm
  · exact good_mark (c := ';') rfl rfl rfl
  · exact good_mark (c := ':') rfl rfl rfl
  · exact good_mark (c := ',') rfl rfl rfl
  · exact good_mark (c := '.') rfl rfl rfl
  · exact good_mark (c := '(') rfl rfl rfl
  · exact good_mark (c := ')') rfl rfl rfl
  · exact good_mark (c := '[') rfl rfl rfl
  · exact good_mark (c := ']') rfl rfl rfl
  · exact good_mark (c := '{') rfl rfl rfl
  · exact good_mark (c := '}') rfl rfl rfl
  · exact good_mark (c := '=') rfl rfl rfl

/-- The reserved words a program is written with. -/
theorem good_word : ∀ w ∈ ["as", "assert", "declare", "decreases", "else", "fn", "if", "invariant", "let", "mut", "on",
    "return", "to", "use", "while"], (Tok.key w).Good := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hw <;>
    exact good_key rfl rfl rfl rfl

/-- The names of the language a program is written with. -/
theorem good_given : ∀ w ∈ ["memory", "allocate_slice", "u64", "usize", "len", "free", "send", "ask", "poll", "level",
    "public", "domain", "party", "channel", "question", "std", "start"], (Tok.ident w.toList).Good := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hw <;>
    exact good_name rfl rfl rfl rfl

/-- One of the words of a list. -/
local macro "listed" : tactic =>
  `(tactic| simp only [List.mem_cons, true_or, or_true])

/-- The tokens one after the other. -/
local macro "goods" : tactic =>
  `(tactic| repeat' first
    | assumption
    | exact goods_nil
    | refine goods_app ?_ ?_
    | refine goods_ite ?_ ?_
    | refine goods_cons ?_ ?_
    | exact good_op _
    | exact good_cmp _
    | exact good_and
    | exact good_colons
    | exact good_one _ (by listed)
    | exact good_word _ (by listed)
    | exact good_given _ (by listed))

theorem Ty.good (t : Ty) : (Tok.ident t.word).Good := by cases t <;> exact good_given _ (by listed)

theorem Num.goods : ∀ e : Num, e.Fits → Goods e.toks
  | .lit _, h => goods_cons h goods_nil
  | .var _, h => goods_cons h goods_nil
  | .len a, h => by
    have h : (Tok.ident a).Good := h
    rw [Num.toks]; goods
  | .paren e, h => by
    have := goods e h
    rw [Num.toks]; goods
  | .cast e t, h => by
    have := goods e h.1
    have := t.good
    rw [Num.toks]; goods
  | .bin o a b, h => by
    have := goods a h.1
    have := goods b h.2.1
    rw [Num.toks]; goods

theorem Cmp.goods {c : Cmp} (h : c.Fits) : Goods c.toks := by
  have := c.a.goods h.1
  have := c.b.goods h.2
  rw [Cmp.toks]; goods

theorem Cond.goods {c : Cond} (h : c.Fits) : Goods c.toks := by
  have := Cmp.goods h.1
  have : Goods (moreToks c.more) := goods_flat fun d hd => goods_cons good_and (Cmp.goods (h.2 d hd))
  rw [Cond.toks]; goods

theorem letToks_goods {x : Name} (h : NameOk x) (mu : Bool) (t : Option Ty) : Goods (letToks x mu t) := by
  have h : (Tok.ident x).Good := h
  cases t with
  | none => rw [letToks]; goods
  | some t =>
    have := t.good
    rw [letToks]; goods

theorem Body.goods : ∀ b : Body, b.Fits → Goods b.toks := by
  intro b
  induction b with
  | more f on => exact absurd on f.off
  | done => intro _; rw [Body.toks]; goods
  | ret => intro _; rw [Body.toks]; goods
  | letNum x mu t e k ih =>
    rintro ⟨hx, he, hk⟩
    have := ih hk; have := e.goods he; have := letToks_goods hx mu t
    rw [Body.toks]; goods
  | setNum x e k ih =>
    rintro ⟨hx, he, hk⟩
    have hx : (Tok.ident x).Good := hx
    have := ih hk; have := e.goods he
    rw [Body.toks]; goods
  | letLoad x mu a e k ih =>
    rintro ⟨hx, ha, he, hk⟩
    have ha : (Tok.ident a).Good := ha
    have := ih hk; have := e.goods he; have := letToks_goods hx mu none
    rw [Body.toks]; goods
  | setLoad x a e k ih =>
    rintro ⟨hx, ha, he, hk⟩
    have ha : (Tok.ident a).Good := ha
    have hx : (Tok.ident x).Good := hx
    have := ih hk; have := e.goods he
    rw [Body.toks]; goods
  | store a e v k ih =>
    rintro ⟨ha, he, hv, hk⟩
    have ha : (Tok.ident a).Good := ha
    have := ih hk; have := e.goods he; have := v.goods hv
    rw [Body.toks]; goods
  | alloc a mu e h k ih ih' =>
    rintro ⟨ha, he, hh, hk⟩
    have : (Tok.ident memoryWord).Good := good_given _ (by listed)
    have := ih hh; have := ih' hk; have := e.goods he; have := letToks_goods ha mu none
    rw [Body.toks]; goods
  | free a k ih =>
    rintro ⟨ha, hk⟩
    have ha : (Tok.ident a).Good := ha
    have := ih hk
    rw [Body.toks]; goods
  | send c e k ih =>
    rintro ⟨hc, he, hk⟩
    have hc : (Tok.ident c).Good := hc
    have := ih hk; have := e.goods he
    rw [Body.toks, callToks]; goods
  | ask x q e k ih =>
    rintro ⟨hx, hq, he, hk⟩
    have hq : (Tok.ident q).Good := hq
    have := ih hk; have := e.goods he; have := letToks_goods hx false none
    rw [Body.toks, callToks]; goods
  | poll x mu p n h k ih ih' =>
    rintro ⟨hx, hp, hn, hh, hk⟩
    have hp : (Tok.ident p).Good := hp
    have hn : (Tok.int n).Good := hn
    have := ih hh; have := ih' hk; have := letToks_goods hx mu none
    rw [Body.toks, callToks]; goods
  | ite c t k ih ih' =>
    rintro ⟨hc, ht, hk⟩
    have := ih ht; have := ih' hk; have := Cond.goods hc
    rw [Body.toks]; goods
  | alt c t e k ih ih' ih'' =>
    rintro ⟨hc, ht, he, hk⟩
    have := ih ht; have := ih' he; have := ih'' hk; have := Cond.goods hc
    rw [Body.toks]; goods
  | loop c is m b k ih ih' =>
    rintro ⟨hc, hi, hm, hb, hk⟩
    have := ih hb; have := ih' hk; have := Cond.goods hc; have := m.goods hm
    have : Goods (invToks is) := goods_flat fun i h => goods_cons (good_word _ (by listed)) (Cond.goods (hi i h))
    rw [Body.toks]; goods
  | assert c k ih =>
    rintro ⟨hc, hk⟩
    have := ih hk; have := Cond.goods hc
    rw [Body.toks]; goods

theorem Prog.goods {p : Prog} (h : p.Fits) : Goods p.toks := by
  have hm : (Tok.ident memoryWord).Good := good_given _ (by listed)
  have h1 : Goods (p.domains.flatMap domainToks) := goods_flat fun d hd => by
    have h2 : (Tok.ident d.1).Good := (h.domains d hd).1
    have h3 : (Tok.int d.2).Good := (h.domains d hd).2
    rw [domainToks, publicToks]; goods
  have h2 : Goods (p.parties.flatMap partyToks) := goods_flat fun x hx => by
    have h2 : (Tok.ident x).Good := h.parties x hx
    rw [partyToks, publicToks]; goods
  have h3 : Goods (p.links.flatMap linkToks) := goods_flat fun l hl => by
    have h2 : (Tok.ident l.name).Good := (h.links l hl).1
    have h3 : (Tok.ident l.party).Good := (h.links l hl).2
    rw [linkToks]
    goods
  have h4 : (Tok.ident p.entry).Good := h.entry
  have h5 : (Tok.ident p.home).Good := h.home
  have h6 := p.body.goods h.body
  rw [Prog.toks]
  goods

end Gabbro.Core.Lang.M0a
