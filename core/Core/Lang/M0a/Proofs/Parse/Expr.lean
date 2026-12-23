module

public import Core.Lang.M0a.Proofs.Parse.Print

/-
  The parser of expressions reads the tokens of a number or a condition back, whatever follows that does not go on
  with it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

theorem ok_bind {α β : Type} (a : α) (f : α → Res β) : (Except.ok a >>= f) = f a := rfl
theorem pure_ok {α : Type} (a : α) : (pure a : Res α) = .ok a := rfl

theorem str_ne {a b : String} (h : (a == b) = false) : a ≠ b := fun e => by
  rw [e, beq_self_eq_true] at h
  cases h

theorem takeMark_same (m : String) (ts : List Tok) : takeMark m (.mark m :: ts) = .ok ((), ts) := by
  rw [takeMark, beq_self_eq_true]
  rfl

theorem takeKey_same (w : String) (ts : List Tok) : takeKey w (.key w :: ts) = .ok ((), ts) := by
  rw [takeKey, beq_self_eq_true]
  rfl

/-- The depth of calls the parser is given for tokens. -/
def cost (ts : List Tok) : Nat := 8 * ts.length

theorem cost_cons (t : Tok) (ts : List Tok) : cost (t :: ts) = cost ts + 8 := rfl

theorem cost_append (ts ts' : List Tok) : cost (ts ++ ts') = cost ts + cost ts' := by
  rw [cost, List.length_append, Nat.mul_add]; rfl

/-- What follows does not go on with an expression of the level `k`. -/
def EndsExpr (k : Nat) (rest : List Tok) : Prop := ∀ t ts, rest = t :: ts →
  (∀ n a, pPostfix (n + 1) a (t :: ts) = .ok (a, t :: ts)) ∧
  (1 ≤ k → t ≠ .key "as") ∧ (2 ≤ k → ∀ m, t = .mark m → timesOp m = none) ∧
  (3 ≤ k → ∀ m, t = .mark m → plusOp m = none) ∧ (4 ≤ k → ∀ m, t = .mark m → cmpOp m = none) ∧
  (5 ≤ k → t ≠ .mark "&&")

theorem EndsExpr.le {k j : Nat} {rest : List Tok} (h : EndsExpr k rest) (hj : j ≤ k) : EndsExpr j rest := fun t ts e =>
  have ⟨h0, h1, h2, h3, h4, h5⟩ := h t ts e
  ⟨h0, fun h => h1 (Nat.le_trans h hj), fun h => h2 (Nat.le_trans h hj), fun h => h3 (Nat.le_trans h hj),
    fun h => h4 (Nat.le_trans h hj), fun h => h5 (Nat.le_trans h hj)⟩

theorem after_mark {k : Nat} {m : String} {ts : List Tok} (h0 : ∀ n a, pPostfix (n + 1) a (.mark m :: ts) = .ok
    (a, .mark m :: ts))
    (h2 : 2 ≤ k → timesOp m = none) (h3 : 3 ≤ k → plusOp m = none) (h4 : 4 ≤ k → cmpOp m = none)
    (h5 : 5 ≤ k → m ≠ "&&") : EndsExpr k (.mark m :: ts) := by
  intro _ _ e
  cases e
  exact ⟨h0, fun _ => nofun, fun h m e => by cases e; exact h2 h, fun h m e => by cases e; exact h3 h,
    fun h m e => by cases e; exact h4 h, fun h e => h5 h (Tok.mark.inj e)⟩

theorem after_key {k : Nat} {w : String} {ts : List Tok} (h : w ≠ "as") : EndsExpr k (.key w :: ts) := by
  intro _ _ e
  cases e
  exact ⟨fun _ _ => rfl, fun _ e => h (Tok.key.inj e), fun _ _ => nofun, fun _ _ => nofun, fun _ _ => nofun,
      fun _ => nofun⟩

theorem after_times {o : Op} {ts : List Tok} : EndsExpr 1 (.mark o.sign :: ts) :=
  after_mark (fun _ _ => by cases o <;> rfl) (by omega) (by omega) (by omega) (by omega)

theorem after_plus {o : Op} {ts : List Tok} (h : o.times = false) : EndsExpr 2 (.mark o.sign :: ts) :=
  after_mark (fun _ _ => by cases o <;> rfl) (fun _ => by cases o <;> first | rfl | cases h) (by omega) (by omega)
      (by omega)

theorem after_cmp {o : CmpOp} {ts : List Tok} : EndsExpr 3 (.mark o.sign :: ts) :=
  after_mark (fun _ _ => by cases o <;> rfl) (fun _ => by cases o <;> rfl) (fun _ => by cases o <;> rfl) (by omega)
      (by omega)

theorem after_and {ts : List Tok} : EndsExpr 4 (.mark "&&" :: ts) :=
  after_mark (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by omega)

/-! ## Where a level ends -/

theorem postfix_end {n : Nat} {a : Raw} {rest : List Tok} (h : EndsExpr 0 rest) :
    pPostfix (n + 1) a rest = .ok (a, rest) := by
  cases rest with
  | nil => rfl
  | cons t ts => exact (h t ts rfl).1 n a

theorem times_end {n : Nat} {a : Raw} {rest : List Tok} (h : EndsExpr 2 rest) :
    pTimes (n + 1) a rest = .ok (a, rest) := by
  cases rest with
  | nil => rfl
  | cons t ts =>
    cases t with
    | mark m => simp only [pTimes, (h _ ts rfl).2.2.1 (by omega) m rfl]
    | _ => rfl

theorem plus_end {n : Nat} {a : Raw} {rest : List Tok} (h : EndsExpr 3 rest) :
    pPlus (n + 1) a rest = .ok (a, rest) := by
  cases rest with
  | nil => rfl
  | cons t ts =>
    cases t with
    | mark m => simp only [pPlus, (h _ ts rfl).2.2.2.1 (by omega) m rfl]
    | _ => rfl

theorem conj_end {n : Nat} {a : Raw} {rest : List Tok} (h : EndsExpr 5 rest) :
    pConj (n + 1) a rest = .ok (a, rest) := by
  cases rest with
  | nil => rfl
  | cons t ts =>
    rw [pConj.eq_def]
    dsimp only
    split
    · exact nomatch ‹n + 1 = 0›
    · rename_i h1
      cases h1
      exact absurd rfl ((h _ _ rfl).2.2.2.2.2 (by omega))
    · rfl

theorem type_word {n : Nat} {x : Name} {rest : List Tok} (h : ∀ ts, rest ≠ .mark "[" :: ts) :
    pType (n + 1) (.ident x :: rest) = .ok (.mk x [], rest) := by
  rw [pType.eq_def]
  dsimp only
  split
  · exact nomatch ‹n + 1 = 0›
  · rename_i h1
    cases h1
    exact absurd rfl (h _)
  · rename_i h1
    cases h1
    rfl
  · exact (‹∀ (y : Name) (ts : List Tok), Tok.ident x :: rest = .ident y :: ts → False› _ _ rfl).elim

theorem not_open {k : Nat} {rest : List Tok} (h : EndsExpr k rest) (ts : List Tok) : rest ≠ .mark "[" :: ts := fun e =>
  nomatch (h _ _ e).1 0 (.int 0)

theorem paren_eq (n : Nat) (ts : List Tok) : pPrimary (n + 1) (.mark "(" :: ts) =
    (pExpr n ts >>= fun x => takeMark ")" x.2 >>= fun y => pure (.paren x.1, y.2)) := rfl

theorem index_eq (n : Nat) (a : Raw) (ts : List Tok) : pPostfix (n + 1) a (.mark "[" :: ts) =
    (pExpr n ts >>= fun x => takeMark "]" x.2 >>= fun y => pPostfix n (.index a x.1) y.2) := rfl

/-! ## Numbers -/

theorem Num.num_raw : ∀ e : Num, e.raw.num = .ok e
  | .lit _ | .var _ => rfl
  | .len a => by rw [Num.raw, Raw.num, beq_self_eq_true]; rfl
  | .paren e => by rw [Num.raw, Raw.num, num_raw e]; rfl
  | .cast e t => by
    have h : (RawTy.mk t.word []).word = .ok t := by cases t <;> rfl
    rw [Num.raw, Raw.num, num_raw e, h]
    rfl
  | .bin o a b => by rw [Num.raw, Raw.num, num_raw a, num_raw b]; rfl

theorem timesOp_sign {o : Op} (h : o.times = true) : timesOp o.sign = some o := by
  cases o <;> first | rfl | cases h

theorem plusOp_sign {o : Op} (h : o.times = false) : plusOp o.sign = some o := by
  cases o <;> first | rfl | cases h

theorem cmpOp_sign (o : CmpOp) : cmpOp o.sign = some o := by cases o <;> rfl

/-- What the parsers of the levels make of the tokens of `e`. -/
structure Num.Read (e : Num) : Prop where
  atom : e.level = 0 → ∀ n rest, cost e.toks ≤ n → EndsExpr 0 rest →
    (pPrimary n (e.toks ++ rest) >>= fun x => pPostfix n x.1 x.2) = .ok (e.raw, rest)
  conv : e.level ≤ 1 → ∀ n rest, cost e.toks + 1 ≤ n → EndsExpr 1 rest →
    pConverted n (e.toks ++ rest) = .ok (e.raw, rest)
  term : e.level ≤ 2 → ∀ n rest, cost e.toks + 2 ≤ n → EndsExpr 1 rest →
    ∃ k, n ≤ k + 1 + cost e.toks ∧ pTerm n (e.toks ++ rest) = pTimes k e.raw rest
  quant : ∀ n rest, cost e.toks + 3 ≤ n → EndsExpr 2 rest →
    ∃ k, n ≤ k + 1 + cost e.toks ∧ pQuantity n (e.toks ++ rest) = pPlus k e.raw rest

/-- A term is a quantity. -/
theorem Num.quant_of_term {e : Num} (ht : ∀ n rest, cost e.toks + 2 ≤ n → EndsExpr 1 rest →
      ∃ k, n ≤ k + 1 + cost e.toks ∧ pTerm n (e.toks ++ rest) = pTimes k e.raw rest) (n : Nat) (rest : List Tok)
    (hn : cost e.toks + 3 ≤ n) (hr : EndsExpr 2 rest) :
    ∃ k, n ≤ k + 1 + cost e.toks ∧ pQuantity n (e.toks ++ rest) = pPlus k e.raw rest := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, h1, h2⟩ := ht n rest (by omega) (hr.le (by omega))
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact ⟨n, by omega, by rw [pQuantity, h2, times_end hr]; rfl⟩

/-- A converted number is a term and a quantity. -/
theorem Num.Read.of_conv {e : Num} (ha : e.level = 0 → ∀ n rest, cost e.toks ≤ n → EndsExpr 0 rest →
      (pPrimary n (e.toks ++ rest) >>= fun x => pPostfix n x.1 x.2) = .ok (e.raw, rest))
    (hc : ∀ n rest, cost e.toks + 1 ≤ n → EndsExpr 1 rest → pConverted n (e.toks ++ rest) = .ok (e.raw, rest)) :
    e.Read := by
  have ht : ∀ n rest, cost e.toks + 2 ≤ n → EndsExpr 1 rest →
      ∃ k, n ≤ k + 1 + cost e.toks ∧ pTerm n (e.toks ++ rest) = pTimes k e.raw rest := by
    intro n rest hn hr
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨n, by omega, by rw [pTerm, hc n rest (by omega) hr]; rfl⟩
  exact ⟨ha, fun _ => hc, fun _ => ht, Num.quant_of_term ht⟩

theorem Num.Read.expr {e : Num} (h : e.Read) {n : Nat} {rest : List Tok} (hn : cost e.toks + 5 ≤ n)
    (hr : EndsExpr 5 rest) : pExpr n (e.toks ++ rest) = .ok (e.raw, rest) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨k, h1, h2⟩ := h.quant (n + 1) rest (by omega) (hr.le (by omega))
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h3 : pComparison (n + 2) (e.toks ++ rest) = .ok (e.raw, rest) := by
    rw [pComparison, h2, plus_end (hr.le (by omega))]
    cases rest with
    | nil => rfl
    | cons t ts =>
      cases t with
      | mark m => simp only [ok_bind, (hr _ ts rfl).2.2.2.2.1 (by omega) m rfl, pure_ok]
      | _ => rfl
  rw [pExpr, h3]
  exact conj_end hr

theorem converted_eq (n : Nat) (ts : List Tok) : pConverted (n + 1) ts =
    ((pPrimary n ts >>= fun x => pPostfix n x.1 x.2) >>= fun x => match x.2 with
      | .key "as" :: ts' => do
        let (t, ts') ← pType n ts'
        return (.cast x.1 t, ts')
      | _ => return (x.1, x.2)) := by
  rw [pConverted]
  cases pPrimary n ts <;> rfl

/-- A number without operator and `as` is a converted one. -/
theorem Num.Read.of_atom {e : Num} (ha : ∀ n rest, cost e.toks ≤ n → EndsExpr 0 rest →
    (pPrimary n (e.toks ++ rest) >>= fun x => pPostfix n x.1 x.2) = .ok (e.raw, rest)) : e.Read := by
  refine .of_conv (fun _ => ha) fun n rest hn hr => ?_
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := ha n rest (by omega) (hr.le (by omega))
  rw [converted_eq, h1, ok_bind]
  dsimp only
  split
  · exact absurd rfl ((hr _ _ rfl).2.1 (by omega))
  · rfl

theorem Num.read : ∀ e : Num, e.Fits → e.Read := by
  intro e
  induction e with
  | lit k =>
    refine fun _ => .of_atom fun n rest hn hr => ?_
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 8 ≤ n := hn; omega⟩
    exact postfix_end hr
  | var x =>
    refine fun _ => .of_atom fun n rest hn hr => ?_
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 8 ≤ n := hn; omega⟩
    exact postfix_end hr
  | len a =>
    refine fun _ => .of_atom fun n rest hn hr => ?_
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have : 24 ≤ n := hn; omega⟩
    exact postfix_end hr
  | paren e ih =>
    intro hf
    refine .of_atom fun n rest hn hr => ?_
    have hl : cost (Num.paren e).toks = cost e.toks + 16 := by
      rw [Num.toks, cost_cons, cost_append]; rfl
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := (ih hf).expr (n := n) (rest := .mark ")" :: rest) (by omega)
      (after_mark (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => str_ne rfl))
    have h2 : (Num.paren e).toks ++ rest = .mark "(" :: (e.toks ++ .mark ")" :: rest) := by
      rw [Num.toks, List.cons_append, List.append_assoc]; rfl
    rw [h2, paren_eq, h1, ok_bind]
    dsimp only
    rw [takeMark_same]
    exact postfix_end hr
  | cast e t ih =>
    rintro ⟨hf, h0⟩
    refine .of_conv (fun h => nomatch h) fun n rest hn hr => ?_
    have hl : cost (Num.cast e t).toks = cost e.toks + 16 := by rw [Num.toks, cost_append]; rfl
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := (ih hf).atom h0 n (.key "as" :: .ident t.word :: rest) (by omega)
      (fun _ _ e => by cases e; exact ⟨fun _ _ => rfl, nofun, nofun, nofun, nofun, nofun⟩)
    have h2 : (Num.cast e t).toks ++ rest = e.toks ++ .key "as" :: .ident t.word :: rest := by
      rw [Num.toks, List.append_assoc]; rfl
    have h3 : pType n (.ident t.word :: rest) = .ok (.mk t.word [], rest) := by
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact type_word (not_open hr)
    rw [h2, converted_eq, h1, ok_bind]
    show (pType n (.ident t.word :: rest) >>= fun x => (pure (e.raw.cast x.1, x.2) : Res (Raw × List Tok))) = _
    rw [h3]
    rfl
  | bin o a b iha ihb =>
    rintro ⟨hfa, hfb, hl⟩
    have hlen : cost (Num.bin o a b).toks = cost a.toks + 8 + cost b.toks := by
      rw [Num.toks, cost_append, cost_cons]; omega
    have happ : ∀ rest, (Num.bin o a b).toks ++ rest = a.toks ++ .mark o.sign :: (b.toks ++ rest) := fun rest => by
      rw [Num.toks, List.append_assoc]; rfl
    have ha := iha hfa
    have hb := ihb hfb
    cases ho : o.times with
    | true =>
      rw [if_pos ho] at hl
      have ht : ∀ n rest, cost (Num.bin o a b).toks + 2 ≤ n → EndsExpr 1 rest → ∃ k,
          n ≤ k + 1 + cost (Num.bin o a b).toks ∧ pTerm n ((Num.bin o a b).toks ++ rest) =
            pTimes k (Num.bin o a b).raw rest := by
        intro n rest hn hr
        obtain ⟨k, h1, h2⟩ := ha.term hl.1 n (.mark o.sign :: (b.toks ++ rest)) (by omega) after_times
        obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        refine ⟨k, by omega, ?_⟩
        rw [happ, h2, pTimes.eq_def]
        dsimp only
        rw [timesOp_sign ho]
        dsimp only
        rw [hb.conv hl.2 k rest (by omega) hr]
        rfl
      have h2 : (Num.bin o a b).level = 2 := if_pos ho
      exact ⟨fun h => by omega, fun h => by omega, fun _ => ht, Num.quant_of_term ht⟩
    | false =>
      have hn : ¬ o.times = true := by rw [ho]; exact nofun
      rw [if_neg hn] at hl
      have h2 : (Num.bin o a b).level = 3 := if_neg hn
      refine ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun n rest hn hr => ?_⟩
      obtain ⟨k, h1, h2⟩ := ha.quant n (.mark o.sign :: (b.toks ++ rest)) (by omega) (after_plus ho)
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      obtain ⟨j, h3, h4⟩ := hb.term hl k rest (by omega) (hr.le (by omega))
      obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      refine ⟨k, by omega, ?_⟩
      rw [happ, h2, pPlus.eq_def]
      dsimp only
      rw [plusOp_sign ho]
      dsimp only
      rw [h4, times_end hr]
      rfl

end Gabbro.Core.Lang.M0a
