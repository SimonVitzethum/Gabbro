module

public import Core.Lang.M0a.Proofs.Parse.Expr

/-
  The parser of expressions reads the tokens of a condition back, and what it reads is the condition.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

theorem Cmp.read {c : Cmp} (hf : c.Fits) {n : Nat} {rest : List Tok} (hn : cost c.toks + 4 ≤ n)
    (hr : EndsExpr 4 rest) : pComparison n (c.toks ++ rest) = .ok (c.raw, rest) := by
  have hlen : cost c.toks = cost c.a.toks + 8 + cost c.b.toks := by
    rw [Cmp.toks, cost_append, cost_cons]; omega
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, h1, h2⟩ := (c.a.read hf.1).quant n (.mark c.op.sign :: (c.b.toks ++ rest)) (by omega)
    (after_cmp.le (by omega))
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨j, h3, h4⟩ := (c.b.read hf.2).quant n rest (by omega) (hr.le (by omega))
  obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have happ : c.toks ++ rest = c.a.toks ++ .mark c.op.sign :: (c.b.toks ++ rest) := by
    rw [Cmp.toks, List.append_assoc]; rfl
  rw [happ, pComparison, h2, plus_end after_cmp, ok_bind]
  dsimp only
  rw [cmpOp_sign]
  dsimp only
  rw [h4, plus_end (hr.le (by omega))]
  rfl

theorem after_more {cs : List Cmp} {rest : List Tok} (hr : EndsExpr 5 rest) : EndsExpr 4 (moreToks cs ++ rest) := by
  cases cs with
  | nil => exact hr.le (by omega)
  | cons c cs => exact after_and

theorem more_read {rest : List Tok} (hr : EndsExpr 5 rest) : ∀ (cs : List Cmp) (r : Raw) (n : Nat), (∀ d ∈ cs, d.Fits) →
    cost (moreToks cs) + 1 ≤ n → pConj n r (moreToks cs ++ rest) =
      .ok (cs.foldl (fun r d => .conj r d.raw) r, rest) := by
  intro cs
  induction cs with
  | nil =>
    intro r n _ hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact conj_end hr
  | cons c cs ih =>
    intro r n hf hn
    have h1 : moreToks (c :: cs) = .mark "&&" :: (c.toks ++ moreToks cs) := by
      rw [moreToks, List.flatMap_cons, List.cons_append]; rfl
    rw [h1, cost_cons, cost_append] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [h1, List.cons_append, List.append_assoc, pConj, Cmp.read (hf c List.mem_cons_self) (by omega) (after_more hr),
      ok_bind]
    exact ih _ n (fun d h => hf d (List.mem_cons_of_mem _ h)) (by omega)

theorem Cond.read {c : Cond} (hf : c.Fits) {n : Nat} {rest : List Tok} (hn : cost c.toks + 5 ≤ n)
    (hr : EndsExpr 5 rest) : pExpr n (c.toks ++ rest) = .ok (c.raw, rest) := by
  rw [Cond.toks, cost_append] at hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Cond.toks, List.append_assoc, pExpr, Cmp.read hf.1 (by omega) (after_more hr), ok_bind]
  exact more_read hr c.more _ n hf.2 (by omega)

theorem more_cond : ∀ (cs : List Cmp) (r : Raw) (c : Cond), r.cond = .ok c →
    (cs.foldl (fun r d => Raw.conj r d.raw) r).cond = .ok ⟨c.first, c.more ++ cs⟩ := by
  intro cs
  induction cs with
  | nil => intro r c h; rw [List.append_nil]; exact h
  | cons d cs ih =>
    intro r c h
    have h1 : d.raw.cond = .ok ⟨d, []⟩ := by rw [Cmp.raw, Raw.cond, Num.num_raw, Num.num_raw]; rfl
    have h2 := ih (.conj r d.raw) ⟨c.first, c.more ++ [d]⟩ (by rw [Raw.cond, h, h1]; rfl)
    rw [List.append_assoc] at h2
    exact h2

theorem Cond.cond_raw (c : Cond) : c.raw.cond = .ok c := by
  have h1 : c.first.raw.cond = .ok ⟨c.first, []⟩ := by rw [Cmp.raw, Raw.cond, Num.num_raw, Num.num_raw]; rfl
  exact more_cond c.more _ _ h1

/-- The first token of a number is a name, a number or `(`, and no token of it is `:`. -/
theorem Num.head (e : Num) : ∃ t ts, e.toks = t :: ts ∧ ((∃ x, t = .ident x) ∨ (∃ n, t = .int n) ∨ t = .mark "(") := by
  induction e with
  | lit n => exact ⟨_, _, rfl, .inr (.inl ⟨n, rfl⟩)⟩
  | var x => exact ⟨_, _, rfl, .inl ⟨x, rfl⟩⟩
  | len x => exact ⟨_, _, rfl, .inl ⟨x, rfl⟩⟩
  | paren e _ => exact ⟨_, _, rfl, .inr (.inr rfl)⟩
  | cast e t ih =>
    obtain ⟨t', ts, h, h'⟩ := ih
    exact ⟨t', _, by rw [Num.toks, h]; rfl, h'⟩
  | bin o a b ih _ =>
    obtain ⟨t', ts, h, h'⟩ := ih
    exact ⟨t', _, by rw [Num.toks, h]; rfl, h'⟩

theorem Num.no_colon (e : Num) : .mark ":" ∉ e.toks := by
  induction e with
  | lit | var => exact fun h => nomatch List.mem_singleton.mp h
  | len =>
    intro h
    rcases List.mem_cons.mp h with h | h
    · cases h
    rcases List.mem_cons.mp h with h | h
    · exact absurd (Tok.mark.inj h) (str_ne rfl)
    · cases List.mem_singleton.mp h
  | paren e ih =>
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact absurd (Tok.mark.inj h) (str_ne rfl)
    rcases List.mem_append.mp h with h | h
    · exact ih h
    · exact absurd (Tok.mark.inj (List.mem_singleton.mp h)) (str_ne rfl)
  | cast e t ih =>
    intro h
    rcases List.mem_append.mp h with h | h
    · exact ih h
    · rcases List.mem_cons.mp h with h | h
      · cases h
      · cases List.mem_singleton.mp h
  | bin o a b iha ihb =>
    intro h
    rcases List.mem_append.mp h with h | h
    · exact iha h
    rcases List.mem_cons.mp h with h | h
    · exact absurd (Tok.mark.inj h) (by cases o <;> exact str_ne rfl)
    · exact ihb h

theorem after_close {ts : List Tok} : EndsExpr 5 (.mark ")" :: ts) :=
  after_mark (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => str_ne rfl)
theorem after_semi {ts : List Tok} : EndsExpr 5 (.mark ";" :: ts) :=
  after_mark (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => str_ne rfl)
theorem after_square {ts : List Tok} : EndsExpr 5 (.mark "]" :: ts) :=
  after_mark (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => str_ne rfl)
theorem after_brace {ts : List Tok} : EndsExpr 5 (.mark "{" :: ts) :=
  after_mark (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => str_ne rfl)
theorem after_comma {ts : List Tok} : EndsExpr 5 (.mark "," :: ts) :=
  after_mark (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => str_ne rfl)
theorem after_eq {ts : List Tok} : EndsExpr 5 (.mark "=" :: ts) :=
  after_mark (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => str_ne rfl)

/-- A single argument without a label. -/
theorem arg_read {e : Num} (hf : e.Fits) {n : Nat} {rest : List Tok} (hn : cost e.toks + 6 ≤ n) :
    pArgs n (e.toks ++ .mark ")" :: rest) = .ok ([(none, e.raw)], .mark ")" :: rest) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := (e.read hf).expr (n := n) (rest := .mark ")" :: rest) (by omega) after_close
  have h2 : ∀ (x : Name) (ts' : List Tok), e.toks ++ .mark ")" :: rest = .ident x :: .mark ":" :: ts' → False := by
    intro x ts' h
    obtain ⟨t, ts, h3, _⟩ := e.head
    rw [h3] at h
    have h4 : .mark ":" ∉ t :: ts := h3 ▸ e.no_colon
    cases ts with
    | nil => exact absurd (Tok.mark.inj (List.cons.inj (List.cons.inj h).2).1) (str_ne rfl)
    | cons t' ts => cases h; exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) h4
  rw [pArgs, h1]
  · rfl
  · exact h2

/-- The call `a(e)` behind an expression. -/
theorem call_read {e : Num} (hf : e.Fits) {a : Raw} {n : Nat} {rest : List Tok} (hn : cost e.toks + 8 ≤ n)
    (hr : EndsExpr 0 rest) : pPostfix n a (.mark "(" :: (e.toks ++ .mark ")" :: rest)) =
      .ok (.call a [(none, e.raw)], rest) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 := arg_read hf (n := n + 1) (rest := rest) (by omega)
  obtain ⟨t, ts, h2, h3⟩ := e.head
  have h4 : pPostfix (n + 2) a (.mark "(" :: (e.toks ++ .mark ")" :: rest)) =
      (pArgs (n + 1) (e.toks ++ .mark ")" :: rest) >>= fun x => takeMark ")" x.2 >>= fun y =>
        pPostfix (n + 1) (.call a x.1) y.2) := by
    rw [h2]
    rcases h3 with ⟨x, rfl⟩ | ⟨x, rfl⟩ | rfl <;> rfl
  rw [h4, h1, ok_bind, takeMark_same]
  exact postfix_end hr

end Gabbro.Core.Lang.M0a
