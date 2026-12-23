module

public import Core.Lang.M0a.Proofs.Parse.Stmt

/-
  The parser of a whole text reads the tokens of a program back.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

theorem after_else {ts : List Tok} : EndsExpr 5 (.key "else" :: ts) := after_key (str_ne rfl)

/-- The parser reads the tokens of a block back, whatever follows. -/
theorem Body.read : ∀ b : Body, b.Fits → ∀ (n : Nat) (rest : List Tok), cost b.toks ≤ n →
    pStatements n (b.toks ++ rest) = .ok (b, rest) := by
  intro b
  induction b with
  | more f on => exact absurd on f.off
  | done =>
    intro _ n rest hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 8 ≤ n := hn; omega⟩
    rfl
  | ret =>
    intro _ n rest hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 24 ≤ n := hn; omega⟩
    exact ret_eq n rest
  | letNum x mu t e k ih =>
    rintro ⟨_, hf, hk⟩ n rest hn
    have hl := letToks_cost x mu t
    simp only [Body.toks, List.append_assoc, List.cons_append, cost_append, cost_cons] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact let_plain ((e.read hf).expr (by omega) after_semi) (more_num x e none) e.right_raw (let_num x mu t e)
        (ih hk _ rest (by omega))
  | setNum x e k ih =>
    rintro ⟨_, hf, hk⟩ n rest hn
    simp only [Body.toks, List.append_assoc, List.cons_append, cost_append, cost_cons] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact assign_stmt (name_expr (by omega) after_eq) ((e.read hf).expr (by omega) after_semi) (form_num x e)
      (ih hk _ rest (by omega))
  | letLoad x mu a e k ih =>
    rintro ⟨_, _, hf, hk⟩ n rest hn
    have hl := letToks_cost x mu none
    simp only [Body.toks, List.append_assoc, List.cons_append, cost_append, cost_cons] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact let_plain (index_expr hf (by omega) after_semi) rfl (right_load a e) rfl (ih hk _ rest (by omega))
  | setLoad x a e k ih =>
    rintro ⟨_, _, hf, hk⟩ n rest hn
    simp only [Body.toks, List.append_assoc, List.cons_append, cost_append, cost_cons] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact assign_stmt (name_expr (by omega) after_eq) (index_expr hf (by omega) after_semi) (form_load x a e)
      (ih hk _ rest (by omega))
  | store a e v k ih =>
    rintro ⟨_, hf, hv, hk⟩ n rest hn
    simp only [Body.toks, List.append_assoc, List.cons_append, cost_append, cost_cons] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact assign_stmt (index_expr hf (by omega) after_eq) ((v.read hv).expr (by omega) after_semi) (form_store a e v)
      (ih hk _ rest (by omega))
  | alloc a mu e h k ih ih' =>
    rintro ⟨_, hf, hh, hk⟩ n rest hn
    have hl := letToks_cost a mu none
    simp only [Body.toks, List.append_assoc, List.cons_append, cost_append, cost_cons] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact let_else (alloc_expr hf (by omega) after_else) ((block_eq n _).trans (ih hh _ (k.toks ++ rest) (by omega)))
      rfl (right_alloc e) rfl (ih' hk _ rest (by omega))
  | free a k ih =>
    rintro ⟨_, hk⟩ n rest hn
    simp only [Body.toks, List.cons_append, cost_cons] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact call_stmt (free_expr (by omega) after_semi) rfl (call_free a) (ih hk _ rest (by omega))
  | send c e k ih =>
    rintro ⟨_, hf, hk⟩ n rest hn
    have hc : cost (callToks c "send".toList e.toks) = cost e.toks + 40 := callToks_cost c _ _
    simp only [Body.toks, List.append_assoc, List.cons_append, cost_append, cost_cons] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact call_stmt (call_expr hf (by omega) after_semi) (more_send c e) (call_send c e) (ih hk _ rest (by omega))
  | ask x q e k ih =>
    rintro ⟨_, _, hf, hk⟩ n rest hn
    have hl := letToks_cost x false none
    have hc : cost (callToks q "ask".toList e.toks) = cost e.toks + 40 := callToks_cost q _ _
    simp only [Body.toks, List.append_assoc, List.cons_append, cost_append, cost_cons] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact let_plain (call_expr hf (by omega) after_semi) (more_ask x q e) (right_ask q e) rfl (ih hk _ rest (by omega))
  | poll x mu p i h k ih ih' =>
    rintro ⟨_, _, hi, hh, hk⟩ n rest hn
    have hl := letToks_cost x mu none
    have hc : cost (callToks p "poll".toList [.int i]) = 48 := rfl
    simp only [Body.toks, List.append_assoc, List.cons_append, cost_append, cost_cons] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact let_else (call_expr (e := .lit i) hi (by have : cost (Num.lit i).toks = 8 := rfl; omega) after_else)
      ((block_eq n _).trans (ih hh _ (k.toks ++ rest) (by omega))) rfl (right_poll p i) rfl (ih' hk _ rest (by omega))
  | ite c t k ih ih' =>
    rintro ⟨hc, ht, hk⟩ n rest hn
    simp only [Body.toks, List.append_assoc, List.cons_append, cost_append, cost_cons] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [if_eq, Cond.read hc (by omega) after_brace, ok_bind]
    dsimp only
    rw [c.cond_raw, ok_bind, block_eq, ih ht _ (k.toks ++ rest) (by omega), ok_bind]
    dsimp only
    split
    · rename_i h
      exact (no_else k rest _ h).elim
    · rw [ih' hk _ rest (by omega)]
      rfl
  | alt c t e k ih ih' ih'' =>
    rintro ⟨hc, ht, he, hk⟩ n rest hn
    simp only [Body.toks, List.append_assoc, List.cons_append, cost_append, cost_cons] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [if_eq, Cond.read hc (by omega) after_brace, ok_bind]
    dsimp only
    rw [c.cond_raw, ok_bind, block_eq, ih ht _ _ (by omega), ok_bind]
    show (pBlock (n + 1) (.mark "{" :: (e.toks ++ (k.toks ++ rest))) >>= fun e => pStatements (n + 1) e.2 >>= fun k =>
      (pure (.alt c t e.1 k.1, k.2) : Res (Body × List Tok))) = _
    rw [block_eq, ih' he _ (k.toks ++ rest) (by omega), ok_bind]
    dsimp only
    rw [ih'' hk _ rest (by omega)]
    rfl
  | loop c is m b k ih ih' =>
    rintro ⟨hc, his, hm, hb, hk⟩ n rest hn
    simp only [Body.toks, List.append_assoc, List.cons_append, cost_append, cost_cons] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h1 : ∀ ts, EndsExpr 5 (invToks is ++ .key "decreases" :: ts) := fun ts => by
      cases is with
      | nil => exact after_key (str_ne rfl)
      | cons _ _ => exact after_key (str_ne rfl)
    rw [while_eq, Cond.read hc (by omega) (h1 _), ok_bind]
    dsimp only
    rw [c.cond_raw, ok_bind, inv_read is _ his (by omega), ok_bind]
    dsimp only
    rw [takeKey_same, ok_bind]
    dsimp only
    rw [(m.read hm).expr (by omega) after_brace, ok_bind]
    dsimp only
    rw [m.num_raw, ok_bind, block_eq, ih hb _ (k.toks ++ rest) (by omega), ok_bind]
    dsimp only
    rw [ih' hk _ rest (by omega)]
    rfl
  | assert c k ih =>
    rintro ⟨hc, hk⟩ n rest hn
    simp only [Body.toks, List.append_assoc, List.cons_append, cost_append, cost_cons] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [assert_eq, Cond.read hc (by omega) after_semi, ok_bind]
    dsimp only
    rw [takeMark_same, ok_bind]
    dsimp only
    rw [c.cond_raw, ok_bind, ih hk _ rest (by omega)]
    rfl

/-! ## The declarations -/

theorem file_use (n : Nat) (h : Header) (ts : List Tok) :
    pFile (n + 4) false h (.key "use" :: .ident "std".toList :: .mark "." :: .ident memoryWord :: .mark ";" :: ts) =
      pFile (n + 3) false { h with uses := h.uses ++ [["std".toList, memoryWord]] } ts := rfl

theorem file_domain (n : Nat) (b : Bool) (h : Header) (d : Name × Nat) (ts : List Tok) :
    pFile (n + 12) b h (domainToks d ++ ts) = pFile (n + 11) true { h with domains := h.domains ++ [d] } ts := by
  have h1 : ("domain".toList == "domain".toList && isPublic (some "level".toList, .dot "public".toList) &&
      memoryWord == memoryWord) = true := rfl
  cases b <;>
    (show ((if ("domain".toList == "domain".toList && isPublic (some "level".toList, .dot "public".toList) &&
        memoryWord == memoryWord) = true then (.ok { h with domains := h.domains ++ [d] } : Res Header)
      else .error .notInModel) >>= fun h => pFile (n + 11) true h ts) = _; rw [if_pos h1]; rfl)

theorem file_party (n : Nat) (b : Bool) (h : Header) (p : Name) (ts : List Tok) :
    pFile (n + 12) b h (partyToks p ++ ts) = pFile (n + 11) true { h with parties := h.parties ++ [p] } ts := by
  have h1 : ("party".toList == "party".toList && isPublic (some "level".toList, .dot "public".toList)) = true := rfl
  cases b <;>
    (show ((if ("party".toList == "party".toList && isPublic (some "level".toList, .dot "public".toList)) = true
      then (.ok { h with parties := h.parties ++ [p] } : Res Header) else .error .notInModel) >>= fun h =>
        pFile (n + 11) true h ts) = _; rw [if_pos h1]; rfl)

theorem file_link (n : Nat) (b : Bool) (h : Header) (l : Link) (ts : List Tok) :
    pFile (n + 12) b h (linkToks l ++ ts) = pFile (n + 11) true { h with links := h.links ++ [l] } ts := by
  obtain ⟨x, q, p⟩ := l
  cases b <;> cases q <;> rfl

end Gabbro.Core.Lang.M0a
