module

public import Core.Lang.M0a.Proofs.Parse.Cond

/-
  What the parser makes of the right side of a `=` and of a call: the expressions that are no numbers, and the form each
  has.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- What the parsers of a name with its postfixes read is an expression. -/
theorem atom_expr {n : Nat} {ts rest : List Tok} {r : Raw}
    (h : (pPrimary (n + 1) ts >>= fun x => pPostfix (n + 1) x.1 x.2) = .ok (r, rest)) (hr : EndsExpr 5 rest) :
    pExpr (n + 6) ts = .ok (r, rest) := by
  have h1 : pConverted (n + 2) ts = .ok (r, rest) := by
    rw [converted_eq, h, ok_bind]
    dsimp only
    split
    · exact absurd rfl ((hr _ _ rfl).2.1 (by omega))
    · rfl
  have h2 : pTerm (n + 3) ts = .ok (r, rest) := by
    rw [pTerm, h1]
    exact times_end (hr.le (by omega))
  have h3 : pQuantity (n + 4) ts = .ok (r, rest) := by
    rw [pQuantity, h2]
    exact plus_end (hr.le (by omega))
  have h4 : pComparison (n + 5) ts = .ok (r, rest) := by
    rw [pComparison, h3]
    cases rest with
    | nil => rfl
    | cons t ts =>
      cases t with
      | mark m => simp only [ok_bind, (hr _ ts rfl).2.2.2.2.1 (by omega) m rfl, pure_ok]
      | _ => rfl
  rw [pExpr, h4]
  exact conj_end hr

theorem name_expr {x : Name} {n : Nat} {rest : List Tok} (hn : 6 ≤ n) (hr : EndsExpr 5 rest) :
    pExpr n (.ident x :: rest) = .ok (.name x, rest) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  exact atom_expr (postfix_end (hr.le (by omega))) hr

/-- `a[e]` -/
theorem index_expr {a : Name} {e : Num} (hf : e.Fits) {n : Nat} {rest : List Tok} (hn : cost e.toks + 14 ≤ n)
    (hr : EndsExpr 5 rest) : pExpr n (.ident a :: .mark "[" :: (e.toks ++ .mark "]" :: rest)) =
      .ok (.index (.name a) e.raw, rest) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  refine atom_expr (n := n + 1) ?_ hr
  show pPostfix (n + 2) (.name a) (.mark "[" :: (e.toks ++ .mark "]" :: rest)) = _
  rw [index_eq, (e.read hf).expr (by omega) after_square, ok_bind]
  dsimp only
  rw [takeMark_same]
  exact postfix_end (hr.le (by omega))

/-- `x.f(e)` -/
theorem call_expr {x f : Name} {e : Num} (hf : e.Fits) {n : Nat} {rest : List Tok}
    (hn : cost e.toks + 16 ≤ n) (hr : EndsExpr 5 rest) : pExpr n (callToks x f e.toks ++ rest) =
      .ok (.call (.field (.name x) f) [(none, e.raw)], rest) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have h : callToks x f e.toks ++ rest =
      .ident x :: .mark "." :: .ident f :: .mark "(" :: (e.toks ++ .mark ")" :: rest) := by
    rw [callToks, List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.append_assoc]; rfl
  rw [h]
  refine atom_expr (n := n + 1) ?_ hr
  show pPostfix (n + 1) (.field (.name x) f) (.mark "(" :: (e.toks ++ .mark ")" :: rest)) = _
  exact call_read hf (by omega) (hr.le (by omega))

/-- `a.free()` -/
theorem free_expr {x f : Name} {n : Nat} {rest : List Tok} (hn : 9 ≤ n) (hr : EndsExpr 5 rest) :
    pExpr n (.ident x :: .mark "." :: .ident f :: .mark "(" :: .mark ")" :: rest) =
      .ok (.call (.field (.name x) f) [], rest) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  refine atom_expr (n := n + 2) ?_ hr
  exact postfix_end (hr.le (by omega))

/-- `memory.allocate_slice::[u64](e)` -/
theorem alloc_expr {x f u : Name} {e : Num} (hf : e.Fits) {n : Nat} {rest : List Tok}
    (hn : cost e.toks + 17 ≤ n) (hr : EndsExpr 5 rest) :
    pExpr n (.ident x :: .mark "." :: .ident f :: .mark "::" :: .mark "[" :: .ident u :: .mark "]" :: .mark "(" ::
      (e.toks ++ .mark ")" :: rest)) = .ok (.call (.inst (.field (.name x) f) (.mk u [])) [(none, e.raw)], rest) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  refine atom_expr (n := n + 2) ?_ hr
  show pPostfix (n + 1) (.inst (.field (.name x) f) (.mk u [])) (.mark "(" :: (e.toks ++ .mark ")" :: rest)) = _
  exact call_read hf (by omega) (hr.le (by omega))

theorem Num.right_raw (e : Num) : e.raw.right = .ok (.num e) := by
  have h := e.num_raw
  cases e <;> (show (Raw.num _ >>= fun x => (pure (.num x) : Res Right)) = _; rw [h]; rfl)

theorem right_load (a : Name) (e : Num) : (Raw.index (.name a) e.raw).right = .ok (.load a e) := by
  rw [Raw.right, e.num_raw]; rfl

theorem right_ask (q : Name) (e : Num) :
    (Raw.call (.field (.name q) "ask".toList) [(none, e.raw)]).right = .ok (.ask q e) := by
  have h := e.num_raw
  cases e <;> (show (if ("ask".toList == "ask".toList) = true then
    (Raw.num _ >>= fun x => (pure (.ask q x) : Res Right)) else _) = _; rw [if_pos (beq_self_eq_true _), h]; rfl)

theorem right_poll (p : Name) (n : Nat) :
    (Raw.call (.field (.name p) "poll".toList) [(none, .int n)]).right = .ok (.poll p n) := by
  have h : ("poll".toList == "ask".toList) = false := rfl
  rw [Raw.right, h, if_neg nofun, if_pos (beq_self_eq_true _)]

theorem right_alloc (e : Num) : (Raw.call (.inst (.field (.name memoryWord) "allocate_slice".toList)
    (.mk "u64".toList [])) [(none, e.raw)]).right = .ok (.alloc e) := by
  have h : (memoryWord == memoryWord && "allocate_slice".toList == "allocate_slice".toList) = true := by
    rw [beq_self_eq_true, beq_self_eq_true]; rfl
  rw [Raw.right, beq_self_eq_true, e.num_raw]
  · rfl
  · exact h

theorem call_free (a : Name) : callForm (.call (.field (.name a) "free".toList) []) = .ok (.free a) := by
  rw [callForm, if_pos (beq_self_eq_true _)]

theorem call_send (c : Name) (e : Num) : callForm (.call (.field (.name c) "send".toList) [(none, e.raw)]) =
    .ok (.send c e) := by
  rw [callForm, if_pos (beq_self_eq_true _), e.num_raw]; rfl

theorem more_num (x : Name) (e : Num) (h : Option Body) : letMore x e.raw h = none := by cases e <;> rfl

theorem more_ask (x q : Name) (e : Num) :
    letMore x (.call (.field (.name q) "ask".toList) [(none, e.raw)]) none = none := by
  cases e <;> exact if_neg (Bool.eq_false_iff.mp rfl)

theorem more_send (c : Name) (e : Num) :
    callMore (.call (.field (.name c) "send".toList) [(none, e.raw)]) = none := by
  cases e <;> exact if_neg (Bool.eq_false_iff.mp rfl)

theorem form_num (x : Name) (e : Num) : setForm (.name x) e.raw = .ok (.setNum x e) := by
  rw [setForm, e.right_raw]; rfl

theorem form_load (x a : Name) (e : Num) : setForm (.name x) (.index (.name a) e.raw) = .ok (.setLoad x a e) := by
  rw [setForm, right_load]; rfl

theorem form_store (a : Name) (e v : Num) : setForm (.index (.name a) e.raw) v.raw = .ok (.store a e v) := by
  rw [setForm, e.num_raw, v.num_raw]; rfl

theorem let_num (x : Name) (mu : Bool) (t : Option Ty) (e : Num) :
    letForm x mu (t.map fun t => .mk t.word []) (.num e) none = .ok (.letNum x mu t e) := by
  cases t with
  | none => rfl
  | some t => cases t <;> rfl

end Gabbro.Core.Lang.M0a
