module

public import Core.Lang.M0a.Proofs.Parse.Right

/-
  The parser of statements reads the tokens of a block back.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- What `let` does with the right side it read. -/
def letRest (n : Nat) (x : Name) (mu : Bool) (t : Option RawTy) (z : Raw × List Tok) : Res (Body × List Tok) := do
  let (h, ts) ← match z.2 with
    | .key "else" :: ts' => do
      let (h, ts') ← pBlock n ts'
      pure (some h, ts')
    | _ => do
      let (_, ts') ← takeMark ";" z.2
      pure (none, ts')
  let f ← match mu, t, letMore x z.1 h with
    | false, none, some f => f
    | _, _, _ => do letForm x mu t (← z.1.right) h
  let (k, ts) ← pStatements n ts
  return (f k, ts)

theorem let_eq (n : Nat) (x : Name) (mu : Bool) (t : Option Ty) (rest : List Tok) :
    pStatements (n + 2) (letToks x mu t ++ rest) =
      (pExpr (n + 1) rest >>= letRest (n + 1) x mu (t.map fun t => .mk t.word [])) := by
  cases mu <;> cases t <;> (rw [letToks]; show (pExpr (n + 1) rest >>= _) = _; rfl)

theorem let_plain {n : Nat} {x : Name} {mu : Bool} {t : Option Ty} {rest ts out : List Tok} {r : Raw} {R : Right}
    {f : Body → Body} {k : Body} (h1 : pExpr (n + 1) rest = .ok (r, .mark ";" :: ts))
    (hm : letMore x r none = none) (h2 : r.right = .ok R)
    (h3 : letForm x mu (t.map fun t => .mk t.word []) R none = .ok f) (h4 : pStatements (n + 1) ts = .ok (k, out)) :
    pStatements (n + 2) (letToks x mu t ++ rest) = .ok (f k, out) := by
  rw [let_eq, h1, ok_bind, letRest]
  generalize t.map _ = u at h3 ⊢
  cases mu <;> cases u <;> simp only [takeMark_same, hm, h2, h3, h4, ok_bind, pure_ok]

theorem let_else {n : Nat} {x : Name} {mu : Bool} {t : Option Ty} {rest ts ts' out : List Tok} {r : Raw} {R : Right}
    {f : Body → Body} {h k : Body} (h1 : pExpr (n + 1) rest = .ok (r, .key "else" :: ts))
    (h0 : pBlock (n + 1) ts = .ok (h, ts')) (hm : letMore x r (some h) = none)
    (h2 : r.right = .ok R)
    (h3 : letForm x mu (t.map fun t => .mk t.word []) R (some h) = .ok f)
    (h4 : pStatements (n + 1) ts' = .ok (k, out)) :
    pStatements (n + 2) (letToks x mu t ++ rest) = .ok (f k, out) := by
  rw [let_eq, h1, ok_bind, letRest]
  generalize t.map _ = u at h3 ⊢
  cases mu <;> cases u <;> simp only [h0, hm, h2, h3, h4, ok_bind, pure_ok]

theorem assign_stmt {n : Nat} {x : Name} {ts ts₁ ts₂ out : List Tok} {l r : Raw} {f : Body → Body} {k : Body}
    (h1 : pExpr n (.ident x :: ts) = .ok (l, .mark "=" :: ts₁)) (h2 : pExpr n ts₁ = .ok (r, .mark ";" :: ts₂))
    (h3 : setForm l r = .ok f) (h4 : pStatements n ts₂ = .ok (k, out)) :
    pStatements (n + 1) (.ident x :: ts) = .ok (f k, out) := by
  show (pExpr n (.ident x :: ts) >>= fun z => _) = _
  rw [h1, ok_bind]
  simp only [h2, h3, h4, ok_bind, pure_ok, takeMark_same]

theorem call_stmt {n : Nat} {x : Name} {ts ts₂ out : List Tok} {l : Raw} {f : Body → Body} {k : Body}
    (h1 : pExpr n (.ident x :: ts) = .ok (l, .mark ";" :: ts₂)) (hm : callMore l = none)
    (h3 : callForm l = .ok f)
    (h4 : pStatements n ts₂ = .ok (k, out)) : pStatements (n + 1) (.ident x :: ts) = .ok (f k, out) := by
  show (pExpr n (.ident x :: ts) >>= fun z => _) = _
  rw [h1, ok_bind]
  simp only [hm, h3, h4, ok_bind, pure_ok, takeMark_same, Option.getD]
  rfl

theorem block_eq (n : Nat) (ts : List Tok) : pBlock (n + 1) (.mark "{" :: ts) = pStatements n ts := by
  rw [pBlock, takeMark_same]; rfl

theorem ret_eq (n : Nat) (rest : List Tok) :
    pStatements (n + 1) (.key "return" :: .mark ";" :: .mark "}" :: rest) = .ok (.ret, rest) := rfl

theorem if_eq (n : Nat) (ts : List Tok) : pStatements (n + 1) (.key "if" :: ts) = (pExpr n ts >>= fun z =>
    z.1.cond >>= fun c => pBlock n z.2 >>= fun y => match y.2 with
      | .key "else" :: ts => pBlock n ts >>= fun e => pStatements n e.2 >>= fun k => pure (.alt c y.1 e.1 k.1, k.2)
      | _ => pStatements n y.2 >>= fun k => pure (.ite c y.1 k.1, k.2)) := rfl

theorem while_eq (n : Nat) (ts : List Tok) : pStatements (n + 1) (.key "while" :: ts) = (pExpr n ts >>= fun z =>
    z.1.cond >>= fun c => pInvariants n z.2 >>= fun i => takeKey "decreases" i.2 >>= fun d => pExpr n d.2 >>= fun m =>
    m.1.num >>= fun e => pBlock n m.2 >>= fun b => pStatements n b.2 >>= fun k =>
    pure (.loop c i.1 e b.1 k.1, k.2)) := rfl

theorem assert_eq (n : Nat) (ts : List Tok) : pStatements (n + 1) (.key "assert" :: ts) = (pExpr n ts >>= fun z =>
    takeMark ";" z.2 >>= fun y => z.1.cond >>= fun c => pStatements n y.2 >>= fun k =>
    pure (.assert c k.1, k.2)) := rfl

theorem no_else (b : Body) (rest ts : List Tok) : b.toks ++ rest = .key "else" :: ts → False := by
  have hl : ∀ (x : Name) (mu : Bool) (t : Option Ty) (r : List Tok), letToks x mu t ++ r = .key "else" :: ts → False
      := by
    intro x mu t r h
    exact absurd (Tok.key.inj (List.cons.inj h).1) (str_ne rfl)
  have hk : ∀ {w : String} {r : List Tok}, w ≠ "else" → (.key w :: r : List Tok) = .key "else" :: ts → False := by
    intro w r hw h
    exact hw (Tok.key.inj (List.cons.inj h).1)
  have hm : ∀ {m : String} {r : List Tok}, (.mark m :: r : List Tok) = .key "else" :: ts → False := nofun
  have hi : ∀ {x : Name} {r : List Tok}, (.ident x :: r : List Tok) = .key "else" :: ts → False := nofun
  cases b <;> intro h <;> first
    | (exact (Form.off _ (by assumption)).elim)
    | exact hm h
    | exact hi h
    | exact hl _ _ _ _ (by rw [Body.toks, List.append_assoc] at h; exact h)
    | exact hk (str_ne rfl) h

theorem inv_read {rest : List Tok} : ∀ (is : List Cond) (n : Nat), (∀ i ∈ is, i.Fits) → cost (invToks is) + 1 ≤ n →
    pInvariants n (invToks is ++ .key "decreases" :: rest) = .ok (is, .key "decreases" :: rest) := by
  intro is
  induction is with
  | nil =>
    intro n _ hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rfl
  | cons i is ih =>
    intro n hf hn
    have h1 : invToks (i :: is) = .key "invariant" :: (i.toks ++ invToks is) := by
      rw [invToks, List.flatMap_cons, List.cons_append]; rfl
    rw [h1, cost_cons, cost_append] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h2 : EndsExpr 5 (invToks is ++ .key "decreases" :: rest) := by
      cases is with
      | nil => exact after_key (str_ne rfl)
      | cons _ _ => exact after_key (str_ne rfl)
    rw [h1, List.cons_append, List.append_assoc, pInvariants, Cond.read (hf i List.mem_cons_self) (by omega) h2,
        ok_bind]
    dsimp only
    rw [i.cond_raw, ok_bind, ih n (fun d h => hf d (List.mem_cons_of_mem _ h)) (by omega)]
    rfl

theorem letToks_cost (x : Name) (mu : Bool) (t : Option Ty) : 24 ≤ cost (letToks x mu t) := by
  cases mu <;> cases t <;> exact Nat.le_of_ble_eq_true rfl

theorem callToks_cost (x f : Name) (e : List Tok) : cost (callToks x f e) = cost e + 40 := by
  rw [callToks, cost_cons, cost_cons, cost_cons, cost_cons, cost_append, show cost [Tok.mark ")"] = 8 from rfl]

end Gabbro.Core.Lang.M0a
