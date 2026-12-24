module

public import Core.Lang.M0a.Proofs.Parse.Program

/-
  The compiler turns the source text of a written program in order into its core text.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The declarations of one kind, read one after the other. -/
theorem decls_read {α : Type} {f : α → List Tok} {g : Header → List α → Header} (h0 : ∀ h, g h [] = h)
    (hg : ∀ h a l, g (g h [a]) l = g h (a :: l)) (hf : ∀ a n h ts, pFile (n + 12) h (f a ++ ts) =
      pFile (n + 11) (g h [a]) ts) (hc : ∀ a, 8 ≤ cost (f a)) :
    ∀ (l : List α) (n : Nat) (h : Header) (ts : List Tok), cost (l.flatMap f) + 11 ≤ n →
      ∃ m, n ≤ m + cost (l.flatMap f) ∧ pFile n h (l.flatMap f ++ ts) = pFile m (g h l) ts := by
  intro l
  induction l with
  | nil => exact fun n h ts _ => ⟨n, Nat.le_add_right _ _, by rw [h0]; rfl⟩
  | cons a l ih =>
    intro n h ts hn
    have h1 := hc a
    rw [List.flatMap_cons, cost_append] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
    obtain ⟨m, h2, h3⟩ := ih (n + 11) (g h [a]) ts (by omega)
    exact ⟨m, by omega, by rw [List.append_assoc, hf, h3, hg]⟩

/-- The entry and its body. -/
theorem file_fn (n : Nat) (h : Header) (x d : Name) (ts : List Tok) :
    pFile (n + 16) h (.key "fn" :: .ident x :: .mark "(" :: .mark ")" :: .key "on" :: .ident "start".toList ::
      .mark "(" :: .ident "domain".toList :: .mark ":" :: .ident d :: .mark ")" :: .mark "{" :: ts) =
    (pStatements (n + 14) ts >>= fun z =>
      need z.2.isEmpty .syntaxError >>= fun _ =>
      need ("start".toList == "start".toList && "domain".toList == "domain".toList) .notInModel >>= fun _ =>
      pure ⟨h.domains, h.parties, h.links, x, d, z.1, h.items⟩) := rfl

/-- The parser reads a written program back from its tokens. -/
theorem file_read {p : Prog} (hp : p.Fits) {n : Nat} (hn : cost p.toks + 16 ≤ n) :
    pFile n {} p.toks = .ok p := by
  have hd : ∀ d : Name × Nat, 8 ≤ cost (domainToks d) := fun _ => Nat.le_of_ble_eq_true rfl
  have hx : ∀ x : Name, 8 ≤ cost (partyToks x) := fun _ => Nat.le_of_ble_eq_true rfl
  have hl : ∀ l : Link, 8 ≤ cost (linkToks l) := fun l => by
    obtain ⟨x, q, y⟩ := l
    cases q <;> exact Nat.le_of_ble_eq_true rfl
  have h0 : ∃ m, cost (p.domains.flatMap domainToks ++ (p.parties.flatMap partyToks ++ (p.links.flatMap linkToks ++
      (.key "fn" :: .ident p.entry :: .mark "(" :: .mark ")" :: .key "on" :: .ident "start".toList :: .mark "(" ::
        .ident "domain".toList :: .mark ":" :: .ident p.home :: .mark ")" :: .mark "{" :: p.body.toks)))) + 11 ≤ m ∧
      pFile n {} p.toks = pFile m {}
        (p.domains.flatMap domainToks ++ (p.parties.flatMap partyToks ++ (p.links.flatMap linkToks ++
      (.key "fn" :: .ident p.entry :: .mark "(" :: .mark ")" :: .key "on" :: .ident "start".toList :: .mark "(" ::
        .ident "domain".toList :: .mark ":" :: .ident p.home :: .mark ")" :: .mark "{" :: p.body.toks)))) := by
    rw [Prog.toks] at hn ⊢
    exact ⟨n, by simp only [cost_append] at hn ⊢; omega, rfl⟩
  obtain ⟨m, h1, h2⟩ := h0
  simp only [cost_append, cost_cons] at h1
  rw [h2]
  obtain ⟨m₁, h3, h4⟩ := decls_read (g := fun h l => { h with domains := h.domains ++ l })
    (fun h => by simp only [List.append_nil]) (fun h a l => by simp only [List.append_assoc]; rfl)
    (fun a n h ts => file_domain n h a ts) hd p.domains m {} _ (by omega)
  rw [h4]
  obtain ⟨m₂, h5, h6⟩ := decls_read (g := fun h l => { h with parties := h.parties ++ l })
    (fun h => by simp only [List.append_nil]) (fun h a l => by simp only [List.append_assoc]; rfl)
    (fun a n h ts => file_party n h a ts) hx p.parties m₁ _ _ (by omega)
  rw [h6]
  obtain ⟨m₃, h7, h8⟩ := decls_read (g := fun h l => { h with links := h.links ++ l })
    (fun h => by simp only [List.append_nil]) (fun h a l => by simp only [List.append_assoc]; rfl)
    (fun a n h ts => file_link n h a ts) hl p.links m₂ _ _ (by omega)
  rw [h8]
  obtain ⟨m₃, rfl⟩ : ∃ k, m₃ = k + 16 := ⟨m₃ - 16, by omega⟩
  have h9 := p.body.read hp.body (m₃ + 14) [] (by omega)
  rw [List.append_nil] at h9
  rw [file_fn, h9, ok_bind]
  obtain ⟨_, _, _, _, _, _, its⟩ := p
  obtain rfl : its = [] := hp.items
  rfl

/-- The parser reads a written program back from its source text. -/
theorem parse_source {p : Prog} (hp : p.Fits) : parse p.source.toList = .ok p := by
  rw [parse, Prog.source, String.toList_ofList, lex_render (Prog.goods hp), ok_bind]
  exact file_read hp (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl)) 16)

/-- The compiler turns the source text of a written program in order into its core text. -/
theorem compile_source {p : Prog} (hf : p.Fits) (hp : p.Accepted) : compile p.source = .ok p.text := by
  have h1 : p.text.toList.length ≤ textLimit := hp.short
  have h2 : need (decide (p.text.toList.length ≤ textLimit)) .textTooLong = .ok () := by rw [decide_eq_true h1]; rfl
  rw [compile, parse_source hf, ok_bind, hp.accept, ok_bind, hp.staged, h2]
  rfl

theorem name_one {c : Char} (h1 : isLetter c = true) (h2 : reserved.contains (String.ofList [c]) = false) :
    NameOk [c] := ⟨c, [], rfl, h1, rfl, h2⟩

theorem Prog.asker_fits : asker.Fits where
  domains := by
    intro d hd
    rw [List.mem_singleton.mp hd]
    exact ⟨name_one rfl rfl, Nat.le_of_ble_eq_true rfl⟩
  parties := by
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact name_one rfl rfl
  links := by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨name_one rfl rfl, name_one rfl rfl⟩
    · rw [List.mem_singleton.mp hl]
      exact ⟨name_one rfl rfl, name_one rfl rfl⟩
  entry := name_one rfl rfl
  home := name_one rfl rfl
  items := rfl
  body := ⟨name_one rfl rfl, name_one rfl rfl, Nat.le_of_ble_eq_true rfl, name_one rfl rfl, name_one rfl rfl,
    Nat.le_of_ble_eq_true rfl, trivial, name_one rfl rfl, name_one rfl rfl, trivial⟩

end Gabbro.Core.Lang.M0a
