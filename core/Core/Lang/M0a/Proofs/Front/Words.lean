module

public import Core.Lang.M0a.Proofs.Goal.Words
public import Core.Lang.M0a.Proofs.Front.Header

/-
  Every number in the code of a program in order is a word.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

theorem lineOf_words {x : Extra} {k : KCode} (hx : x.on = true → x.Words) (hk : k.Words) : (lineOf x k).Words := by
  unfold lineOf
  split
  · rename_i h
    exact ⟨hx h, hk⟩
  · exact hk

theorem requireAll_words {k : KCode} (hk : k.Words) : ∀ {ps : List Nat},
    (∀ n ∈ ps, Thin.order.on = true → n < wordBound) → (requireAll ps k).Words
  | [], _ => hk
  | p :: _, h => lineOf_words (x := .require p) (fun ho => h p List.mem_cons_self (Bool.and_eq_true_iff.mp ho).1)
      (requireAll_words hk fun n hn => h n (List.mem_cons_of_mem _ hn))

theorem openLines_words {point : Name → Nat} {k : KCode} {N : Nat} (hN : Thin.order.on = true → N < wordBound)
    (hp : ∀ x, point x ≤ N) (hk : k.Words) : ∀ {l : List Static} {n : Nat}, n + l.length ≤ N + 1 →
    (openLines point n l k).Words
  | [], _, _ => hk
  | s :: l, n, h => by
    rw [List.length_cons] at h
    refine requireAll_words (lineOf_words (fun ho => ?_) (openLines_words hN hp hk (by omega))) fun m hm ho => ?_
    · exact Nat.lt_of_le_of_lt (by omega) (hN (Bool.and_eq_true_iff.mp ho).1)
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
      exact Nat.lt_of_le_of_lt (hp x) (hN ho)

theorem lineOf_length (x : Extra) (k : KCode) : k.lines.length ≤ (lineOf x k).lines.length := by
  unfold lineOf
  split
  · exact Nat.le_succ _
  · exact Nat.le_refl _

theorem requireAll_length (k : KCode) : ∀ ps : List Nat, k.lines.length ≤ (requireAll ps k).lines.length
  | [] => Nat.le_refl _
  | p :: ps => (requireAll_length k ps).trans (lineOf_length (.require p) _)

/-- Each static variable takes a line of the code. -/
theorem openLines_length (ho : Thin.order.on = true) (point : Name → Nat) (k : KCode) : ∀ (l : List Static) (n : Nat),
    l.length ≤ (openLines point n l k).lines.length
  | [], _ => Nat.zero_le _
  | s :: l, n => by
    refine Nat.le_trans ?_ (requireAll_length _ _)
    rw [lineOf, dif_pos (show (Extra.mark n).on = true from Bool.and_eq_true_iff.mpr ⟨ho, rfl⟩)]
    exact Nat.succ_le_succ (openLines_length ho point k l (n + 1))

theorem openLines_over (point : Name → Nat) (k : KCode) : ∀ (l : List Static) (n : Nat),
    k.lines.length ≤ (openLines point n l k).lines.length
  | [], _ => Nat.le_refl _
  | s :: l, n => ((openLines_over point k l (n + 1)).trans (lineOf_length (.mark n) _)).trans (requireAll_length _ _)

/-- Each lock takes a line of the code. -/
theorem placeAll_length (n : Nat) (k : KCode) : ∀ (ls : List (Nat × Nat)) (d : List Nat),
    ls.length ≤ (placeAll n ls d k).lines.length
  | [], _ => Nat.zero_le _
  | (l, v) :: ls, d => by
    have h1 := placeAll_length n k ls (d ++ [l])
    have h2 := lineOf_length (.allocL l (n + 1) n 0 0 l) (.set (n + 2) (KExpr.reg (n + 1)).isZero (.cond (n + 2)
      (.atom (.more (.unlock l) rfl) ((madeOf d).close n))
        (.set n (.lit 0) (.set (n + 2) (.lit v) (.atom (.store l n (n + 2))
        (.atom (.more (.unlock l) rfl) (placeAll n ls (d ++ [l]) k)))))))
    simp only [placeAll, KCode.lines, List.length_cons, List.length_append] at h2 ⊢
    omega

/-- The code of context `0` is no longer than a text may be. -/
theorem Prog.Ok.code_short {p : Prog} (hp : p.Ok) : p.code.lines.length ≤ textLimit := by
  have h2 := coreText_length p.headLines p.whole
  have h3 := hp.short
  rw [show p.text = coreText p.headLines p.whole from rfl] at h3
  have h4 : p.whole.lines.length = p.code.lines.length + (chain (p.crew.map p.crewCode)).lines.length := by
    rw [Prog.whole, lines_append, List.length_append]
    rfl
  omega

theorem textLimit_word : textLimit + 1 < wordBound := by
  have h : textLimit + 1 ≤ 32 * textLimit := by
    have h : 1 ≤ 31 * textLimit := Nat.mul_pos (Nat.succ_pos 30) (Nat.two_pow_pos _)
    rw [Nat.succ_mul 31, Nat.add_comm]
    exact Nat.add_le_add_right h textLimit
  exact Nat.lt_of_le_of_lt h textLimit_lt.2

theorem Prog.Ok.locks_short {p : Prog} (hp : p.Ok) : p.locks.length ≤ textLimit := by
  have h1 := placeAll_length (p.locks.length + 1) (p.linesOf p.number p.main) p.places []
  have h2 := openLines_over p.point (placeAll (p.locks.length + 1) p.places [] (p.linesOf p.number p.main)) p.statics 1
  have h3 := hp.code_short
  rw [Prog.code] at h3
  have h4 : p.places.length = p.locks.length := by
    rw [Prog.places, Prog.latches, List.length_map, ← List.length_map (f := Prod.fst), numbered_fst]
  omega

theorem Prog.Ok.lock_lt {p : Prog} (hp : p.Ok) {l : Nat} (h : l ∈ p.latches.map Prod.snd) : l < wordBound := by
  have h1 := (Prog.lock_bounds h).2
  have h2 := hp.locks_short
  have h3 := textLimit_word
  omega

/-- The number of a channel, a question, a lock or a context is a word. -/
theorem Prog.Ok.number_lt {p : Prog} (hp : p.Ok) (x : Name) : p.number x < wordBound := by
  have h1 : (p.links.map Link.name).findIdx (· == x) ≤ p.links.length := by
    have := List.findIdx_le_length (xs := p.links.map Link.name) (p := (· == x))
    rwa [List.length_map] at this
  have h2 : (p.body.started.map Prod.fst).findIdx (· == x) ≤ p.crew.length := by
    have := List.findIdx_le_length (xs := p.body.started.map Prod.fst) (p := (· == x))
    rw [List.length_map] at this
    rwa [Prog.crew, List.length_map]
  have h3 := hp.parts_short
  show p.numberOf x < _
  have h4 := textLimit_word
  rw [Prog.numberOf, Prog.firstStarted]
  split
  · omega
  · split
    · rename_i hf
      exact hp.lock_lt (List.mem_map_of_mem (List.mem_of_find?_eq_some hf))
    · omega

theorem Prog.Ok.statics_short {p : Prog} (hp : p.Ok) (ho : Thin.order.on = true) : p.statics.length + 1 < wordBound :=
    by
  have h1 := openLines_length ho p.point (placeAll (p.locks.length + 1) p.places [] (p.linesOf p.number p.main))
    p.statics 1
  have h2 := hp.code_short
  have h3 := textLimit_word
  rw [← Prog.code] at h1
  omega

theorem placeAll_words {n : Nat} {k : KCode} (hk : k.Words) : ∀ {ls : List (Nat × Nat)} {d : List Nat},
    (∀ x ∈ ls, x.1 < wordBound ∧ x.2 < wordBound) → (∀ l ∈ d, l < wordBound) → (placeAll n ls d k).Words
  | [], _, _, _ => hk
  | (l, v) :: ls, d, h, hd => by
    obtain ⟨h1, h2⟩ := h _ List.mem_cons_self
    refine ⟨⟨h1, h1⟩, lit_one, lineOf_words (fun _ => ⟨lit_zero, Nat.zero_le _, h1⟩)
      ⟨⟨trivial, lit_zero⟩, ⟨h1, ?_⟩, lit_zero, h2,
      trivial, h1, placeAll_words hk (fun x hx => h x (List.mem_cons_of_mem _ hx)) fun i hi => ?_⟩⟩
    · exact close_ind (Q := KCode.Words) ⟨trivial, trivial⟩ (fun _ _ h => ⟨lit_zero, h⟩)
        (fun l hl _ h => ⟨⟨hd l hl, hd l hl⟩, trivial, hd l hl, h⟩) fun _ _ _ h => ⟨trivial, h⟩
    · rcases List.mem_append.mp hi with hi | hi
      · exact hd i hi
      · rw [List.mem_singleton.mp hi]
        exact h1

theorem pickAll_words {n N : Nat} {k : KCode} (hk : k.Words) (hN : N < wordBound) : ∀ {ls : List Nat} {i : Nat},
    i + ls.length ≤ N → (pickAll n i ls k).Words
  | [], _, _ => hk
  | _ :: ls, i, h => by
    rw [List.length_cons] at h
    exact ⟨Nat.lt_of_le_of_lt (by omega) hN, trivial, pickAll_words hk hN (by omega)⟩

theorem Prog.gifts_length (p : Prog) (b : Body) : (p.giftsOf b).length ≤ p.locks.length := by
  rw [Prog.giftsOf, List.length_map, ← congrArg List.length (numbered_fst 1 p.locks), List.length_map]
  exact List.length_filter_le _ _

/-- Every number in the code of a context is a word. -/
theorem Prog.Ok.codeWords {p : Prog} (hp : p.Ok) {c : Ctx} (hc : c ∈ p.contexts) : (p.codeOf c).Words := by
  obtain ⟨_, _, h, _⟩ := hp.contextChecked hc
  have hn : ∀ x, p.numberAt c x < wordBound := by
    rw [Prog.numberAt]
    split <;> exact hp.number_lt
  have hd : ∀ l ∈ (p.numberAt c).drops, l < wordBound := by
    rw [Prog.numberAt]
    split
    · exact fun _ hl => hp.lock_lt hl
    · exact nofun
  have h1 : (p.linesOf (p.numberAt c) (p.bodyOf c)).Words :=
    KCode.Words.app (Body.low_words hn hd _ h [] p.base) ⟨trivial, trivial⟩
  by_cases h0 : c = 0
  · subst h0
    rw [p.codeOf_zero, Prog.code]
    rw [p.bodyOf_zero, p.numberAt_zero] at h1
    refine openLines_words hp.statics_short (fun x => ?_) (placeAll_words (d := []) h1 (fun x hx => ?_) nofun)
      (by omega)
    rotate_left
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨hp.lock_lt (List.mem_map_of_mem hy), hp.ordered.values _ (Prog.latch_decl hy)⟩
    have := List.findIdx_le_length (xs := p.statics.map Static.name) (p := (· == x))
    rw [List.length_map] at this
    exact Nat.succ_le_succ this
  · rw [Prog.codeOf, if_neg h0]
    rw [Prog.numberAt, if_neg h0] at h1
    have h2 : (requireAll ((List.range p.statics.length).map (· + 1)) (p.linesOf (p.crewNumber (p.bodyOf c))
        (p.bodyOf c))).Words := requireAll_words h1 fun n hn ho => by
      have := mem_numbers hn
      exact Nat.lt_of_le_of_lt (by omega) (hp.statics_short ho)
    rw [Prog.crewCode]
    unfold pickLines
    split
    · exact h2
    · refine ⟨⟨lit_zero, lit_zero⟩, pickAll_words (N := p.locks.length) ?_ ?_ ?_⟩
      · exact ⟨lit_zero, h2⟩
      · have h3 := hp.locks_short
        have h4 := textLimit_word
        omega
      · rw [Nat.zero_add]
        exact p.gifts_length _

theorem chain_words : ∀ {ks : List KCode}, (∀ k ∈ ks, k.Words) → (chain ks).Words
  | [], _ => trivial
  | k :: _, h => (h k List.mem_cons_self).app (chain_words fun k hk => h k (List.mem_cons_of_mem _ hk))

/-- Every number in the code of a program in order is a word. -/
theorem Prog.Ok.words {p : Prog} (hp : p.Ok) : p.whole.Words := by
  rw [p.whole_eq]
  refine chain_words fun k hk => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
  exact hp.codeWords hc

end Gabbro.Core.Lang.M0a
