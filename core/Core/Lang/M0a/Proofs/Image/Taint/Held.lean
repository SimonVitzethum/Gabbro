module

public import Core.Lang.M0a.Proofs.Image.Taint.Labels

/-
  The answers a step of an image hands on: what the thread has after an instruction or a call depends on answers it
  depended on before, and on the one the call brought.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {τ : S.Taint} {img : S.SImage} {t : S.Thread} {s : S.SState} {C D : Nat × Nat → Prop} {e : S.SEv}
  {l l' : List (Nat × Nat)}

/-- Every answer in the list is one of `C`. -/
abbrev Of (C : Nat × Nat → Prop) (l : List (Nat × Nat)) : Prop := ∀ a ∈ l, C a

theorem of_nil : Of C [] := nofun
theorem of_app (h : Of C l) (h' : Of C l') : Of C (l ++ l') := fun a ha => (List.mem_append.mp ha).elim (h a) (h' a)
theorem of_flat {α : Type} {f : α → List (Nat × Nat)} {l : List α} (h : ∀ x ∈ l, Of C (f x)) : Of C (l.flatMap f) :=
  fun a ha => let ⟨x, h1, h2⟩ := List.mem_flatMap.mp ha; h x h1 a h2

/-- Every answer the thread, its buffer, memory or the memory shape depends on is one of `C`. -/
structure Held (C : Nat × Nat → Prop) (τ : S.Taint) : Prop where
  ans : ∀ q, Of C (τ.ans 0 q)
  flag : Of C (τ.flagAns 0)
  pcs : ∀ e ∈ τ.pcs 0, Of C e.2.1
  buf : ∀ l ∈ τ.bufAns 0, Of C l
  mem : ∀ x, Of C (τ.memAns x)
  shape : Of C τ.shapeAns

theorem Held.mono (h : Held C τ) (hC : ∀ a, C a → D a) : Held D τ :=
  ⟨fun q a ha => hC a (h.ans q a ha), fun a ha => hC a (h.flag a ha), fun e he a ha => hC a (h.pcs e he a ha),
    fun l hl a ha => hC a (h.buf l hl a ha), fun x a ha => hC a (h.mem x a ha), fun a ha => hC a (h.shape a ha)⟩

theorem pc_held (h : ∀ e ∈ τ.pcs 0, Of C e.2.1) : Of C (τ.pcAns 0) := of_flat h
theorem Held.args (h : Held C τ) : Of C (τ.argsAns 0) := of_app (of_flat fun _ _ => h.ans _) (pc_held h.pcs)
theorem Held.whole (h : Held C τ) : Of C (τ.wholeAns 0) :=
  of_app (of_app (of_flat fun _ _ => h.ans _) h.flag) (pc_held h.pcs)

/-- The last store over an address, or what was there. -/
theorem last_held {p : S.Pending × List (Nat × Nat) → Bool} : ∀ {bs : List (S.Pending × List (Nat × Nat))}
    {n : List (Nat × Nat)}, (∀ q ∈ bs, Of C q.2) → Of C n → Of C ((bs.filter p).foldl (fun _ q => q.2) n) := by
  intro bs n h hn
  have : ∀ {bs : List (S.Pending × List (Nat × Nat))} {n : List (Nat × Nat)}, (∀ q ∈ bs, Of C q.2) → Of C n →
      Of C (bs.foldl (fun _ q => q.2) n) := fun {bs} => by
    induction bs with
    | nil => exact fun _ hn => hn
    | cons b bs ih => exact fun h _ => ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) (h b List.mem_cons_self)
  exact this (fun q hq => h q (List.mem_of_mem_filter hq)) hn

theorem byte_held (hb : ∀ l ∈ τ.bufAns 0, Of C l) (hm : ∀ x, Of C (τ.memAns x)) (x : Nat) : Of C (τ.byteAns t 0 x) :=
  last_held (fun q hq => hb _ (List.of_mem_zip hq).2) (hm x)

theorem Held.range (h : Held C τ) (a n : Nat) : Of C (τ.rangeAns t 0 a n) := of_flat fun _ _ => byte_held h.buf h.mem _
theorem Held.word (h : Held C τ) (a : Nat) : Of C (τ.wordAns t 0 a) := of_flat fun _ _ => byte_held h.buf h.mem _

theorem laid_held : ∀ {bs : List (S.Pending × List (Nat × Nat))} {m : Nat → List (Nat × Nat)},
    (∀ q ∈ bs, Of C q.2) → (∀ x, Of C (m x)) → ∀ x,
    Of C (bs.foldl (fun m q => fun x => if q.1.addr ≤ x ∧ x < q.1.addr + q.1.bytes.length then q.2 else m x) m x)
  | [], _, _, hm, x => hm x
  | _ :: l, _, h, hm, x => laid_held (bs := l) (fun q hq => h q (List.mem_cons_of_mem _ hq)) (fun y => by
      dsimp only
      split
      · exact h _ List.mem_cons_self
      · exact hm y) x

theorem snoc_held {L : List (List (Nat × Nat))} (h : ∀ x ∈ L, Of C x) (hn : Of C l) : ∀ x ∈ L ++ [l], Of C x :=
  fun x hx => (List.mem_append.mp hx).elim (h x) fun hx => List.mem_singleton.mp hx ▸ hn

theorem jump_held {α : Type} {L : List (Nat × List (Nat × Nat) × α)} {n : Nat} {a : α}
    {p : Nat × List (Nat × Nat) × α → Bool} (h : ∀ e ∈ L, Of C e.2.1) (hn : Of C l) :
    ∀ e ∈ (n, l, a) :: L.filter p, Of C e.2.1 := fun e he => by
  rcases List.mem_cons.mp he with rfl | he
  · exact hn
  · exact h e (List.mem_of_mem_filter he)

/-- An instruction. -/
theorem Held.exec (h : Held C τ) (ht : s.threads 0 = some t) {rip : Nat} {i : S.SInstr} (hc : img.code rip = some i)
    (hs : simple i = true) : Held C (S.Taint.step0 img τ (s, .exec 0 rip)) ∧
      (S.Taint.step0 img τ (s, .exec 0 rip)).taken = τ.taken := by
  have hp : ∀ e ∈ (τ.pcs 0).filter (fun e => e.2.2.1 != some rip), Of C e.2.1 := fun e he =>
    h.pcs e (List.mem_of_mem_filter he)
  have hpc : ∀ {τ' : S.Taint}, τ'.pcs 0 = (τ.pcs 0).filter (fun e => e.2.2.1 != some rip) → Of C (τ'.pcAns 0) :=
    fun e => pc_held (by rw [e]; exact hp)
  have hr := h.ans
  have hf := h.flag
  have hw : ∀ {τ' : S.Taint} (a : Nat), τ'.bufAns = τ.bufAns → τ'.memAns = τ.memAns → Of C (τ'.wordAns t 0 a) :=
    fun a e1 e2 => of_flat fun _ _ => byte_held (by rw [e1]; exact h.buf) (by rw [e2]; exact h.mem) _
  cases i <;> first | cases hs | skip
  all_goals
    simp only [S.Taint.step0, ht, hc]
    refine ⟨⟨fun q => ?_, ?_, ?_, ?_, h.mem, of_app h.shape ?_⟩, by trivial⟩
  all_goals first
    | exact hp
    | exact h.buf
    | exact hr q
    | exact hf
    | skip
  all_goals try dsimp only
  all_goals repeat' first
    | exact hpc rfl
    | exact hf
    | exact hr _
    | exact hw _ rfl rfl
    | exact of_nil
    | refine snoc_held (L := τ.bufAns 0) h.buf ?_
    | exact jump_held hp hf
    | refine of_app ?_ ?_
    | split

/-- A step the thread does not see. -/
theorem Held.still (h : Held C τ) (he : Still e) : Held C (S.Taint.step0 img τ (s, e)) ∧
    (S.Taint.step0 img τ (s, e)).taken = τ.taken := by
  cases e <;> first | cases he; done | skip
  case drain k p =>
    obtain rfl : k = 0 := he
    refine ⟨⟨h.ans, h.flag, h.pcs, fun l hl => h.buf l (List.mem_of_mem_tail hl), fun x => ?_, h.shape⟩, rfl⟩
    show Of C (if _ then _ else _)
    split
    · cases hb : τ.bufAns 0 with
      | nil => exact of_nil
      | cons a l => exact h.buf a (hb ▸ List.mem_cons_self)
    · exact h.mem x
  case spec k sc obs =>
    show Held C (if _ then _ else _) ∧ (if _ then _ else _ : S.Taint).taken = _
    split
    · exact ⟨⟨h.ans, h.flag, h.pcs, h.buf, h.mem, h.shape⟩, rfl⟩
    · exact ⟨h, rfl⟩
  all_goals exact ⟨⟨h.ans, h.flag, h.pcs, h.buf, h.mem, h.shape⟩, rfl⟩

/-- An answered call. -/
theorem Held.called (h : Held C τ) (ht : s.threads 0 = some t) (n r : Nat) (args : List Nat)
    (hq : ∀ q, img.io.input n args = some q → C (q, τ.now)) :
    Held C (S.Taint.step0 img τ (s, .call 0 n args r [])) := by
  have hz : ∀ q ∈ t.buf.zip (τ.bufAns 0), Of C q.2 := fun q hq => h.buf _ (List.of_mem_zip hq).2
  have hq : Of C ((img.io.input n args).map fun q => (q, τ.now)).toList := by
    cases h1 : img.io.input n args with
    | none => exact of_nil
    | some q => exact fun a ha => List.mem_singleton.mp ha ▸ hq q h1
  have hb : ∀ {t' : S.Thread} a len, Of C (τ.rangeAns t' 0 a len) := h.range
  have hs := h.shape
  have hr := h.ans
  have hf := h.flag
  have hp := pc_held h.pcs
  have ha := h.args
  have hw := h.whole
  simp only [S.Taint.step0, ht]
  refine ⟨fun q => ?_, ?_, ?_, ?_, fun x => ?_, ?_⟩
  rotate_left 2
  · dsimp only
    rw [ht]
    exact h.pcs
  · dsimp only
    rw [if_pos rfl]
    split
    · exact nofun
    · rw [show S.wordPendings [] = [] from rfl, List.map_nil, List.append_nil]
      exact h.buf
  · dsimp only
    cases img.io.maps n args r with
    | some x' =>
      dsimp only
      split
      · exact of_nil
      · exact laid_held hz h.mem x
    | none =>
      dsimp only
      split
      · exact laid_held hz h.mem x
      · exact h.mem x
  all_goals
    dsimp only
    repeat' first
      | exact hs
      | exact ha
      | exact hp
      | exact hw
      | exact hf
      | exact hq
      | exact hb _ _
      | exact hr _
      | exact of_nil
      | refine of_app ?_ ?_
      | split

/-- A look that finds nothing. -/
theorem Held.missed (h : Held C τ) : Held C (S.Taint.step0 img τ (s, .miss 0)) := by
  refine ⟨fun q => ?_, h.flag, h.pcs, h.buf, h.mem, h.shape⟩
  show Of C (if _ then _ else if _ then _ else if _ then _ else _)
  split
  · exact h.args
  · split
    · exact pc_held h.pcs
    · split
      · exact of_app h.flag (pc_held h.pcs)
      · exact h.ans q

/-- A start forgets every answer. -/
theorem held_begin (hD : img.decl.durable = none) : Held C (S.Taint.step0 img τ (s, .crash)) := by
  refine ⟨fun _ => of_nil, of_nil, nofun, nofun, fun x => ?_, of_nil⟩
  show Of C (S.Taint.memAnsCrash img τ.durAns x)
  rw [S.Taint.memAnsCrash, hD]
  exact of_nil

end Gabbro.Core.Lang.M0a.OnS
