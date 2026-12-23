module

public import Core.Lang.M0a.Proofs.Image.Regions.Walk
public import Core.Trusted.Platform.S.TraceOut

/-
  The labels of a thread that has written every register: no step of an image gives a value a label.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {τ : S.Taint} {img : S.SImage} {t : S.Thread} {s : S.SState}

/-- No label on the control of the thread, on what it stored, and on memory. -/
structure Unmarked (τ : S.Taint) : Prop where
  pcs : ∀ e ∈ τ.pcs 0, e.1 = 0
  buf : ∀ l ∈ τ.buf 0, l = 0
  mem : ∀ x, τ.mem x = 0
  dur : ∀ x, τ.dur x = 0
  shape : τ.shape = 0

/-- No label at all on what the thread has. -/
structure Blank (τ : S.Taint) : Prop extends Unmarked τ where
  reg : ∀ q, τ.reg 0 q = 0
  flag : τ.flag 0 = 0

theorem or_zero {a b : Nat} (ha : a = 0) (hb : b = 0) : a ||| b = 0 := by rw [ha, hb]; rfl

theorem fold_or {α : Type} (f : α → Nat) : ∀ {l : List α} {n : Nat}, n = 0 → (∀ x ∈ l, f x = 0) →
    l.foldl (fun n x => n ||| f x) n = 0
  | [], _, hn, _ => hn
  | _ :: l, _, hn, h => fold_or f (l := l) (or_zero hn (h _ List.mem_cons_self)) fun _ hx =>
      h _ (List.mem_cons_of_mem _ hx)

theorem pc_blank (h : ∀ e ∈ τ.pcs 0, e.1 = 0) : τ.pc 0 = 0 := fold_or Prod.fst rfl h

theorem Unmarked.byte (h : Unmarked τ) (x : Nat) : τ.byte t 0 x = 0 :=
  fold_or Prod.snd (h.mem x) fun _ hq => h.buf _ (List.of_mem_zip (List.mem_of_mem_filter hq)).2

theorem Unmarked.range (h : Unmarked τ) (a n : Nat) : τ.range t 0 a n = 0 := fold_or _ rfl fun _ _ => h.byte _
theorem Unmarked.word (h : Unmarked τ) (a : Nat) : τ.word t 0 a = 0 := fold_or _ rfl fun _ _ => h.byte _

theorem Blank.args (h : Blank τ) : τ.args 0 = 0 := fold_or _ (or_zero (pc_blank h.pcs) (h.reg _)) fun _ _ => h.reg _
theorem Blank.whole (h : Blank τ) : τ.whole 0 = 0 := fold_or _ (or_zero (pc_blank h.pcs) h.flag) fun _ _ => h.reg _
theorem Blank.argsBut (h : Blank τ) (j : Option Nat) : τ.argsBut 0 j = 0 :=
  fold_or _ (or_zero (pc_blank h.pcs) (h.reg _)) fun _ _ => h.reg _

/-- Stores without a label leave none. -/
theorem laid_blank : ∀ {bs : List (S.Pending × Nat)} {m : Nat → Nat}, (∀ q ∈ bs, q.2 = 0) → (∀ x, m x = 0) → ∀ x,
    bs.foldl (fun m q => fun x => if q.1.addr ≤ x ∧ x < q.1.addr + q.1.bytes.length then q.2 else m x) m x = 0
  | [], _, _, hm, x => hm x
  | _ :: l, _, h, hm, x => laid_blank (bs := l) (fun q hq => h q (List.mem_cons_of_mem _ hq)) (fun y => by
      dsimp only
      split
      · exact h _ List.mem_cons_self
      · exact hm y) x

theorem ite_blank {c : Prop} [Decidable c] {a b : Nat} (ha : a = 0) (hb : b = 0) : (if c then a else b) = 0 := by
  split
  · exact ha
  · exact hb

theorem snoc_blank {l : List Nat} {n : Nat} (h : ∀ x ∈ l, x = 0) (hn : n = 0) : ∀ x ∈ l ++ [n], x = 0 := fun x hx =>
  (List.mem_append.mp hx).elim (h x) fun hx => (List.mem_singleton.mp hx).trans hn

/-- A jump that is open again keeps its label. -/
theorem jump_blank {α : Type} {l : List (Nat × α)} {n : Nat} {a : α} {p p' : Nat × α → Bool} (h : ∀ e ∈ l, e.1 = 0)
    (hn : n = 0) : ∀ e ∈ (n ||| ((l.find? p).map Prod.fst).getD 0, a) :: l.filter p', e.1 = 0 := fun e he => by
  rcases List.mem_cons.mp he with rfl | he
  · refine or_zero hn ?_
    cases h1 : l.find? p with
    | none => rfl
    | some x => exact h x (List.mem_of_find?_eq_some h1)
  · exact h e (List.mem_of_mem_filter he)

/-- An instruction. -/
theorem Blank.exec (h : Blank τ) (ht : s.threads 0 = some t) {rip : Nat} {i : S.SInstr} (hc : img.code rip = some i)
    (hs : simple i = true) : Blank (S.Taint.step0 img τ (s, .exec 0 rip)) := by
  have hp : ∀ e ∈ (τ.pcs 0).filter (fun e => e.2.2.1 != some rip), e.1 = 0 := fun e he =>
    h.pcs e (List.mem_of_mem_filter he)
  have hpc : ∀ {τ' : S.Taint}, τ'.pcs 0 = (τ.pcs 0).filter (fun e => e.2.2.1 != some rip) → τ'.pc 0 = 0 := fun e =>
    pc_blank (by rw [e]; exact hp)
  have hr := h.reg
  have hf := h.flag
  have hw : ∀ {τ' : S.Taint} (a : Nat), τ'.buf = τ.buf → τ'.mem = τ.mem → τ'.word t 0 a = 0 := fun a e1 e2 =>
    fold_or _ rfl fun _ _ => fold_or Prod.snd ((congrFun e2 _).trans (h.mem _)) fun _ hq =>
      h.buf _ (e1 ▸ (List.of_mem_zip (List.mem_of_mem_filter hq)).2)
  cases i <;> first | cases hs | skip
  all_goals
    simp only [S.Taint.step0, ht, hc]
    refine ⟨⟨?_, ?_, h.mem, h.dur, or_zero h.shape ?_⟩, fun q => ?_, ?_⟩
  all_goals first
    | exact hp
    | exact h.buf
    | exact hr q
    | exact hf
    | (dsimp only; refine ite_blank ?_ (hr q); done)
    | skip
  all_goals try dsimp only
  all_goals repeat' first
    | exact hpc rfl
    | exact hf
    | exact hr _
    | exact hw _ rfl rfl
    | rfl
    | refine snoc_blank (l := τ.buf 0) h.buf ?_
    | refine jump_blank hp ?_
    | refine or_zero ?_ ?_
    | refine ite_blank ?_ ?_
    | split

end Gabbro.Core.Lang.M0a.OnS
