module

public import Core.Lang.M0a.Proofs.Image.Taint.Labels
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Marks

/-
  Labels next to several threads: where no buffer, no word of memory and nothing of a thread has a label, no step of
  the thread gives one, and it leaves the labels of the other threads as they are.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {τ τ' : S.Taint} {img : S.SImage} {t : S.Thread} {s : S.SState} {k j rip : Nat} {i : S.SInstr}

/-- Nothing buffered, no word of memory and no mapping has a label. -/
structure Stainless (τ : S.Taint) : Prop where
  buf : ∀ k, ∀ l ∈ τ.buf k, l = 0
  mem : ∀ x, τ.mem x = 0
  dur : ∀ x, τ.dur x = 0
  shape : τ.shape = 0

/-- Nothing in the registers, the flags and the control of thread `k` has a label. -/
structure Spotless (τ : S.Taint) (k : Nat) : Prop where
  pcs : ∀ e ∈ τ.pcs k, e.1 = 0
  reg : ∀ q, τ.reg k q = 0
  flag : τ.flag k = 0

/-- The labels of thread `j` are the same. -/
structure Unstirred (τ τ' : S.Taint) (j : Nat) : Prop where
  pcs : τ'.pcs j = τ.pcs j
  reg : ∀ q, τ'.reg j q = τ.reg j q
  flag : τ'.flag j = τ.flag j

theorem Unstirred.refl : Unstirred τ τ j := ⟨rfl, fun _ => rfl, rfl⟩

theorem Spotless.unstirred (h : Spotless τ j) (hu : Unstirred τ τ' j) : Spotless τ' j :=
  ⟨by rw [hu.pcs]; exact h.pcs, fun q => (hu.reg q).trans (h.reg q), hu.flag.trans h.flag⟩

theorem pc_spotless (h : ∀ e ∈ τ.pcs k, e.1 = 0) : τ.pc k = 0 := fold_or Prod.fst rfl h

theorem Stainless.byte (h : Stainless τ) (x : Nat) : τ.byte t k x = 0 :=
  fold_or Prod.snd (h.mem x) fun _ hq => h.buf k _ (List.of_mem_zip (List.mem_of_mem_filter hq)).2

theorem Stainless.range (h : Stainless τ) (a n : Nat) : τ.range t k a n = 0 := fold_or _ rfl fun _ _ => h.byte _
theorem Stainless.word (h : Stainless τ) (a : Nat) : τ.word t k a = 0 := fold_or _ rfl fun _ _ => h.byte _

theorem Spotless.args (h : Spotless τ k) : τ.args k = 0 :=
  fold_or _ (or_zero (pc_spotless h.pcs) (h.reg _)) fun _ _ => h.reg _
theorem Spotless.whole (h : Spotless τ k) : τ.whole k = 0 :=
  fold_or _ (or_zero (pc_spotless h.pcs) h.flag) fun _ _ => h.reg _
theorem Spotless.argsBut (h : Spotless τ k) (j : Option Nat) : τ.argsBut k j = 0 :=
  fold_or _ (or_zero (pc_spotless h.pcs) (h.reg _)) fun _ _ => h.reg _

theorem snoc_at {f : Nat → List Nat} {n : Nat} (h : ∀ k, ∀ l ∈ f k, l = 0) (hn : n = 0) :
    ∀ j, ∀ l ∈ (if j = k then f k ++ [n] else f j), l = 0 := fun j => by
  split
  · exact snoc_blank (h k) hn
  · exact h j

theorem self_blank {α : Type} {l m : List (Nat × α)} (h : ∀ e ∈ l, e.1 = 0) :
    ∀ e ∈ (if k = k then l else m), e.1 = 0 := by rwa [if_pos rfl]

theorem else_and {α : Sort _} {c : Prop} [Decidable c] {a b : α} (hj : j ≠ k) : (if j = k ∧ c then a else b) = b :=
  if_neg fun h => hj h.1

/-- An instruction. -/
theorem Spotless.exec (h : Spotless τ k) (M : Stainless τ) (ht : s.threads k = some t) (hc : img.code rip = some i)
    (hs : dry i = true) :
    Stainless (S.Taint.step0 img τ (s, .exec k rip)) ∧ Spotless (S.Taint.step0 img τ (s, .exec k rip)) k := by
  have hp : ∀ e ∈ (τ.pcs k).filter (fun e => e.2.2.1 != some rip), e.1 = 0 := fun e he =>
    h.pcs e (List.mem_of_mem_filter he)
  have hpc : ∀ {τ' : S.Taint}, τ'.pcs k = (τ.pcs k).filter (fun e => e.2.2.1 != some rip) → τ'.pc k = 0 := fun e =>
    pc_spotless (by rw [e]; exact hp)
  have hr := h.reg
  have hf := h.flag
  have hb := M.buf
  have hm := M.mem
  have hw : ∀ {τ' : S.Taint} (a : Nat), τ'.buf = τ.buf → τ'.mem = τ.mem → τ'.word t k a = 0 := fun a e1 e2 =>
    fold_or _ rfl fun _ _ => fold_or Prod.snd ((congrFun e2 _).trans (hm _)) fun _ hq =>
      hb k _ (e1 ▸ (List.of_mem_zip (List.mem_of_mem_filter hq)).2)
  have hps : ∀ e ∈ (if k = k then (τ.pcs k).filter (fun e => e.2.2.1 != some rip) else τ.pcs k), e.1 = 0 := by
    rw [if_pos rfl]
    exact hp
  cases i <;> first | cases hs | skip
  case locked o m r =>
    have hown : ∀ {n}, n = 0 → (o.srcs r).foldl (fun l q => l ||| τ.reg k q) n = 0 := fun hn =>
      fold_or _ hn fun _ _ => hr _
    simp only [S.Taint.step0, ht, hc]
    refine ⟨⟨hb, fun x => ?_, M.dur, or_zero M.shape ?_⟩, ⟨hps, fun q => ?_, ?_⟩⟩
    all_goals try dsimp only
    all_goals try cases o.out r <;> dsimp only [Option.elim]
    all_goals repeat' first
      | exact hpc rfl
      | exact hpc (if_pos rfl)
      | exact hf
      | exact hr _
      | exact hm _
      | exact hw _ rfl rfl
      | rfl
      | refine hown ?_
      | refine or_zero ?_ ?_
      | refine ite_blank ?_ ?_
      | split
  all_goals
    simp only [S.Taint.step0, ht, hc]
    refine ⟨⟨?_, hm, M.dur, or_zero M.shape ?_⟩, ⟨?_, fun q => ?_, ?_⟩⟩
  all_goals first
    | exact hb
    | exact hr q
    | exact hf
    | exact hps
    | skip
  all_goals try dsimp only
  all_goals repeat' first
    | exact hpc (if_pos rfl)
    | exact hf
    | exact hr _
    | exact hw _ rfl rfl
    | rfl
    | refine self_blank (jump_blank hps ?_)
    | refine jump_blank hp ?_
    | refine jump_blank h.pcs ?_
    | refine snoc_at hb ?_
    | refine or_zero ?_ ?_
    | refine ite_blank ?_ ?_
    | rw [if_pos rfl]
    | split

/-- An instruction of thread `k` leaves the labels of the others. -/
theorem exec_unstirred (hj : j ≠ k) : Unstirred τ (S.Taint.step0 img τ (s, .exec k rip)) j := by
  rw [S.Taint.step0]
  split
  · next t i _ _ =>
    cases i <;> refine ⟨?_, fun q => ?_, ?_⟩ <;> dsimp only <;> first
      | rfl
      | exact if_neg hj
      | exact else_and hj
      | exact (else_and hj).trans (else_and hj)
      | (cases S.LockOp.out _ _ <;> first | rfl | exact else_and hj)
      | (split <;> first | rfl | exact if_neg hj)
      | exact (if_neg hj).trans (if_neg hj)
  · exact .refl

end Gabbro.Core.Lang.M0a.OnS
