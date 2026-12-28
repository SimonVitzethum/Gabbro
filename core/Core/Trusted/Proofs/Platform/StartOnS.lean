module

public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Proofs.Platform.Start

/-!
  The start of A that matches a start of S (`Goal.CodeModel.initOn`): a start the goal admits, the empty start where the
  host left zeros, and every content of the durable region is one some host leaves.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

theorem pow_eq (a n : Nat) : a ^ n = Nat.pow a n := rfl

/-- The first `n` digits of `v` to the base `b`, each at its place, and the rest at the next place are `v`. -/
theorem digits_sum (v b n : Nat) : ((List.range n).map fun k => v / Nat.pow b k % b * Nat.pow b k).sum +
    v / Nat.pow b n * Nat.pow b n = v := by
  induction n with
  | zero => exact (Nat.zero_add _).trans ((Nat.mul_one _).trans (Nat.div_one v))
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Nat.add_assoc]
    refine Eq.trans (congrArg _ ?_) ih
    show v / Nat.pow b n % b * Nat.pow b n + v / (Nat.pow b n * b) * (Nat.pow b n * b) = v / Nat.pow b n * Nat.pow b n
    rw [← Nat.div_div_eq_div_mul]
    generalize v / Nat.pow b n = q
    generalize Nat.pow b n = p
    rw [Nat.mul_comm p b, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm _ b, Nat.mod_add_div]

/-- Eight bytes of a word, little-endian, read back as the word. -/
theorem read64_digits {m : S.Bytes} {v l : Nat} (hb : ∀ k, k < 8 → m (8 * l + k) = v / Nat.pow 256 k % 256)
    (hv : v < Nat.pow 256 8) : S.read64 m (8 * l) = v := by
  have h := digits_sum v 256 8
  rw [Nat.div_eq_of_lt hv, Nat.zero_mul, Nat.add_zero] at h
  refine Eq.trans (congrArg List.sum (List.map_congr_left fun k hk => ?_)) h
  show m (8 * l + k) % 256 * Nat.pow 256 k = _
  rw [hb k (List.mem_range.mp hk), Nat.mod_mod]

/-- Eight bytes hold a word. -/
theorem word_in_bytes {v : Nat} (hv : v < 2 ^ 64) : v < Nat.pow 256 8 := by
  rw [← pow_eq, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  exact hv

theorem word_index (l k : Nat) (hk : k < 8) : (8 * l + k) / 8 = l ∧ (8 * l + k) % 8 = k :=
  ⟨by rw [Nat.mul_add_div (Nat.succ_pos 7), Nat.div_eq_of_lt hk, Nat.add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]⟩

theorem in_bytes {b n l k : Nat} (hk : k < 8) (h : b ≤ l ∧ l < b + n) :
    8 * b ≤ 8 * l + k ∧ 8 * l + k < 8 * b + 8 * n := by
  refine ⟨(Nat.mul_le_mul_left 8 h.1).trans (Nat.le_add_right _ _), ?_⟩
  rw [← Nat.mul_add]
  exact (Nat.add_lt_add_left hk (8 * l)).trans_le (Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt h.2))

/-- The start of A with any words in its durable region is a start the goal states its legs from. -/
theorem initFrom_admissible (M : CodeModel) (p : String) (w : Loc → Nat) :
    AdmissibleStart (M.initFrom p w).ref ∧ (M.initFrom p w).ref.dom = M.initDom p ∧
      (M.initFrom p w).ref.durRegion = durableOfText p := by
  refine ⟨⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩, rfl, rfl⟩
  all_goals
    funext l
    show (if (State.empty (M.initDom p) (durableOfText p)).inDurable l then w l else 0) =
      if (State.empty (M.initDom p) (durableOfText p)).inDurable l then
        (if (State.empty (M.initDom p) (durableOfText p)).inDurable l then w l else 0) else 0
    split <;> rfl

/-- So is the start that matches a start of S. -/
theorem initOn_admissible (M : CodeModel) (p : String) (s₀ : S.SState) :
    AdmissibleStart (M.initOn p s₀).ref ∧ (M.initOn p s₀).ref.dom = M.initDom p ∧
      (M.initOn p s₀).ref.durRegion = durableOfText p := initFrom_admissible M p _

/-- With zero contents it is the empty start. -/
theorem initFrom_zero (M : CodeModel) (p : String) : M.initFrom p (fun _ => 0) = M.init p := by
  unfold CodeModel.initFrom
  rw [State.at_zero]
  rfl

/-- Where the host left zeros, the program starts on A as in `CodeModel.init`. -/
theorem initOn_zero (M : CodeModel) (p : String) {os : S.Os} (h : ∀ a, os.startDurable a = 0) :
    M.initOn p (S.SState.start os) = M.init p := by
  rw [← initFrom_zero M p]
  refine congrArg (M.initFrom p) (funext fun l => ?_)
  have h0 : ∀ a, (S.SState.start os).durable a = 0 := fun a => by
    show (if os.persistent a then os.startDurable a % 256 else 0) = 0
    rw [h a]
    split <;> rfl
  exact read64_digits (v := 0) (fun k _ => by rw [h0, Nat.zero_div]) (word_in_bytes (Nat.pow_pos Nat.zero_lt_two))

/-- Every content of the durable region is left there by some host that keeps the contract. -/
theorem contents_realised (M : CodeModel) (p : String) {os : S.Os} (h : S.OsOk (M.scontract p) os) (w : Loc → Nat)
    (hw : ∀ l, w l < 2 ^ 64) :
    ∃ os' : S.Os, S.OsOk (M.scontract p) os' ∧ M.initOn p (S.SState.start os') = M.initFrom p w := by
  refine ⟨{ os with startDurable := fun a => w (a / 8) / Nat.pow 256 (a % 8) }, { h with }, ?_⟩
  have hin : ∀ l, (State.empty (M.initDom p) (durableOfText p)).inDurable l = true →
      S.read64 (S.SState.start { os with startDurable := fun a => w (a / 8) / Nat.pow 256 (a % 8) }).durable (8 * l) =
        w l := by
    intro l hl
    have hb : ∀ k, k < 8 → (S.SState.start { os with startDurable := fun a => w (a / 8) / Nat.pow 256 (a % 8) }).durable
        (8 * l + k) = w l / Nat.pow 256 k % 256 := by
      intro k hk
      show (if os.persistent (8 * l + k) then w ((8 * l + k) / 8) / Nat.pow 256 ((8 * l + k) % 8) % 256 else 0) = _
      rw [h.persists, (word_index l k hk).1, (word_index l k hk).2]
      refine if_pos ?_
      change (match durableOfText p with
        | some (b, n) => decide (b ≤ l ∧ l < b + n)
        | none => false) = true at hl
      change (match durableOfText p with
        | some (b, n) => decide (8 * b ≤ 8 * l + k ∧ 8 * l + k < 8 * b + 8 * n)
        | none => false) = true
      cases hd : durableOfText p with
      | none => rw [hd] at hl; cases hl
      | some r =>
        obtain ⟨b, n⟩ := r
        rw [hd] at hl
        rw [decide_eq_true_eq] at hl ⊢
        exact in_bytes hk hl
    exact read64_digits hb (word_in_bytes (hw l))
  have hfun : (fun l => if (State.empty (M.initDom p) (durableOfText p)).inDurable l then
      S.read64 (S.SState.start { os with startDurable := fun a => w (a / 8) / Nat.pow 256 (a % 8) }).durable (8 * l)
      else 0) = fun l => if (State.empty (M.initDom p) (durableOfText p)).inDurable l then w l else 0 := by
    funext l
    split
    · next hl => exact hin l hl
    · rfl
  unfold CodeModel.initOn CodeModel.initFrom State.at
  rw [hfun]

end Gabbro.Core.Goal
