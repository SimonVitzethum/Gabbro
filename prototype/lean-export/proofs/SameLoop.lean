import SameState
/-! # A loop over all variables and one over those that it writes go the same way -/
open Spec Prog Source Means Runs

namespace Same
section
variable {K V : Type} [DecidableEq K] (T B : Means.Store K V → List V)

/-- How a block ends, where `T` are the variables of the loop and `B` what the caller gets back. -/
def flowOf : Done K V → Gab'.Flow (List V) (List V) (List V)
  | .go σ => .go (T σ)
  | .stop σ => .stop (T σ)
  | .again σ => .again (T σ)
  | .ret v σ => .ret (v :: B σ)
  | .lost => .ret []

/-- It does not leave a loop that stands around it. -/
def Passes : Done K V → Prop
  | .stop _ | .again _ => False
  | _ => True

omit [DecidableEq K] in
theorem repeated_passes {m : Means.Store K V → Int} {c : Means.Store K V → Bool} {f : Means.Store K V → Done K V}
    (ρ : Means.Store K V) : Passes (repeated m c f ρ) := by
  unfold repeated
  split
  case isFalse => trivial
  case isTrue =>
    split
    case h_1 σ e | h_2 σ e =>
      split
      case isTrue => exact repeated_passes σ
      case isFalse => trivial
    case h_3 σ e => trivial
    case h_4 x h1 h2 h3 =>
      generalize f ρ = y at h1 h2 h3
      cases y <;> first | trivial | exact absurd rfl (h2 _) | exact absurd rfl (h3 _)
termination_by (m ρ).toNat

omit [DecidableEq K] in
theorem through_passes {α : Type} {f : α → Means.Store K V → Done K V} : ∀ (xs : List α) (ρ : Means.Store K V), Passes (through f xs ρ)
  | [], ρ => trivial
  | x :: xs, ρ => by
    unfold through
    split
    case h_1 σ e | h_2 σ e => exact through_passes xs σ
    case h_3 σ e => trivial
    case h_4 _ h1 h2 h3 =>
      generalize f x ρ = y at h1 h2 h3
      cases y <;> first | trivial | exact absurd rfl (h2 _) | exact absurd rfl (h3 _)

variable {T B}
variable {C : K → Prop} {σ0 : Means.Store K V}

theorem loop_same {m : Means.Store K V → Int} {c : Means.Store K V → Bool} {f : Means.Store K V → Done K V}
    {m' : List V → Int} {c' : List V → Bool} {f' : List V → Gab'.Flow (List V) (List V) (List V)}
    (hm : ∀ σ, Keeps C σ0 σ → m' (T σ) = m σ) (hc : ∀ σ, Keeps C σ0 σ → c' (T σ) = c σ)
    (hf : ∀ σ, Keeps C σ0 σ → f σ ≠ .lost → f' (T σ) = flowOf T B (f σ)) (hk : ∀ σ, Every (Keeps C σ) (f σ)) (σ : Means.Store K V)
    (h : Keeps C σ0 σ) (hl : repeated m c f σ ≠ .lost) : (Gab'.loop (T σ) m' c' f' : Gab'.Flow _ (List V) _) = flowOf T B (repeated m c f σ) := by
  have h1 := hf σ h
  have h2 := hk σ
  unfold repeated at hl ⊢; unfold Gab'.loop
  rw [hc σ h, hm σ h]
  split
  case isFalse => rfl
  case isTrue hb =>
    rw [ite_eq_left hb] at hl
    generalize f σ = y at h1 h2 hl ⊢
    cases y with
    | go τ | again τ =>
      rw [h1 fun e => nomatch e]
      have h3 := h.trans h2
      dsimp only [flowOf] at hl ⊢
      rw [hm τ h3]
      split
      case isTrue hd => rw [ite_eq_left hd] at hl; exact loop_same hm hc hf hk τ h3 hl
      case isFalse hd => rw [ite_eq_right hd] at hl; exact absurd rfl hl
    | stop τ => rw [h1 fun e => nomatch e]; rfl
    | ret v τ => rw [h1 fun e => nomatch e]; rfl
    | lost => exact absurd rfl hl
termination_by (m σ).toNat

theorem while_same {m : Means.Store K V → Int} {c : Means.Store K V → Bool} {f : Means.Store K V → Done K V}
    {m' : List V → Int} {c' : List V → Bool} {f' : List V → List V}
    (hm : ∀ σ, Keeps C σ0 σ → m' (T σ) = m σ) (hc : ∀ σ, Keeps C σ0 σ → c' (T σ) = c σ) (hg : ∀ σ, Goes (f σ))
    (hf : ∀ σ τ, Keeps C σ0 σ → f σ = .go τ → f' (T σ) = T τ) (hk : ∀ σ, Every (Keeps C σ) (f σ)) (σ : Means.Store K V)
    (h : Keeps C σ0 σ) (hl : repeated m c f σ ≠ .lost) : ∃ τ, repeated m c f σ = .go τ ∧ Gab'.while (T σ) m' c' f' = T τ := by
  have h1 := hf σ
  have h2 := hk σ
  have h0 := hg σ
  unfold repeated at hl ⊢; unfold Gab'.while
  rw [hc σ h, hm σ h]
  split
  case isFalse => exact ⟨σ, rfl, rfl⟩
  case isTrue hb =>
    rw [ite_eq_left hb] at hl
    generalize f σ = y at h0 h1 h2 hl ⊢
    cases y with
    | go τ =>
      rw [h1 τ h rfl]
      have h3 := h.trans h2
      dsimp only at hl ⊢
      rw [hm τ h3]
      split
      case isTrue hd => rw [ite_eq_left hd] at hl; exact while_same hm hc hg hf hk τ h3 hl
      case isFalse hd => rw [ite_eq_right hd] at hl; exact absurd rfl hl
    | lost => exact absurd rfl hl
    | _ => exact h0.elim
termination_by (m σ).toNat

theorem everyFlow_same {α : Type} {f : α → Means.Store K V → Done K V} {f' : α → List V → Gab'.Flow (List V) (List V) (List V)}
    (hf : ∀ x σ, Keeps C σ0 σ → f x σ ≠ .lost → f' x (T σ) = flowOf T B (f x σ)) (hk : ∀ x σ, Every (Keeps C σ) (f x σ)) :
    ∀ (xs : List α) (σ : Means.Store K V), Keeps C σ0 σ → through f xs σ ≠ .lost →
      (Gab'.everyFlow xs (T σ) f' : Gab'.Flow _ (List V) _) = flowOf T B (through f xs σ)
  | [], σ, _, _ => rfl
  | x :: xs, σ, h, hl => by
    have h1 := hf x σ h
    have h2 := hk x σ
    unfold through at hl ⊢; unfold Gab'.everyFlow
    generalize f x σ = y at h1 h2 hl ⊢
    cases y with
    | go τ | again τ => rw [h1 fun e => nomatch e]; exact everyFlow_same hf hk xs τ (h.trans h2) hl
    | stop τ => rw [h1 fun e => nomatch e]; rfl
    | ret v τ => rw [h1 fun e => nomatch e]; rfl
    | lost => exact absurd rfl hl

theorem every_same {α : Type} {f : α → Means.Store K V → Done K V} {f' : α → List V → List V} (hg : ∀ x σ, Goes (f x σ))
    (hf : ∀ x σ τ, Keeps C σ0 σ → f x σ = .go τ → f' x (T σ) = T τ) (hk : ∀ x σ, Every (Keeps C σ) (f x σ)) :
    ∀ (xs : List α) (σ : Means.Store K V), Keeps C σ0 σ → through f xs σ ≠ .lost → ∃ τ, through f xs σ = .go τ ∧ Gab'.every xs (T σ) f' = T τ
  | [], σ, _, _ => ⟨σ, rfl, rfl⟩
  | x :: xs, σ, h, hl => by
    have h1 := hf x σ
    have h2 := hk x σ
    have h0 := hg x σ
    unfold through at hl ⊢
    generalize f x σ = y at h0 h1 h2 hl ⊢
    cases y with
    | go τ =>
      show ∃ _, _ ∧ Gab'.every xs (f' x (T σ)) f' = _
      rw [h1 τ h rfl]; exact every_same hg hf hk xs τ (h.trans h2) hl
    | lost => exact absurd rfl hl
    | _ => exact h0.elim
end

/-- `a ..< b` one by one. -/
theorem range_next (n : Nat) (i : Int) :
    (List.range (n + 1)).map (fun k : Nat => i + (k : Int)) = i :: (List.range n).map fun k : Nat => (i + 1) + (k : Int) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · omega
  · exact List.map_congr_left fun k _ => by show i + ((k + 1 : Nat) : Int) = _; omega

theorem eachFlowN_every {σ τ ρ : Type} (f : Int → σ → Gab'.Flow σ σ ρ) : ∀ (n : Nat) (i : Int) (s : σ),
    (Gab'.eachFlowN n i s f : Gab'.Flow σ τ ρ) = Gab'.everyFlow ((List.range n).map fun k : Nat => i + (k : Int)) s f
  | 0, _, _ => rfl
  | n + 1, i, s => by
    rw [range_next]; unfold Gab'.eachFlowN Gab'.everyFlow
    split <;> first | exact eachFlowN_every f n _ _ | rfl
theorem eachN_every {σ : Type} (f : Int → σ → σ) : ∀ (n : Nat) (i : Int) (s : σ),
    Gab'.eachN n i s f = Gab'.every ((List.range n).map fun k : Nat => i + (k : Int)) s f
  | 0, _, _ => rfl
  | n + 1, i, s => by rw [range_next]; unfold Gab'.eachN; exact eachN_every f n _ _
theorem eachFlow_every {σ τ ρ : Type} (f : Int → σ → Gab'.Flow σ σ ρ) (a z : Int) (s : σ) :
    (Gab'.eachFlow a z s f : Gab'.Flow σ τ ρ) = Gab'.everyFlow (upTo a z) s f := eachFlowN_every f _ a s
theorem each_every {σ : Type} (f : Int → σ → σ) (a z : Int) (s : σ) : Gab'.each a z s f = Gab'.every (upTo a z) s f := eachN_every f _ a s
end Same
