import Gab
/-!
# What holds after a block

`x.wp G S A R`: where the block runs on `G` holds for its value, where it stops the loop `S`, where it goes on with the
next pass `A`, and where the function gives something `R`. One rule for each form of the preamble.
-/
namespace Gab'

variable {α β σ τ ρ ε : Type}

def Flow.wp (x : Flow α σ ρ) (G : α → Prop) (S A : σ → Prop) (R : ρ → Prop) : Prop :=
  match x with
  | .go a => G a | .stop s => S s | .again s => A s | .ret r => R r

section
variable {G : α → Prop} {S A : σ → Prop} {R : ρ → Prop}

theorem wp_go {a : α} : (Flow.go a : Flow α σ ρ).wp G S A R ↔ G a := Iff.rfl
theorem wp_stop {s : σ} : (Flow.stop s : Flow α σ ρ).wp G S A R ↔ S s := Iff.rfl
theorem wp_again {s : σ} : (Flow.again s : Flow α σ ρ).wp G S A R ↔ A s := Iff.rfl
theorem wp_ret {r : ρ} : (Flow.ret r : Flow α σ ρ).wp G S A R ↔ R r := Iff.rfl

theorem wp_next {x : Flow β σ ρ} {f : β → Flow α σ ρ} :
    (next x f).wp G S A R ↔ x.wp (fun b => (f b).wp G S A R) S A R := by
  cases x <;> exact Iff.rfl

theorem wp_must {x : Except ε β} {g : ε → Flow α σ ρ} {f : β → Flow α σ ρ} :
    (must x g f).wp G S A R ↔ (∀ e, x = .error e → (g e).wp G S A R) ∧ (∀ b, x = .ok b → (f b).wp G S A R) := by
  cases x with
  | error e => exact ⟨fun h => ⟨fun _ h' => (by cases h'; exact h), fun _ h' => (by cases h')⟩, fun h => h.1 e rfl⟩
  | ok b => exact ⟨fun h => ⟨fun _ h' => (by cases h'), fun _ h' => (by cases h'; exact h)⟩, fun h => h.2 b rfl⟩

theorem wp_must_ok {b : β} {g : ε → Flow α σ ρ} {f : β → Flow α σ ρ} :
    (must (.ok b) g f).wp G S A R ↔ (f b).wp G S A R := Iff.rfl

theorem wp_ite {c : Prop} [Decidable c] {x y : Flow α σ ρ} :
    (if c then x else y).wp G S A R ↔ (c → x.wp G S A R) ∧ (¬c → y.wp G S A R) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact ⟨fun k => ⟨fun _ => k, fun n => absurd h n⟩, fun k => k.1 h⟩
  · rw [ite_eq_right h]; exact ⟨fun k => ⟨fun p => absurd p h, fun _ => k⟩, fun k => k.2 h⟩

theorem Flow.wp_mono {x : Flow α σ ρ} {G' : α → Prop} {S' A' : σ → Prop} {R' : ρ → Prop} (h : x.wp G S A R)
    (g : ∀ a, G a → G' a) (s : ∀ a, S a → S' a) (n : ∀ a, A a → A' a) (r : ∀ a, R a → R' a) : x.wp G' S' A' R' := by
  cases x with
  | go a => exact g a h
  | stop a => exact s a h
  | again a => exact n a h
  | ret a => exact r a h

/-- What holds behind a part of a block that nothing else leaves, and then what follows from it. -/
theorem wp_join {x : Flow α σ ρ} (P : α → Prop) (h : x.wp P (fun _ => False) (fun _ => False) R)
    (g : ∀ a, P a → G a) : x.wp G S A R := Flow.wp_mono h g (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h)
end

/-- What a function gives. -/
theorem body_of {x : Flow Empty Empty ρ} {Q : ρ → Prop} (h : x.wp Empty.elim Empty.elim Empty.elim Q) : Q (body x) := by
  match x, h with
  | .ret r, h => exact h
  | .go a, h => exact a.elim
  | .stop a, h => exact a.elim
  | .again a, h => exact a.elim

/-- What stands behind a loop only sees what the loop owes. -/
theorem next_of {α β σ ρ : Type} {x : Flow β σ ρ} {f : β → Flow α σ ρ} {G : α → Prop} {S A : σ → Prop} {R : ρ → Prop}
    (I : β → Prop) (h : x.wp I S A R) (k : ∀ b, I b → (f b).wp G S A R) : (next x f).wp G S A R := by
  cases x with
  | go b => exact k b h
  | _ => exact h

/-- A loop: `I` holds before each pass, and the measure falls. -/
theorem loop_wp {s : σ} {m : σ → Int} {c : σ → Bool} {f : σ → Flow σ σ ρ} {G : σ → Prop} {S A : τ → Prop}
    {R : ρ → Prop} (I : σ → Prop) (h0 : I s)
    (step : ∀ s, I s → c s = true → (f s).wp (fun t => I t ∧ (m t).toNat < (m s).toNat) G
      (fun t => I t ∧ (m t).toNat < (m s).toNat) R)
    (out : ∀ s, I s → c s = false → G s) : (loop (τ := τ) s m c f).wp G S A R := by
  generalize hn : (m s).toNat = n
  induction n using Nat.strongRecOn generalizing s with
  | _ n ih =>
    unfold loop
    by_cases hc : c s = true
    · have h1 := step s h0 hc
      rw [ite_eq_left hc]
      cases hf : f s with
      | go t =>
        rw [hf] at h1
        obtain ⟨h2, h3⟩ := h1
        dsimp only; rw [ite_eq_left h3]; exact ih _ (hn ▸ h3) h2 rfl
      | again t =>
        rw [hf] at h1
        obtain ⟨h2, h3⟩ := h1
        dsimp only; rw [ite_eq_left h3]; exact ih _ (hn ▸ h3) h2 rfl
      | stop t => rw [hf] at h1; exact h1
      | ret r => rw [hf] at h1; exact h1
    · rw [ite_eq_right hc]; exact out s h0 (Bool.eq_false_iff.2 hc)

theorem while_wp {s : σ} {m : σ → Int} {c : σ → Bool} {f : σ → σ} {G : σ → Prop} (I : σ → Prop) (h0 : I s)
    (step : ∀ s, I s → c s = true → I (f s) ∧ (m (f s)).toNat < (m s).toNat) (out : ∀ s, I s → c s = false → G s) :
    G («while» s m c f) := by
  generalize hn : (m s).toNat = n
  induction n using Nat.strongRecOn generalizing s with
  | _ n ih =>
    unfold «while»
    by_cases hc : c s = true
    · obtain ⟨h2, h3⟩ := step s h0 hc
      rw [ite_eq_left hc, ite_eq_left h3]; exact ih _ (hn ▸ h3) h2 rfl
    · rw [ite_eq_right hc]; exact out s h0 (Bool.eq_false_iff.2 hc)

/-- `for`: `I i s` holds before the pass for `i`. -/
theorem eachFlow_wp {a b : Int} {s : σ} {f : Int → σ → Flow σ σ ρ} {G : σ → Prop} {S A : τ → Prop} {R : ρ → Prop}
    (I : Int → σ → Prop) (h0 : I a s)
    (step : ∀ i s, a ≤ i → i < b → I i s → (f i s).wp (I (i + 1)) G (I (i + 1)) R)
    (out : ∀ s, I (max a b) s → G s) : (eachFlow (τ := τ) a b s f).wp G S A R := by
  unfold eachFlow
  generalize hn : (b - a).toNat = n
  induction n generalizing a s with
  | zero =>
    unfold eachFlowN
    exact out s (by rwa [show max a b = a by omega])
  | succ n ih =>
    unfold eachFlowN
    have h1 := step a s (Int.le_refl a) (by omega) h0
    have h2 : max (a + 1) b = max a b := by omega
    cases hf : f a s with
    | go t =>
      rw [hf] at h1
      exact ih h1 (fun i s h => step i s (by omega)) (by rwa [h2]) (by omega)
    | again t =>
      rw [hf] at h1
      exact ih h1 (fun i s h => step i s (by omega)) (by rwa [h2]) (by omega)
    | stop t => rw [hf] at h1; exact h1
    | ret r => rw [hf] at h1; exact h1

theorem each_wp {a b : Int} {s : σ} {f : Int → σ → σ} {G : σ → Prop} (I : Int → σ → Prop) (h0 : I a s)
    (step : ∀ i s, a ≤ i → i < b → I i s → I (i + 1) (f i s)) (out : ∀ s, I (max a b) s → G s) : G (each a b s f) := by
  unfold each
  generalize hn : (b - a).toNat = n
  induction n generalizing a s with
  | zero => unfold eachN; exact out s (by rwa [show max a b = a by omega])
  | succ n ih =>
    unfold eachN
    have h2 : max (a + 1) b = max a b := by omega
    exact ih (step a s (Int.le_refl a) (by omega) h0) (fun i s h => step i s (by omega)) (by rwa [h2]) (by omega)

end Gab'

/-- A function that counts down from a large number: only what `h` says of it is known from now on. -/
macro "cover " d:ident " := " t:term " at " h:ident : tactic => `(tactic|
  (obtain ⟨$d:ident, hd⟩ : ∃ d, d = $t := ⟨_, rfl⟩
   rw [← hd] at $h:ident ⊢
   clear hd))
