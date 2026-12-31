import Base
/-! # What holds after a block (for the new translator)

The calculus of `proofs/Wp.lean` for the old translator, over the `Gab'`
forms of `Base.lean` that the new translator writes. One difference: `loop`
there took its measure as an argument and unfolded by it; here `loop` runs
through `passes` (with `loop_of` in Base), so `loop_wp` first shows by
strong induction on the measure that some number of passes ends, with the
invariant in every pass, and then reads the result off with `loop_of`.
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

/-- A loop: `I` holds before each pass, and the measure falls. Some number
of passes ends (by strong induction on the measure), and `loop_of` (Base)
reads the result off. -/
theorem loop_wp {s : σ} {m : σ → Int} {c : σ → Bool} {f : σ → Flow σ σ ρ} {G : σ → Prop} {S A : τ → Prop}
    {R : ρ → Prop} (I : σ → Prop) (h0 : I s)
    (step : ∀ s, I s → c s = true → (f s).wp (fun t => I t ∧ (m t).toNat < (m s).toNat) G
      (fun t => I t ∧ (m t).toNat < (m s).toNat) R)
    (out : ∀ s, I s → c s = false → G s) : (loop (τ := τ) s c f).wp G S A R := by
  have key : ∀ (n : Nat) (s : σ), (m s).toNat = n → I s →
      ∃ k x, passes (τ := τ) c f k s = some x ∧ x.wp G S A R := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro s hn hs
      by_cases hc : c s = true
      · have h1 := step s hs hc
        have hpass : ∀ t, f s = .go t → pass c f s = .more t := by
          intro t hf; unfold pass; rw [ite_eq_left hc, hf]
        have hpass' : ∀ t, f s = .again t → pass c f s = .more t := by
          intro t hf; unfold pass; rw [ite_eq_left hc, hf]
        have hpassstop : ∀ t, f s = .stop t → pass c f s = .over t := by
          intro t hf; unfold pass; rw [ite_eq_left hc, hf]
        have hpassret : ∀ t, f s = .ret t → pass c f s = .ret t := by
          intro t hf; unfold pass; rw [ite_eq_left hc, hf]
        cases hf : f s with
        | go t =>
          rw [hf] at h1
          obtain ⟨ht, hm⟩ := h1
          obtain ⟨k, y, hk, hy⟩ := ih (m t).toNat (by omega) t rfl ht
          refine ⟨k + 1, y, ?_, hy⟩
          show passes c f (k + 1) s = some y
          unfold passes
          rw [hpass t hf]; exact hk
        | again t =>
          rw [hf] at h1
          obtain ⟨ht, hm⟩ := h1
          obtain ⟨k, y, hk, hy⟩ := ih (m t).toNat (by omega) t rfl ht
          refine ⟨k + 1, y, ?_, hy⟩
          show passes c f (k + 1) s = some y
          unfold passes
          rw [hpass' t hf]; exact hk
        | stop t =>
          rw [hf] at h1
          refine ⟨1, .go t, ?_, h1⟩
          show passes c f 1 s = some (.go t)
          unfold passes
          rw [hpassstop t hf]
        | ret t =>
          rw [hf] at h1
          refine ⟨1, .ret t, ?_, h1⟩
          show passes c f 1 s = some (.ret t)
          unfold passes
          rw [hpassret t hf]
      · have hc' : c s = false := Bool.eq_false_iff.2 hc
        have hpass : pass c f s = .over s := by unfold pass; rw [ite_eq_right hc]
        refine ⟨1, .go s, ?_, out s hs hc'⟩
        show passes c f 1 s = some (.go s)
        unfold passes
        rw [hpass]
  obtain ⟨k, y, hk, hy⟩ := key (m s).toNat s rfl h0
  rw [loop_of hk]
  exact hy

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

/-- Past a failing call that gives a plain value (`tree.after` and f.); the
new translator writes the match and the `next` in this shape. -/
theorem wp_next_call1 {ε β : Type} {r : Except ε β} {f : β → Flow α σ ρ} {g : ε → ρ}
    {G : α → Prop} {S A : σ → Prop} {R : ρ → Prop} :
    (next (match r with | .ok v => .go v | .error e => .ret (g e)) f).wp G S A R ↔
      (∀ e, r = .error e → R (g e)) ∧ (∀ v, r = .ok v → (f v).wp G S A R) := by
  cases r with
  | error e =>
    exact ⟨fun h => ⟨fun _ h' => (by cases h'; exact h), fun _ h' => (by cases h')⟩, fun h => h.1 e rfl⟩
  | ok v =>
    exact ⟨fun h => ⟨fun _ h' => (by cases h'), fun _ h' => (by cases h'; exact h)⟩, fun h => h.2 v rfl⟩

/-- Past a failing call that gives a value and a page; the new translator
binds the pair as `(t', page)` and matches on `t'`, which `simp only`
shows as matches on the two projections of the call. -/
theorem wp_next_call {ε β : Type} {r : Except ε β × List Int} {f : β → Flow α σ (Except ε β × List Int)}
    {G : α → Prop} {S A : σ → Prop} {R : (Except ε β × List Int) → Prop} :
    (next (match r.1 with | .ok v => .go v | .error e => .ret ((.error e), r.2)) f).wp G S A R ↔
      (∀ e, r.1 = .error e → R ((.error e), r.2)) ∧ (∀ v, r.1 = .ok v → (f v).wp G S A R) := by
  obtain ⟨r, q⟩ := r
  cases r with
  | error e =>
    exact ⟨fun h => ⟨fun _ h' => (by cases h'; exact h), fun _ h' => (by cases h')⟩, fun h => h.1 e rfl⟩
  | ok v =>
    exact ⟨fun h => ⟨fun _ h' => (by cases h'), fun _ h' => (by cases h'; exact h)⟩, fun h => h.2 v rfl⟩

theorem wp_match1 {ε β : Type} {r : Except ε β} {g : ε → ρ} {G : β → Prop} {S A : σ → Prop} {R : ρ → Prop} :
    ((match r with | .ok v => .go v | .error e => .ret (g e)) : Flow β σ ρ).wp G S A R ↔
      (∀ e, r = .error e → R (g e)) ∧ (∀ v, r = .ok v → G v) := by
  cases r with
  | error e =>
    exact ⟨fun h => ⟨fun _ h' => (by cases h'; exact h), fun _ h' => (by cases h')⟩, fun h => h.1 e rfl⟩
  | ok v =>
    exact ⟨fun h => ⟨fun _ h' => (by cases h'), fun _ h' => (by cases h'; exact h)⟩, fun h => h.2 v rfl⟩

theorem wp_match_fst {ε β : Type} {r : Except ε β × List Int} {G : β → Prop} {S A : σ → Prop}
    {R : (Except ε β × List Int) → Prop} :
    ((match r.1 with | .ok v => .go v | .error e => .ret ((.error e), r.2)) :
      Flow β σ (Except ε β × List Int)).wp G S A R ↔
      (∀ e, r.1 = .error e → R ((.error e), r.2)) ∧ (∀ v, r.1 = .ok v → G v) := by
  obtain ⟨r, q⟩ := r
  cases r with
  | error e =>
    exact ⟨fun h => ⟨fun _ h' => (by cases h'; exact h), fun _ h' => (by cases h')⟩, fun h => h.1 e rfl⟩
  | ok v =>
    exact ⟨fun h => ⟨fun _ h' => (by cases h'), fun _ h' => (by cases h'; exact h)⟩, fun h => h.2 v rfl⟩

theorem wp_next_go {a : β} {f : β → Flow α σ ρ} {G : α → Prop} {S A : σ → Prop} {R : ρ → Prop} :
    (next (.go a) f).wp G S A R ↔ (f a).wp G S A R := Iff.rfl

theorem wp_next_ret {r : ρ} {f : β → Flow α σ ρ} {G : α → Prop} {S A : σ → Prop} {R : ρ → Prop} :
    (next (.ret r) f).wp G S A R ↔ R r := Iff.rfl

theorem wp_next_ite {c : Prop} [Decidable c] {x y : Flow β σ ρ} {f : β → Flow α σ ρ}
    {G : α → Prop} {S A : σ → Prop} {R : ρ → Prop} :
    (next (if c then x else y) f).wp G S A R ↔
      (c → (next x f).wp G S A R) ∧ (¬c → (next y f).wp G S A R) := by
  simp only [wp_next, wp_ite]

end Gab'
