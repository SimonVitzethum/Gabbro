module

public import Core.Lang.M0a.Proofs.Live.Loops
public import Core.Lang.M0a.Proofs.Flow.Sets
public import Core.Lang.M0a.Image.Shape

/-
  What a tree whose loops end costs from given registers: a number for the instructions of the core text it executes at
  most, and for the steps of its lines (`KCode.Costs`). Every such tree has a number (`KCode.Stops.costs`), and where
  its only loops look for an answer it is the one the header computes (`KCode.Polls.costs`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- From registers `R` of machine words the tree costs at most `f R`. -/
inductive KCode.Costs : KCode → (Regs → Nat) → Prop
  | done : Costs .done fun _ => 0
  | set {r : Nat} {e : KExpr} {k : KCode} {f : Regs → Nat} : k.Costs f →
      Costs (.set r e k) fun R => f (R.set r (e.val R)) + e.size
  | atom {a : Atom} {k : KCode} {n : Nat} : (k.Costs fun _ => n) → Costs (.atom a k) fun _ => n + 1
  | cond {r : Nat} {x k : KCode} {m n : Nat} : (x.Costs fun _ => m) → (k.Costs fun _ => n) →
      Costs (.cond r x k) fun _ => m + n + 3
  | alt {r : Nat} {x e k : KCode} {m l n : Nat} : (x.Costs fun _ => m) → (e.Costs fun _ => l) → (k.Costs fun _ => n) →
      Costs (.alt r x e k) fun _ => m + l + n + 4
  | loop {r : Nat} {x k : KCode} {m n : Nat} {μ : Regs → Nat} : (∀ S : Regs, S.num r ≠ 0 → 0 < μ S) →
      (∀ T S, Pass r x T S → μ T < μ S) →
      (x.Costs fun _ => m) → (k.Costs fun _ => n) → Costs (.loop r x k) fun R => μ R * (m + 3) + n + 2
  | more {k : KCode} {f g : Regs → Nat} : k.Costs f → (∀ R : Regs, (∀ q, R.num q < wordBound) → f R ≤ g R) → k.Costs g

/-- A tree whose loops end costs a number that hangs on no register. -/
theorem KCode.Stops.costs : ∀ {k : KCode}, k.Stops → ∃ n, k.Costs fun _ => n
  | .done, _ => ⟨0, .done⟩
  | .set _ _ k, h => (KCode.Stops.costs (k := k) h).imp' _ fun _ h => .set h
  | .atom _ k, h => (KCode.Stops.costs (k := k) h).imp' _ fun _ h => .atom h
  | .cond _ _ _, h => let ⟨_, h1⟩ := h.1.costs; let ⟨_, h2⟩ := h.2.costs; ⟨_, .cond h1 h2⟩
  | .alt _ _ _ _, h =>
    let ⟨_, h1⟩ := h.1.costs; let ⟨_, h2⟩ := h.2.1.costs; let ⟨_, h3⟩ := h.2.2.costs; ⟨_, .alt h1 h2 h3⟩
  | .loop _ _ _, h =>
    let ⟨m, h1⟩ := h.2.1.costs; let ⟨n, h2⟩ := h.2.2.costs; let ⟨μ, B, hB, hμ⟩ := h.1
    ⟨(B + 1) * (m + 3) + n + 2, .more (.loop (μ := (μ · + 1)) (fun _ _ => Nat.succ_pos _)
      (fun T S h => Nat.succ_lt_succ (hμ T S h)) h1 h2) fun R hR => Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hB R hR))) _) _⟩

/-- The only loops of the tree look for an answer. -/
inductive KCode.Polls : KCode → Prop
  | done : Polls .done
  | set {r : Nat} {e : KExpr} {k : KCode} : k.Polls → Polls (.set r e k)
  | atom {a : Atom} {k : KCode} : k.Polls → Polls (.atom a k)
  | cond {r : Nat} {x k : KCode} : x.Polls → k.Polls → Polls (.cond r x k)
  | alt {r : Nat} {x e k : KCode} : x.Polls → e.Polls → k.Polls → Polls (.alt r x e k)
  | looks {i p n : Nat} {k : KCode} : k.Polls → Polls (looks i p n k)

theorem KCode.Polls.app {b : KCode} (hb : b.Polls) : ∀ {a : KCode}, a.Polls → (a.app b).Polls := fun ha => by
  induction ha with
  | done => exact hb
  | set _ ih => exact .set ih
  | atom _ ih => exact .atom ih
  | cond h _ _ ih => exact .cond h ih
  | alt h h' _ _ _ ih => exact .alt h h' ih
  | looks _ ih => rw [looks_app, app_assoc, ← looks_app]; exact .looks ih

/-- While the looks go on, one is left. -/
theorem lookSize_pos {n : Nat} (R : Regs) (h : R.num (n + 2) ≠ 0) : 0 < lookSize n R := by
  rw [lookSize, if_neg h]
  split
  · rename_i h; exact h.1
  · exact Nat.succ_pos _

/-- The passes of the loop of `looks`, from the registers its first three lines leave. -/
theorem lookSize_from {i v : Nat} (hv : v % wordBound = i % wordBound) (n v₁ v₂ : Nat) (R : Regs) :
    lookSize n (((R.set n v).set (n + 1) v₁).set (n + 2) v₂) ≤
      if 0 < i ∧ i < wordBound then i else wordBound + 1 := by
  have h1 : (((R.set n v).set (n + 1) v₁).set (n + 2) v₂).num n = i % wordBound := by
    rw [set_num_ne _ _ (by omega), set_num_ne _ _ (by omega), set_num, hv]
  have hm := Nat.mod_lt i word_pos
  rw [lookSize, h1]
  split
  · exact Nat.zero_le _
  · by_cases hi : 0 < i ∧ i < wordBound
    · rw [if_pos hi, Nat.mod_eq_of_lt hi.2, if_pos ⟨hi.1, Nat.le_of_lt hi.2⟩]
    · rw [if_neg hi]
      split
      · exact Nat.le_succ_of_le (Nat.le_of_lt hm)
      · exact Nat.le_refl _

theorem KCode.Polls.costs {k : KCode} (h : k.Polls) : ∀ a b c, k.Costs fun _ => k.costAt a b c := by
  induction h with
  | done => exact fun _ _ _ => .done
  | set _ ih => exact fun _ _ _ => .set (ih _ _ _)
  | atom _ ih => exact fun _ _ _ => .atom (ih _ _ _)
  | cond _ _ h1 h2 => exact fun _ _ _ => .cond (h1 _ _ _) (h2 _ _ _)
  | alt _ _ _ h1 h2 h3 => exact fun _ _ _ => .alt (h1 _ _ _) (h2 _ _ _) (h3 _ _ _)
  | @looks i p n k _ ih =>
    intro a b c
    have h1 : (lookLines p n).Costs fun _ => (lookLines p n).cost :=
      .atom (.atom (.set (.set .done)))
    exact .more (.set (.set (.set (.loop lookSize_pos (fun _ _ h => look_pass h) h1 (ih 0 0 0))))) fun R _ =>
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (lookSize_from (Nat.mod_mod _ _) n _ _ R)) _) _) _) _) _

end Gabbro.Core.Lang.M0a
