module

public import Core.Lang.M0a.Proofs.Bounds.Far
public import Core.Lang.M0a.Proofs.Bounds.Toll
public import Core.Lang.M0a.Proofs.Image.Live.Ways
public import Core.Lang.M0a.Proofs.Image.Cast.Trail

/-
  What is left to a thread that goes along its lines (`left`): the steps of the lines behind it, each paid by a toll,
  and between two tolls the instructions of the image. Every instruction takes it down (`Paved.less`), because a mark
  or a call is a step of the lines (`Cast.Acts.pays`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core
open Gabbro.Core.S.Ledger (How Sites Sight)

/-- What is due, over `n` steps of the lines: a line has two calls at most. -/
def Due.pays (n : Nat) : Due → Nat
  | .gone .. => n + n + 1
  | .granted => n + n - 1
  | _ => n + n

/-- What is left at address `a` with `n` steps of the lines to go, in a code of `N` instructions. -/
def left (T : Nat → Bool) (N n : Nat) (d : Due) (a : Nat) : Nat := (d.pays n + (T a).toNat) * (N + 1) + (N - a)

/-- The instructions of the code lie below `N`, and `T` tells those behind a toll. -/
structure Paved (code : Nat → Option (S.SInstr × Option S.SOp)) (T : Nat → Bool) (N : Nat) : Prop where
  zero : T 0 = false
  edge : ∀ a x, code a = some x → a < N ∧ Edge T 0 (N - 1) a x

variable {code : Nat → Option (S.SInstr × Option S.SOp)} {T : Nat → Bool} {N n m a y : Nat} {d d' : Due}
  {x : S.SInstr × Option S.SOp} {u v : Mid} {I : Img} {p : Pt}

/-- **An instruction takes down what is left**, if no step of the lines comes back and a toll pays for one. -/
theorem Paved.less (P : Paved code T N) (hx : code a = some x) (hy : y ∈ x.1.succsClosed a) (hn : x.1 ≠ .jmp a)
    (h1 : d'.pays m ≤ d.pays n) (h2 : tolls x = true → d'.pays m < d.pays n) :
    left T N m d' y < left T N n d a := by
  obtain ⟨h3, h4⟩ := P.edge a x hx
  have mul : ∀ {i j : Nat}, i ≤ j → i * (N + 1) ≤ j * (N + 1) := fun h => Nat.mul_le_mul_right _ h
  rw [left, left]
  rcases h4 y hy with ⟨_, h5⟩ | ⟨_, h5, h6 | ⟨h6, h7⟩⟩
  · exact absurd h5 hn
  · have h7 : d'.pays m + (T y).toNat ≤ d.pays n + (T a).toNat := by
      cases hb : T y with
      | false => exact Nat.le_trans h1 (Nat.le_add_right _ _)
      | true =>
        rcases h6.2 hb with h8 | h8
        · rw [h8]; exact Nat.add_le_add_right h1 _
        · exact Nat.le_trans (h2 h8) (Nat.le_add_right _ _)
    have := mul h7
    omega
  · rw [h6, h7]
    have := mul (show d'.pays m + false.toNat + 1 ≤ d.pays n + true.toNat from Nat.succ_le_succ h1)
    rw [Nat.succ_mul] at this
    omega

/-- What is left at the start. -/
theorem Paved.start (P : Paved code T N) (h : d.pays n ≤ n + n) : left T N n d 0 ≤ (n + n) * (N + 1) + N := by
  rw [left, P.zero]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

theorem Far.down (h : Far n u) (hv : Down v u) : ∃ m, n = m + 1 ∧ Far m v := by
  cases n with
  | zero => exact absurd hv (h v)
  | succ m => exact ⟨m, rfl, h v hv⟩

theorem Hush.down (h : Hush u v) : Down v u := by
  cases h with
  | quiet h => exact .step h
  | pick h => exact .does (.more h)

theorem Far.hushed (h : Far n u) (hv : Relation.ReflTransGen Hush u v) : ∃ m ≤ n, Far m v := by
  induction hv with
  | refl => exact ⟨n, Nat.le_refl _, h⟩
  | tail _ h1 ih =>
    obtain ⟨m, h2, h3⟩ := ih
    obtain ⟨m, rfl, h4⟩ := h3.down h1.down
    exact ⟨m, by omega, h4⟩

theorem Due.pays_mono (h : m ≤ n) (d : Due) : d.pays m ≤ d.pays n := by
  cases d <;> simp only [Due.pays] <;> omega

theorem dueAt_pays (o : S.SOp) : m + m < (dueAt o).pays (m + 1) := by
  cases o <;> simp only [dueAt, Due.pays] <;> omega

/-- **A mark or a call pays**: it takes a step of the lines, or what is due; only marks that are no toll take none. -/
theorem Cast.Acts.pays {Z : Cast} {img : S.SImage} {W : Sites} {σ τ : Sight} {w : How} {g g' : Tale} {i : S.SInstr}
    (h : Z.Acts img W σ τ w g g') (hi : img.code σ.t.rip = some i) (hn : Far n g.line) :
    ∃ m, Far m g'.line ∧ (g'.due.pays m < g.due.pays n ∨ g'.due.pays m = g.due.pays n ∧
      tolls (i, img.ann σ.t.rip) = false) := by
  have flat : ∀ {o : S.SOp}, Bears img σ o → (∀ r, o ≠ .clause r) → tolls (i, img.ann σ.t.rip) = false := by
    intro o h1 h2
    rw [h1.ann]
    have h3 : i ≠ .syscall := fun h => h1.code (h ▸ hi)
    cases i <;> first | exact absurd rfl h3 | (cases o <;> first | rfl | exact absurd rfl (h2 _))
  have down : ∀ {v}, Down v g.line → ∃ m, n = m + 1 ∧ Far m v := fun h => hn.down h
  have does : ∀ {a : Atom} {R V : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {k : KCode} {K : List KCode}
      {ev : List Exchange}, a.Does R ev V → g.line = ⟨R, B, L, .atom a k, K, false⟩ →
      ∃ m, n = m + 1 ∧ Far m ⟨V, B, L, k, K, false⟩ := fun h h' => down (h' ▸ .does h)
  cases h with
  | given h1 | enter h1 | leave h1 | lent h1 => exact ⟨n, hn, .inr ⟨rfl, flat h1 nofun⟩⟩
  | unmap => exact ⟨n, hn, .inl (Nat.lt_succ_self _)⟩
  | asked _ _ h1 =>
    obtain ⟨v, h1⟩ := h1
    obtain ⟨m, rfl, _⟩ := down h1.down
    exact ⟨m + 1, hn, .inl (by simp only [Due.pays]; omega)⟩
  | noted _ _ h1 h2 =>
    obtain ⟨m, rfl, h3⟩ := down h1.down
    exact ⟨m, h3, .inl (by rw [h2]; exact dueAt_pays _)⟩
  | denied _ _ h1 =>
    obtain ⟨m, rfl, h3⟩ := down h1.down
    exact ⟨m, h3, .inl (by simp only [Due.pays]; omega)⟩
  | held _ _ h1 | drop _ _ _ h1 | map _ _ h1 | noRoom _ _ h1 | send _ _ _ _ _ h1 | look _ _ h1 | miss _ _ h1
    | wait _ h1 | intr _ h1 =>
    obtain ⟨m, rfl, h3⟩ := down (.step h1)
    exact ⟨m, h3, .inl (by simp only [Due.pays]; omega)⟩
  | lock _ _ h1 | unlock _ _ h1 =>
    obtain ⟨m, rfl, h3⟩ := does (.more h1) rfl
    exact ⟨m, h3, .inl (by simp only [Due.pays]; omega)⟩
  | started =>
    obtain ⟨m, rfl, h3⟩ := does (.more .started) rfl
    exact ⟨m, h3, .inl (by simp only [Due.pays]; omega)⟩
  | refused =>
    obtain ⟨m, rfl, h3⟩ := does (.more .notStarted) rfl
    exact ⟨m, h3, .inl (by simp only [Due.pays]; omega)⟩
  | joined =>
    obtain ⟨m, rfl, h3⟩ := does (.more .join) rfl
    exact ⟨m, h3, .inl (by simp only [Due.pays]; omega)⟩
  | exit _ h0 _ _ h1 =>
    obtain ⟨m, rfl, h3⟩ := down (.step h1)
    exact ⟨m, h3, .inl (by rcases h0 with rfl | ⟨rfl, _⟩ <;> simp only [Due.pays] <;> omega)⟩

end Gabbro.Core.Lang.M0a.OnS
