module

public import Core.Lang.M0a.Proofs.Image.Several.Text.Rules
public import Core.Lang.M0a.Image.Threads

/-
  Sets of threads a text can be followed with (`Kind`): a thread belongs to such a set where its next instruction leads
  into it, and so does one that goes round the loop of a lock, if the thread the lock serves leaves the loop into it.
  The threads that can go on for ever are one such set (`Safe.kind`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

open Gabbro.Core.Lang.M0a (Yard lockI)

variable {Γ : Type}

/-- A thread in the loop of lock `l`, whose instructions begin at `a`: its number is `v`, and it had the registers and
    bytes of `at_` when it came to the loop. -/
structure Lap where
  l : Nat
  v : Nat
  a : Nat
  at_ : Place

/-- Before the number is copied to `rax`, which holds `x`. -/
def Lap.first (L : Lap) (x : Nat) : Place :=
  { L.at_ with at_ := L.a + 4, reg := put L.at_.reg .rax x, flags := fun _ => True }

/-- Before the look at the number the lock serves. -/
def Lap.second (L : Lap) : Place :=
  { L.at_ with at_ := L.a + 5, reg := put L.at_.reg .rax L.v, flags := fun _ => True }

/-- Behind a look that found the number `u` of another thread. -/
def Lap.third (L : Lap) (u : Nat) : Place :=
  { L.at_ with at_ := L.a + 6, reg := put L.at_.reg .rax u, flags := (· = cmpFlags L.v u), clean := True }

/-- Behind the look that found its own number. -/
def Lap.served (L : Lap) : Place :=
  { L.at_ with
    at_ := L.a + 6, reg := put L.at_.reg .rax L.v, flags := (· = cmpFlags L.v L.v),
    stand := Function.update L.at_.stand L.l .turn, clean := True }

/-- The thread that sees `σ` is at one of the three instructions of the loop, and is not served yet. -/
def Lap.Here (L : Lap) (σ : Sight) : Prop :=
  (∃ x, Meets σ (L.first x)) ∨ Meets σ L.second ∨ ∃ u, u ≠ L.v ∧ u < 2 ^ 64 ∧ Meets σ (L.third u)

/-- One instruction of the loop takes the thread from `σ` to `τ`, and it is not served yet. -/
inductive Lap.Turns (L : Lap) (σ τ : Sight) : Prop
  | copy (x : Nat) : Meets σ (L.first x) → Meets τ L.second → L.Turns σ τ
  | look (u : Nat) : Meets σ L.second → u ≠ L.v → u < 2 ^ 64 → Meets τ (L.third u) → L.Turns σ τ
  | back (u : Nat) : u ≠ L.v → u < 2 ^ 64 → Meets σ (L.third u) → Meets τ (L.first u) → L.Turns σ τ

theorem Lap.Turns.here {L : Lap} {σ τ : Sight} (h : L.Turns σ τ) : L.Here τ := by
  cases h with
  | copy x _ h => exact .inr (.inl h)
  | look u _ h1 h2 h => exact .inr (.inr ⟨u, h1, h2, h⟩)
  | back u _ _ _ h => exact .inl ⟨u, h⟩

/-- What a thread in the loop brings: the instructions are there, its registers hold its number and the address of the
    one the lock serves, it waits for no other lock and holds only those of lower rank; and when it is served, it is one
    of `S`. -/
structure Lap.Good (img : SImage) (W : Sites) (S : Walk Γ → Sight → Prop) (k : Walk Γ) (L : Lap) : Prop where
  text : ∃ y r, Holds img L.a (lockI y L.l r L.a)
  num : L.at_.reg .rsi = L.v
  small : L.v < 2 ^ 64
  addr : L.at_.reg .rdi = 8 * W.turn L.l
  room : 8 * W.turn L.l < 2 ^ 64
  stand : L.at_.stand L.l = .waits L.v
  others : ∀ l, l ≠ L.l → L.at_.stand l = .out ∨ L.at_.stand l = .holds ∧ W.rank l < W.rank L.l
  next : Into S k L.served

/-- The thread goes round the loop of a lock. -/
def Loop (img : SImage) (W : Sites) (S : Walk Γ → Sight → Prop) (k : Walk Γ) (σ : Sight) : Prop :=
  ∃ L : Lap, L.Good img W S k ∧ L.Here σ

variable {img : SImage} {os : Os} {hw : SHw} {W : Sites} {G : Trail Γ} {S S' : Walk Γ → Sight → Prop} {k : Walk Γ}
  {σ : Sight} {L : Lap} {p : Place}

theorem Lap.Good.mono (h : L.Good img W S k) (hS : ∀ k σ, S k σ → S' k σ) : L.Good img W S' k :=
  ⟨h.text, h.num, h.small, h.addr, h.room, h.stand, h.others, fun σ hσ => hS _ _ (h.next σ hσ)⟩

/-- **Each instruction of the loop** leads to the next one of it, or out of it where the thread is served. -/
theorem Lap.Good.turns (h : L.Good img W S k) (hσ : L.Here σ) :
    Goes img os hw W G (fun j τ => S j τ ∨ j = k ∧ L.Turns σ τ) k σ := by
  obtain ⟨y, r, ht⟩ := h.text
  have twice : ∀ x y, put (put L.at_.reg .rax x) .rax y = put L.at_.reg .rax y := fun x y => by
    funext q
    by_cases hq : q = .rax
    · rw [hq, put_same, put_same]
    · rw [put_other hq, put_other hq, put_other hq]
  have g0 : ∀ x, put L.at_.reg .rax x .rsi = L.v := fun x => (put_other (by exact nofun)).trans h.num
  have g2 : put L.at_.reg .rax L.v .rdi = 8 * W.turn L.l := (put_other (by exact nofun)).trans h.addr
  rcases hσ with ⟨x, hσ⟩ | hσ | ⟨u, hu, hlt, hσ⟩
  · obtain ⟨c1, c2⟩ := ht.at_ (p := L.first x) (i := 4) rfl rfl
    refine Next.movRR c1 c2 (fun τ h5 => .inr ⟨rfl, .copy x hσ ?_⟩) σ hσ
    refine ⟨h5.rip, h5.buf, h5.reg.trans ?_, h5.flags, h5.own, h5.val, h5.stand, h5.clean, h5.alone, h5.deal⟩
    show put (put L.at_.reg .rax x) .rax (put L.at_.reg .rax x .rsi) = put L.at_.reg .rax L.v
    rw [twice, g0]
  · obtain ⟨c1, c2⟩ := ht.at_ (p := L.second) (i := 5) rfl rfl
    refine Next.look (l := L.l) (v := L.v) c1 c2
      (addr_zero g2 h.room)
      (show put L.at_.reg .rax L.v .rax = L.v from put_same.trans (word_id h.small)) (g0 L.v) h.small h.stand
      (fun τ h5 => .inl (h.next τ h5)) (fun u hu hlt τ h5 => .inr ⟨rfl, .look u hσ hu hlt ?_⟩) σ hσ
    exact ⟨h5.rip, h5.buf, h5.reg.trans (twice L.v u), h5.flags, h5.own, h5.val, h5.stand, h5.clean, h5.alone, h5.deal⟩
  · obtain ⟨c1, c2⟩ := ht.at_ (p := L.third u) (i := 6) rfl rfl
    refine Next.jcc c1 c2 (fun τ h6 =>
      .inr ⟨rfl, .back u hu hlt hσ ⟨h6.rip, h6.buf, h6.reg, trivial, h6.own,
      h6.val, h6.stand, fun _ => h6.clean trivial, h6.alone, h6.deal⟩⟩) (fun τ h6 => ?_) σ hσ
    obtain ⟨h7, h8⟩ := h6.flags
    rw [show _ = _ from h7, flags_other hu h.small hlt] at h8
    cases h8

theorem Lap.Good.goes (h : L.Good img W S k) (hσ : L.Here σ) :
    Goes img os hw W G (fun j τ => S j τ ∨ j = k ∧ L.Here τ) k σ :=
  (h.turns hσ).mono fun _ _ h1 => h1.imp_right fun h2 => ⟨h2.1, h2.2.here⟩

/-- A set of threads a text can be followed with. -/
structure Kind (img : SImage) (os : Os) (hw : SHw) (W : Sites) (G : Trail Γ) (S : Walk Γ → Sight → Prop) : Prop where
  of : ∀ {k σ}, Goes img os hw W G S k σ → S k σ
  loop : ∀ {k σ}, Loop img W S k σ → S k σ

theorem Kind.from_ (K : Kind img os hw W G S) (h : Next img os hw W G S k p) : Into S k p := fun σ hσ => K.of (h σ hσ)

/-- **The threads that can go on for ever** are one. -/
theorem Safe.kind : Kind img os hw W G (Safe img os hw W G) where
  of h := .of h.case
  loop := fun {k _} ⟨L, h1, h2⟩ => Safe.turning (Q := fun j τ => j = k ∧ L.Here τ) (fun j τ h3 _ => by
    obtain ⟨rfl, h3⟩ := h3
    exact (h1.goes h3).case.mono fun _ _ _ h4 => h4.mono fun _ _ => Or.symm) ⟨rfl, h2⟩

end Gabbro.Core.S.Ledger
