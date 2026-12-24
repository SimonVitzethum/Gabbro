module

public import Core.Lang.M0a.Proofs.Image.Several.Text.Lock

/-
  A critical section around any body (`From.section_`): the body is told only that its thread holds the lock and owns
  what the lock keeps, and has to come to its end so (`Body`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

open Gabbro.Core.Lang.M0a (Yard lockI unlockI)

section

variable (img : SImage) (os : Os) (hw : SHw) (W : Sites) (G : Nat → Sight → Prop) (y : Yard)

/-- The body of `lock l` leaves alone what `unlock l` reads: from the place `p` to the place `q` the thread stands the
    same at every lock, has agreed the same, still owns what the lock keeps, and keeps the base of private memory, the
    zero and its two words for the lock. -/
structure Minds (l : Nat) (p q : Place) : Prop where
  stand : q.stand = p.stand
  deal : q.deal = p.deal
  alone : p.alone → q.alone
  base : q.reg .rbp = p.reg .rbp
  zero : q.reg .r8 = p.reg .r8
  keeps : ∀ b, W.keeps l b → q.own b
  own : ∀ b, InWord (y.word (y.node l)) b ∨ InWord (y.word (y.before l)) b → q.own b
  node : wordOf q.val (y.word (y.node l)) = wordOf p.val (y.word (y.node l))
  before : wordOf q.val (y.word (y.before l)) = wordOf p.val (y.word (y.before l))

/-- The text from `a` to `z` is one a thread that holds the lock `l` can run, whatever it finds in what it owns: from
    every place there it comes safely to `z`. `T` is what else holds of the two places. It may take and leave other
    locks, start threads and wait for them. -/
def Body (T : Place → Place → Prop) (l a z : Nat) : Prop :=
  ∀ k p, p.at_ = a → (∃ m n, p.stand l = .holds m n) → (∀ b, W.keeps l b → p.own b) → p.reg .rbp = 8 * y.base →
    p.reg .r8 = 0 → (∀ b, InWord (y.word (y.node l)) b ∨ InWord (y.word (y.before l)) b → p.own b) →
    (∀ q, q.at_ = z → Minds W y l p q → T p q → From img os hw W G k q) → From img os hw W G k p

/-- The text of a critical section: the lock is taken, a body runs, the lock is left. -/
structure Section (T : Place → Place → Prop) (l a z : Nat) : Prop where
  lock : Holds img a (lockI y l (W.rank l) a)
  body : Body img os hw W G y T l (a + 10) z
  unlock : Holds img z (unlockI y l)

end

variable {img : SImage} {os : Os} {hw : SHw} {W : Sites} {G : Nat → Sight → Prop}
  {y : Yard} {k l m a z : Nat} {p : Place}
  {T : Place → Place → Prop}

/-- **A critical section around any body**: a thread that is ready for the lock `l` with the node `m` comes behind it,
    standing at every lock as before, and is ready again, with the node before. -/
theorem From.section_ (hy : Fits W y l) (h : Section img os hw W G y T l a z) (ha : p.at_ = a) (h1 : Ready W y l m p)
    (h2 : ∀ n t u q, Took W y l m n p t → T t u → Left W y l n u q → q.at_ = z + 5 → q.stand = p.stand →
      q.deal = p.deal → Ready W y l n q → From img os hw W G k q) : From img os hw W G k p := by
  subst ha
  refine From.lock hy.seats h.lock h1 fun n t e => ?_
  have hs : t.stand l = .holds m n := by
    rw [e.stand]
    exact Function.update_self ..
  have mine : ∀ i, i < 2 ^ 28 → (∀ b, InWord (y.word i) b → p.own b) → ∀ b, InWord (y.word i) b → t.own b :=
    fun i hi ho b hb => (e.own b).mpr (.inr ⟨fun h3 => hy.clear i hi (word_same h3 hb ▸ h1.is), ho b hb⟩)
  have o1 := mine _ hy.node h1.node.own
  have o2 := mine _ hy.before h1.before
  have v1 : wordOf t.val (y.word (y.node l)) = 8 * m := by
    refine Eq.trans (read64_congr fun b c1 c2 => e.val b (fun h3 => ?_) (fun h3 => ?_) (h1.node.own b ⟨c1, c2⟩))
      h1.node.val
    · exact hy.clear _ hy.node (word_same h3 ⟨c1, c2⟩ ▸ h1.is)
    · exact hy.apart (word_one (word_same ⟨c1, c2⟩ h3))
  have r1 : t.reg .rbp = 8 * y.base := (e.reg .rbp nofun nofun nofun).trans h1.base
  have r2 : t.reg .r8 = 0 := (e.reg .r8 nofun nofun nofun).trans h1.zero
  refine h.body k t e.at_ ⟨m, n, hs⟩ (fun b hb => (e.own b).mpr (.inl hb)) r1 r2 (fun b hb => hb.elim (o1 b) (o2 b))
    fun u u1 u2 u3 => ?_
  subst u1
  refine From.unlock (l := l) (m := m) (n := n) hy.seats h.unlock (u2.base.trans r1) (by rw [u2.stand]; exact hs)
    u2.keeps
    ⟨fun b hb => u2.own b (.inl hb), u2.node.trans v1⟩ ⟨fun b hb => u2.own b (.inr hb), u2.before.trans e.before⟩
    h1.small e.small fun v g => ?_
  have g1 : v.stand = p.stand := by
    rw [g.stand, u2.stand, e.stand, Function.update_idem, ← h1.out, Function.update_eq_self]
  have g2 : ∀ i, i < 2 ^ 28 → (∀ b, InWord (y.word i) b → u.own b) → ∀ b, InWord (y.word i) b → v.own b :=
    fun i hi ho b hb => (g.own b).mpr (.inr ⟨hy.keeps i b hi hb, ho b hb⟩)
  refine h2 n t u v e u3 g g.at_ g1 (g.deal.trans (u2.deal.trans e.deal)) ⟨?_, ?_, ⟨?_, g.node⟩, ?_, e.small, e.is,
    fun b hb => (g.own b).mpr (.inl hb), by rw [g1]; exact h1.out, by rw [g1]; exact h1.order⟩
  · exact (g.reg .rbp nofun nofun nofun).trans (u2.base.trans r1)
  · exact (g.reg .r8 nofun nofun nofun).trans (u2.zero.trans r2)
  · exact g2 _ hy.node fun b hb => u2.own b (.inl hb)
  · exact g2 _ hy.before fun b hb => u2.own b (.inr hb)

/-- The bytes `Z` stay with the thread, and what they hold. -/
def Spares (Z : Nat → Prop) (p q : Place) : Prop := ∀ b, Z b → p.own b → q.own b ∧ q.val b = p.val b

/-- A critical section whose body lets bytes `Z` of the thread alone, seen from outside. -/
theorem From.visit {Z : Nat → Prop} (hy : Fits W y l) (h : Section img os hw W G y (Spares Z) l a z) (ha : p.at_ = a)
    (h1 : Ready W y l m p) (h2 : ∀ b, Z b → p.own b ∧ ¬ InWord m b ∧ ¬ W.keeps l b ∧
      ¬ InWord (y.word (y.node l)) b ∧ ¬ InWord (y.word (y.before l)) b)
    (h3 : ∀ n q, q.at_ = z + 5 → q.stand = p.stand → q.deal = p.deal → Ready W y l n q →
      (∀ b, Z b → q.own b ∧ q.val b = p.val b) → From img os hw W G k q) : From img os hw W G k p := by
  refine From.section_ hy h ha h1 fun n t u q e1 e2 e3 c1 c2 c3 c4 => h3 n q c1 c2 c3 c4 fun b hb => ?_
  obtain ⟨d1, d2, d3, d4, d5⟩ := h2 b hb
  obtain ⟨f1, f2⟩ := e2 b hb ((e1.own b).mpr (.inr ⟨d2, d1⟩))
  exact ⟨(e3.own b).mpr (.inr ⟨d3, f1⟩), (e3.val b d4 f1 d3).trans (f2.trans (e1.val b d2 d5 d1))⟩

end Gabbro.Core.S.Ledger
