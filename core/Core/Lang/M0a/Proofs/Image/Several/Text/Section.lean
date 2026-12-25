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

/-- The body of `lock l` leaves alone what `unlock l` needs: from the place `p` to the place `q` the thread stands the
    same at every lock, has agreed the same, still owns what the lock keeps, and keeps the base of private memory and
    the zero. -/
structure Minds (l : Nat) (p q : Place) : Prop where
  stand : q.stand = p.stand
  deal : q.deal = p.deal
  alone : p.alone → q.alone
  base : q.reg .rbp = p.reg .rbp
  zero : q.reg .r8 = p.reg .r8
  keeps : ∀ b, W.keeps l b → q.own b

/-- The text from `a` to `z` is one a thread that holds the lock `l` can run, whatever it finds in what it owns: from
    every place there it comes safely to `z`. `T` is what else holds of the two places. It may take and leave other
    locks, start threads and wait for them. -/
def Body (T : Place → Place → Prop) (l a z : Nat) : Prop :=
  ∀ k p, p.at_ = a → p.stand l = .holds → (∀ b, W.keeps l b → p.own b) → p.reg .rbp = 8 * y.base →
    p.reg .r8 = 0 → (∀ q, q.at_ = z → Minds W l p q → T p q → From img os hw W (Trail.free G) k q) → From img os hw W
        (Trail.free G) k p

/-- The text of a critical section: the lock is taken, a body runs, the lock is left. -/
structure Section (T : Place → Place → Prop) (l a z : Nat) : Prop where
  lock : Holds img a (lockI y l (W.rank l) a)
  body : Body img os hw W G y T l (a + 8) z
  unlock : Holds img z (unlockI y l)

end

variable {img : SImage} {os : Os} {hw : SHw} {W : Sites} {G : Nat → Sight → Prop}
  {y : Yard} {k : Walk Unit} {l a z : Nat} {p : Place}
  {T : Place → Place → Prop}

/-- **A critical section around any body**: a thread that is ready for the lock `l` comes behind it, standing at every
    lock as before. -/
theorem From.section_ (hy : Seats W y l) (h : Section img os hw W G y T l a z) (ha : p.at_ = a) (h1 : Ready W l p)
    (hb : p.reg .rbp = 8 * y.base) (hz : p.reg .r8 = 0)
    (h2 : ∀ t u q, Took W l p t → T t u → Left W l u q → q.at_ = z + 3 → q.stand = p.stand →
      q.deal = p.deal → q.reg .rbp = 8 * y.base → q.reg .r8 = 0 → From img os hw W (Trail.free G) k q) : From img os hw
          W (Trail.free G) k p := by
  subst ha
  refine Safe.kind.lock hy h.lock h1 fun _ t _ _ e => .free ?_
  have hs : t.stand l = .holds := by
    rw [e.stand]
    exact Function.update_self ..
  have r1 : t.reg .rbp = 8 * y.base := (e.reg .rbp nofun nofun nofun).trans hb
  have r2 : t.reg .r8 = 0 := (e.reg .r8 nofun nofun nofun).trans hz
  refine h.body k t e.at_ hs (fun b hb => (e.own b).mpr (.inl hb)) r1 r2 fun u u1 u2 u3 => ?_
  subst u1
  refine Safe.kind.unlock (l := l) hy h.unlock (by rw [u2.stand]; exact hs) u2.keeps fun _ v _ _ _ _ g => .free ?_
  refine h2 t u v e u3 g g.at_ ?_ (g.deal.trans (u2.deal.trans e.deal))
    ((g.reg .rbp nofun nofun).trans (u2.base.trans r1)) ((g.reg .r8 nofun nofun).trans (u2.zero.trans r2))
  rw [g.stand, u2.stand, e.stand, Function.update_idem, ← h1.out, Function.update_eq_self]

/-- The bytes `Z` stay with the thread, and what they hold. -/
def Spares (Z : Nat → Prop) (p q : Place) : Prop := ∀ b, Z b → p.own b → q.own b ∧ q.val b = p.val b

/-- A critical section whose body lets bytes `Z` of the thread alone, seen from outside. -/
theorem From.visit {Z : Nat → Prop} (hy : Seats W y l) (h : Section img os hw W G y (Spares Z) l a z) (ha : p.at_ = a)
    (h1 : Ready W l p) (hb : p.reg .rbp = 8 * y.base) (hz : p.reg .r8 = 0)
    (h2 : ∀ b, Z b → p.own b ∧ ¬ W.keeps l b)
    (h3 : ∀ q, q.at_ = z + 3 → q.stand = p.stand → q.deal = p.deal → q.reg .rbp = 8 * y.base → q.reg .r8 = 0 →
      (∀ b, Z b → q.own b ∧ q.val b = p.val b) → From img os hw W (Trail.free G) k q) : From img os hw W (Trail.free G)
          k p := by
  refine From.section_ hy h ha h1 hb hz fun t u q e1 e2 e3 c1 c2 c3 c4 c5 => h3 q c1 c2 c3 c4 c5 fun b hb => ?_
  obtain ⟨d1, d2⟩ := h2 b hb
  obtain ⟨f1, f2⟩ := e2 b hb ((e1.own b).mpr (.inr d1))
  exact ⟨(e3.own b).mpr ⟨d2, f1⟩, by rw [e3.val, f2, e1.val b d1]⟩

end Gabbro.Core.S.Ledger
