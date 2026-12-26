module

public import Core.Lang.M0a.Proofs.Image.Cast.Takes
public import Core.Lang.M0a.Proofs.Image.Several.Text.Open

/-
  A context begins (`Cast.Ok.enters`): a thread at the first instruction of a context, which has the private memory of
  the context and stands in no queue, is on the way to its first line. And what context 0 keeps for one context is apart
  from what it keeps for another and from what it uses itself (`Cast.Ok.split`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S.Ledger (Case Sites Sight InWord From Meets)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites} {c e j l n b : Nat} {J : List Nat}
  {H : Nat → Option Nat} {σ : Sight} {p q : S.Ledger.Place}
  {S' : S.Ledger.Walk Tale → Sight → Prop}

/-- A word the lines of a context use is one of its private memory. -/
theorem lands_word (h1 : (Z.img c).base ≤ l) (h2 : l < (Z.img c).base + (Z.img c).own) (h : InWord l b) :
    Z.Lands c b := word_range ⟨h1, h2⟩ h

/-- Context 0 uses nothing it keeps for another. -/
theorem Cast.Ok.clear (O : Z.Ok img os hw W) (he : Z.mem e) (h0 : e ≠ 0) (h : Z.Lands 0 b) : ¬ Z.Sheds e b :=
  fun h1 => (O.sheds he h0 h1).2.2 h

/-- What context 0 keeps for two others is apart. -/
theorem Cast.Ok.split (O : Z.Ok img os hw W) (hd : Z.mem c) (h0 : c ≠ 0) (he : Z.mem e) (h0' : e ≠ 0) (hn : c ≠ e)
    (h : Z.Sheds c b) : ¬ Z.Sheds e b := fun h' => by
  have cut : ∀ {m n}, m < n → b < 8 * m + 8 → ¬ 8 * n ≤ b := fun {m n} h1 h2 h3 =>
    Nat.not_lt_of_le h3 (Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left 8 h1 : 8 * (m + 1) ≤ 8 * n))
  rcases h with h | h <;> rcases h' with h' | h'
  · exact hn ((O.kid c e hd h0 he h0').2 (S.Ledger.word_same h h'))
  · exact cut (O.kid c e hd h0 he h0').1 h.2 h'.1
  · exact cut (O.kid e c he h0' hd h0).1 h'.2 h.1
  · rcases O.apart c e hd he hn with h1 | h1
    · exact Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul_left 8 h1) h'.1) h.2
    · exact Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul_left 8 h1) h.1) h'.2

/-- The word for the number of a thread is not one of the private memory of that context. -/
theorem Cast.Ok.kid_lands (O : Z.Ok img os hw W) (he : Z.mem e) (h0 : e ≠ 0) (h : InWord (Z.kid e) b) :
    ¬ Z.Lands e b := fun h1 =>
  Nat.not_lt_of_le h1.1 (Nat.lt_of_lt_of_le h.2
    (Nat.mul_le_mul_left 8 (O.kid e e he h0 he h0).1 : 8 * (Z.kid e + 1) ≤ _))

/-- **A take or a release of lock `l`** changes only what the lock keeps. -/
theorem Cast.Keeps.turn {σ' : Sight} {v : Option Nat} (O : Z.Ok img os hw W) (h : Z.Keeps W c J H σ)
    (hs : ∀ b, σ.own b → ¬ W.keeps l b → σ'.own b ∧ σ'.val b = σ.val b)
    (hk : σ'.deal.kids = σ.deal.kids) (ht : ∀ k, k ≠ l → σ'.stand k = σ.stand k) (hl : Z.KeyAt W l v σ') :
    Z.Keeps W c J (upd H l v) σ' := by
  refine ⟨fun h0 => ?_, fun k => ?_⟩
  · subst h0
    exact (h.kids rfl).same (fun b hb ho => hs b ho ((O.stores hb).2 l)) hk
  · by_cases hn : k = l
    · subst hn
      rw [show upd H k v k = v from if_pos rfl]
      exact hl
    · rw [show upd H l v k = H k from if_neg hn]
      exact (h.keys k).same (fun _ b h1 h2 => (hs b h2 fun h3 => hn (W.keeps_one k l b h1 h3)).1) (ht k hn)

/-- Context 0 keeps the locks where it keeps their places, whatever else it starts. -/
theorem Cast.Keeps.grown {J' : List Nat} {σ' : Sight} (h : Z.Keeps W 0 J H σ) (hk : Z.Kids J' σ')
    (ho : ∀ l b, W.keeps l b → σ.own b → σ'.own b) (ht : σ'.stand = σ.stand) : Z.Keeps W 0 J' H σ' :=
  ⟨fun _ => hk, fun l => (h.keys l).same (fun _ => ho l) (congrFun ht l)⟩

/-- What a thread before the first instruction of context `c` has: its bytes, and those are zero where nothing wrote
    them. -/
structure Cast.Enter (Z : Cast) (c : Nat) (p : S.Ledger.Place) : Prop where
  stack : c ≠ 0 → p.reg .rsp = 8 * (Z.img c).base
  words : ∀ g, p.reg g < 2 ^ 64
  own : ∀ b, Z.Lands c b → p.own b
  zero : ∀ b, Z.Lands c b → p.val b = 0
  stand : ∀ l, p.stand l = .out
  due : ∀ own val, p.deal.due own val
  sheds : c = 0 → ∀ d, Z.mem d → d ≠ 0 → ∀ b, Z.Sheds d b → p.own b ∧ p.val b = 0

/-- The templates know the two words of a lock. -/
theorem Cast.Ok.seats (O : Z.Ok img os hw W) (hc : Z.mem c) (hl : l ∈ Z.locks) : S.Ledger.Seats W (Z.yard c) l := by
  obtain ⟨h1, h2⟩ := O.latched.sites l hl
  obtain ⟨h3, h4⟩ := O.latched.seats c hc l hl
  exact ⟨h3, h4, h1 ▸ (O.latched.under (.next l) hl).2.2, h2 ▸ (O.latched.under (.turn l) hl).2.2⟩

/-- **A context begins.** -/
theorem Cast.Ok.enters (O : Z.Ok img os hw W) (hc : Z.mem c)
    (hS : ∀ {p}, Z.Way c (Mid.first (Z.tree c) (Z.regs c)) (.first (Z.img c).marked) p →
      Z.Fed os W S' c (Mid.first (Z.tree c) (Z.regs c)) (.first (Z.img c).marked) p)
    (h : Z.Enter c p) (ha : p.at_ = Z.entry c) : S.Ledger.Into S' ⟨Z.start c, j⟩ p := fun σ hσ => by
  have hown : ∀ b, Z.Lands c b → σ.own b := fun b h1 => (hσ.own b).mpr (h.own b h1)
  have hval : ∀ b, σ.own b → σ.val b = p.val b := fun b h1 => hσ.val b ((hσ.own b).mp h1)
  have h2 := O.begins c hc ⟨p.at_, p.reg, σ.t.flags, p.val, os.loaded⟩ ha h.stack h.zero rfl
  have h3 : (Due.first (Z.img c).marked).rooms [] = [] := by
    rw [Due.first]
    split <;> rfl
  refine hS (J := []) h2 .refl ⟨hc, ⟨hσ.buf, hσ.rip, hσ.reg, rfl, h.words, hval, hown, ?_, ?_⟩, ⟨fun h0 => ?_, fun l =>
    ⟨nofun, fun h4 => absurd rfl h4, fun _ => by rw [hσ.stand]; exact h.stand l⟩⟩,
      fun _ => ⟨[], rfl, fun hl => hl, fun _ => trivial⟩⟩
  · show ∃ r, _ ∧ Rooms _ _ _ ((Due.first (Z.img c).marked).rooms []) r
    rw [h3]
    exact ⟨[], rfl, nofun, nofun, nofun, .nil, nofun, nofun, .nil⟩
  · rw [hσ.deal]
    exact h.due
  · have h4 : ∀ d, Z.mem d → d ≠ 0 → ∀ b, Z.Sheds d b → σ.own b ∧ σ.val b = 0 := fun d g1 g2 b g3 =>
      let ⟨g4, g5⟩ := h.sheds h0 d g1 g2 b g3
      have g6 := (hσ.own b).mpr g4
      ⟨g6, (hval b g6).trans g5⟩
    exact ⟨fun d g1 g2 b g3 => (h4 d g1 g2 b (.inl g3)).1, fun d g1 g2 _ b g3 => h4 d g1 g2 b (.inr g3), nofun⟩

end Gabbro.Core.Lang.M0a.OnS
