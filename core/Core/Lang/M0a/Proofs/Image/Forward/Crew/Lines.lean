module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Goes
public import Core.Lang.M0a.Proofs.Image.Forward.Moves.Drive

/-
  An instruction of machine S that shows something of the lines, where the thread told a line before `u` and no line
  behind `u` shows nothing: it leaves the lines at or before `u` (`Paces`), or it is the line `u` itself
  (`Cast.Acts.paces`); so what the lines behind it are is known from what the machine A does at `u`.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight)

/-- The next line shows something, or there is none. -/
def Shut (u : Mid) : Prop := ∀ v, ¬ Hush u v

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {c : Nat} {J : List Nat} {d : Due}
  {u v w : Mid} {σ τ : Sight} {o : How} {g' : Tale} {e : Option Deed}

/-- An instruction before the line `u` that shows nothing of the lines: the marks that were due come with it, it gives
    no lock back, and it starts no thread. The memory of a place is granted only by the answer of the host. -/
structure Paces (img : S.SImage) (os : S.Os) (hw : S.SHw) (u : Mid) (σ τ : Sight) (o : How) (c : Nat) (J : List Nat)
    (d : Due) (g' : Tale) : Prop where
  on : o = .on
  ctx : g'.ctx = c
  kids : g'.kids = J
  line : Relation.ReflTransGen Hush g'.line u
  due : g'.due = .no ∨ g'.due = .left ∨ g'.due = d ∨
    g'.due = .granted ∧ ∃ a, Asks img σ none commitCall a ∧ τ.t.reg .rax = committed
  marks : ∃ mk, Reveals img os hw σ τ o c [] mk ∧ mk ++ owe g'.due = owe d
  keeps : ∀ l, img.ann σ.t.rip ≠ some (.release l)
  calls : img.code σ.t.rip = some .syscall → σ.t.reg .rax ≠ 3

theorem Paces.bears {m : S.SOp} {d' : Due} (h : Bears img σ m) (hm : ∀ l, m ≠ .release l)
    (h1 : Relation.ReflTransGen Hush v u) (h2 : (sMarkOf (m.read σ.t)).toList ++ owe d' = owe d)
    (h3 : d' = .no ∨ d' = .left ∨ d' = d) : Paces img os hw u σ τ .on c J d ⟨c, J, v, d'⟩ :=
  ⟨rfl, rfl, rfl, h1, h3.imp id fun h => h.imp id .inl, ⟨_, h.reveals, h2⟩,
    fun l h' => hm l (Option.some.inj (h.ann.symm.trans h')), fun h' => absurd h' h.code⟩

theorem Paces.asks {n a : Nat} {d' : Due} (H : Hosted img os hw) (h : Asks img σ none n a)
    (hn : n = 2 ∨ n = 10 ∨ n = commitCall) (h1 : Relation.ReflTransGen Hush v u) (h2 : owe d' = owe d)
    (h3 : d' = .no ∨ d' = .granted ∧ n = commitCall ∧ τ.t.reg .rax = committed) :
    Paces img os hw u σ τ .on c J d ⟨c, J, v, d'⟩ :=
  ⟨rfl, rfl, rfl, h1, h3.elim .inl fun h' => .inr (.inr (.inr ⟨h'.1, a, h'.2.1 ▸ h, h'.2.2⟩)),
    ⟨_, h.plain H (hn.imp id fun h => .inr (h.imp id .inr)), h2⟩,
    fun l h' => (nomatch h.ann.symm.trans h'), fun _ h' => by
      rcases hn with rfl | rfl | rfl <;> cases h.num.symm.trans h'⟩

/-- A line that shows something is the last before `u`. -/
theorem Shut.at_ (hv : Relation.ReflTransGen Hush v u) (h : v.Step e w) (hq : ¬ Quiet e)
    (hr : ∀ b n, e = some (.room b n) → n ≤ mapWords) : v = u ∧ u.over = false := by
  have h0 := h.source
  rcases Relation.ReflTransGen.cases_head hv with h1 | ⟨x, h1, _⟩
  · exact ⟨h1, h1 ▸ h0⟩
  · exfalso
    cases h1 with
    | quiet h2 h3 =>
      rcases step_det h h2 with ⟨rfl, _⟩ | ⟨n, h4, h5, _⟩ | ⟨_, _, _, _, rfl, _⟩
      · exact hq h3
      · rcases h5 with rfl | ⟨_, rfl⟩
        · rcases h4 with rfl | ⟨b, rfl⟩
          · exact hq h3
          · exact Nat.not_lt_of_le (hr b n rfl) h3
        · exact h3
      · exact h3
    | pick => cases h

/-- A quiet step of the lines is one towards `u`. -/
theorem Shut.past (hu : Shut u) (hv : Relation.ReflTransGen Hush v u) (h : v.Step e w) (hq : Quiet e) :
    Relation.ReflTransGen Hush w u := by
  rcases Relation.ReflTransGen.cases_head hv with rfl | ⟨x, h1, h2⟩
  · exact absurd (.quiet h hq) (hu w)
  · cases Hush.same (.quiet h hq) h1
    exact h2

/-- A line of the thin forms that shows a mark is the last before `u`. -/
theorem Shut.more {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {x : Extra} {on : x.on = true} {k : KCode}
    {K : List KCode} (hv : Relation.ReflTransGen Hush ⟨R, B, L, .atom (.more x on) k, K, false⟩ u)
    (hx : ∀ a i, x ≠ .pick a i) : ⟨R, B, L, .atom (.more x on) k, K, false⟩ = u ∧ u.over = false := by
  rcases Relation.ReflTransGen.cases_head hv with h1 | ⟨x, h1, _⟩
  · exact ⟨h1, h1 ▸ rfl⟩
  · cases h1 with
    | quiet h2 => cases h2
    | pick => exact absurd rfl (hx _ _)

/-- **An instruction before the line `u` shows nothing of the lines, or it is that line**, or the call that ends the
    thread, where the lines come to their end. -/
theorem _root_.Gabbro.Core.Lang.M0a.OnS.Cast.Acts.paces (H : Hosted img os hw) (hu : Shut u)
    (hv : Relation.ReflTransGen Hush v u) (ha : Z.Acts img Q σ τ o ⟨c, J, v, d⟩ g') :
    Paces img os hw u σ τ o c J d g' ∨ (v = u ∧ u.over = false) ∨
      o = .gone ∧ g' = ⟨c, J, u, d⟩ ∧ u.over = true ∧ u.rooms = [] ∧
      (∀ l, u.regs.mine l = none) ∧ Reveals img os hw σ τ o c [] [] ∧ Asks img σ none 4 0 := by
  cases ha with
  | held h1 h2 h3 => exact .inr (.inl (Shut.at_ hv h3 id nofun))
  | drop h1 h2 h3 h4 => exact .inr (.inl (Shut.at_ hv h4 id nofun))
  | given h1 h2 h3 => exact .inl (.bears h1 nofun hv (by rw [room_read h3]; rfl) (.inl rfl))
  | @enter _ _ _ r l h1 =>
    refine .inl (.bears h1 nofun hv ?_ (.inl rfl))
    rw [show sMarkOf ((Gabbro.Core.S.SOp.alloc r l 0 Gabbro.Core.S.privateKind 0).read σ.t) = none from if_pos rfl]
    rfl
  | leave h1 => exact .inl (.bears h1 nofun hv rfl (.inr (.inl rfl)))
  | lent h1 => exact .inl (.bears h1 nofun hv rfl (.inr (.inr rfl)))
  | noted h1 h2 h3 =>
    refine .inr (.inl ?_)
    cases h3 with
    | more hd hs => exact Shut.more hv fun a i he => by subst he; cases hs
    | free =>
      rcases Relation.ReflTransGen.cases_head hv with h4 | ⟨_, h4, _⟩
      · exact ⟨h4, h4 ▸ rfl⟩
      · cases h4 with
        | quiet h5 h6 => cases h5; exact h6.elim
  | map h1 h2 h3 =>
    refine .inr (.inl (Shut.at_ hv h3 id fun b' n' he => ?_))
    cases he
    cases h3 with
    | room _ _ h4 => exact Nat.le_trans (Nat.le_add_left _ _) h4.2.2
  | @noRoom _ _ _ v' n h1 h2 h3 =>
    by_cases h4 : mapWords < n
    · exact .inl (.asks H h1 (.inl rfl) (hu.past hv h3 h4) rfl (.inl rfl))
    · exact .inr (.inl (Shut.at_ hv h3 h4 nofun))
  | unmap h1 => exact .inl (.asks H h1 (.inr (.inl rfl)) hv rfl (.inl rfl))
  | asked h1 h2 => exact .inl (.asks H h1 (.inr (.inr rfl)) hv rfl (.inr ⟨rfl, rfl, h2⟩))
  | denied h1 _ h2 => cases h2 with | place => exact .inr (.inl (Shut.more hv nofun))
  | send h1 _ _ _ _ h2 => exact .inr (.inl (Shut.at_ hv h2 id nofun))
  | look h1 _ h2 | miss h1 _ h2 | wait h1 h2 | intr h1 h2 => exact .inr (.inl (Shut.at_ hv h2 id nofun))
  | lock | unlock | started | refused | joined => exact .inr (.inl (Shut.more hv nofun))
  | @exit _ _ _ v' _ h1 h2 h3 h4 h5 h6 =>
    have h7 := hu.past hv h5 trivial
    have h8 : v' = u := by
      rcases Relation.ReflTransGen.cases_head h7 with h8 | ⟨_, h8, _⟩
      · exact h8
      · cases h8 with
        | quiet h9 => cases h6.symm.trans h9.source
        | pick => cases h6
    subst h8
    exact .inr (.inr ⟨rfl, rfl, h6, h5.rooms_eq.trans h3, fun l => (congrFun h5.mine l).trans (h4 l),
      h1.quiet H (.inr (.inr rfl)), h1⟩)

end Gabbro.Core.Lang.M0a.OnS.Forward
