module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Opened

/-
  What a thread keeps: a region that was given to it, or that it made, stays its own while it runs, does not give the
  region away and nobody ends it (`Cast.unlost`); so it holds what it made with the right to write (`Cast.owned`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (SHb Allocates EndsRegion CrashBetween HoldsWith LiveAt LosesAt)
open Gabbro.Core.S.Ledger (How Sites Sight Few Book Annals howOf)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {b g i j k l m n : Nat} {u : S.Thread}
  {r : Nat × Nat} {tr : S.STrace} {needs : Nat → List Nat} {ls : List (Nat × Nat × Nat)}

/-- What is held with the right to write is held with any. -/
theorem holds_less (h : HoldsWith tr img k b i true) : ∀ w, HoldsWith tr img k b i w := by
  generalize hv : true = v at h
  induction h with
  | given h1 h2 h3 h4 h5 =>
    subst hv
    exact fun w => .given h1 h2 h3 (fun _ => h4 rfl) h5
  | stopped h1 h2 h3 h4 _ h5 ih => exact fun w => .stopped h1 h2 h3 h4 (ih hv w) h5

section run

variable {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q) (R : Z.Orders needs)
  (P : Z.Plots ls) (N : Z.Racked) (G : Z.Gives) (hap : S.Ledger.Apart os)
  (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)

include O h

/-- A thread that runs did not end since the last crash. -/
theorem Cast.unended (hs : Smooth tr l i) (h1 : l < i) (hi : i ≤ tr.length) (hu : (V i).threads k = some u)
    (hd : u.done = false) : ¬ tr.ends l k := fun h2 => by
  obtain ⟨e, hq, he, hk⟩ := Cast.ending O h rfl (.inl h2)
  have hl := (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨_, _, ⟨h3, _⟩ | ⟨_, ⟨h3, _⟩ | ⟨j, o, μ, ν, t, t', T⟩⟩⟩ := Cast.went h hl hq
  · rw [h3] at he
    cases he
  · cases h3.symm.trans he
  · cases he.symm.trans T.stepped.how
    obtain ⟨_, a1, _, _, a2⟩ := Cast.slot h (hs.sub (Nat.le_succ l) (Nat.le_refl i)) h1 T.stepped.behind hi
    cases a1.symm.trans hu
    cases hd.symm.trans (a2 (T.done.mpr rfl))

include R

variable (hp : ∀ i b, tr.op img i ≠ some (.protect b)) (hw' : ∀ i d, tr.op img i ≠ some (.switchDomain d))

include hp hw'

/-- **What a thread holds it keeps** while it runs, does not give it away, and nobody ends it. -/
theorem Cast.unlost (hs : Smooth tr g i) (hi : i ≤ tr.length) (hu : (V i).threads k = some u) (hd : u.done = false)
    (h1 : ∀ l, g < l → l < i → tr.thread l = some k → ∀ d w, tr.op img l ≠ some (.give d b false w))
    (h2 : ∀ l, SHb tr img g l → SHb tr img l i → ¬ EndsRegion tr img l b) :
    ∀ l, SHb tr img g l → SHb tr img l i → ¬ LosesAt tr img k b l := by
  intro l h3 h4 h5
  have h6 := S.shb_lt h3
  have h7 := S.shb_lt h4
  rcases h5 with ⟨h5, d, w, h8⟩ | h5 | ⟨_, _, _, h5, _⟩ | h5 | h5 | h5 | ⟨d, _, h5⟩
  · exact h1 l h6 h7 h5 d w h8
  · exact h2 l h3 h4 h5
  · exact hp _ _ h5
  · exact h2 l h3 h4 (.inr (.inl h5))
  · exact Cast.unended O h (hs.sub (Nat.le_of_lt h6) (Nat.le_refl i)) h7 hi hu hd h5
  · exact Cast.no_stop O R h h5
  · exact hw' _ _ h5

include P N hap G

/-- **A thread holds what it made**, with the right to write. -/
theorem Cast.owned (h1 : Made tr img i m k r) (hk : tr.thread i = some k) (hu : (V i).threads k = some u)
    (hd : u.done = false) (hr : Z.Hand (γ i k) r) : HoldsWith tr img k (8 * r.1) i true := by
  have hi := Nat.le_of_lt (S.Ledger.thread_lt hk)
  refine .given (same_thread h1.lt h1.thread hk) h1.smooth.calm (.inl ⟨_, _, h1.alloc, h1.thread, rfl⟩) id
    (Cast.unlost O R h hp hw' h1.smooth hi hu hd (fun l h2 h3 hl d w h4 => ?_)
      fun l h2 h3 h4 => h1.opened.whole l (S.shb_lt h2) (S.shb_lt h3) h4)
  obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[l]? = some q := ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le h3 hi)⟩
  obtain ⟨rfl, j, o, μ, ν, t, t', _, T, hc, _⟩ := Cast.at_turn O R h hq (op_how hq h4)
  cases hl.symm.trans (thread_how hq T.stepped.how)
  obtain ⟨_, L⟩ := Cast.logged O R h G N l (Nat.le_trans (Nat.le_of_lt h3) hi) k t T.stepped.before
  obtain ⟨y, a, _, a1, ⟨_, _, _, _, a2, _⟩ | ⟨a2, _, a3, _⟩⟩ := T.gives O G N hc hq L.tells L.keyed h4
  · cases a2
  obtain ⟨a4, a5⟩ := G.seat hc a a3
  have a6 := O.latched.under (.cell a) a4
  rw [show S.word (8 * Z.latch (.cell a)) = 8 * Z.latch (.cell a) from Nat.mod_eq_of_lt a6.2.2] at a1
  replace a1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) a1
  obtain ⟨_, b1, _, b2, _⟩ := Cast.slot h (h1.smooth.sub (Nat.le_of_lt h2) (Nat.le_refl i)) (Nat.le_of_lt h3)
    T.stepped.before hi
  have E := (Cast.fates O R P N hap h i hi).1
  have a7 : Z.Fixed 0 (Z.seat a) := .inr ⟨rfl, rfl, a, a5⟩
  rcases hr.owns with hr | hr
  · rcases hr.off O.latched P a7 (E.mem hu) O.main with ⟨b3, _⟩ | b3
    · exact a2 (b2.symm.trans b3)
    · exact absurd a1 (off_ne b3 hr.pos a7.pos)
  · exact absurd (a1 ▸ E.high hu hd r hr) (Nat.not_le_of_lt a6.2.1)

end run

end Gabbro.Core.Lang.M0a.OnS
