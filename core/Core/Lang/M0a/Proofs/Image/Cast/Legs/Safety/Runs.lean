module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Access

/-
  **Who gets the place of a lock runs** (`Cast.receiver`, `Cast.maker_runs`): a context that is handed one waits for
  the gate, which the one that hands it still holds, and context `0`, to which it comes back, has yet to end it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Book Annals howOf)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {a b c i j k l m n : Nat} {u u' : S.Thread}
  {r : Nat × Nat} {tr : S.STrace} {needs : Nat → List Nat} {ls : List (Nat × Nat × Nat)} {x y : List Exchange}
  {w : List (Nat × Exchange)} {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState}

/-- Where dull exchanges follow and the first of all is a take of the gate, that one came before them. -/
theorem gate_first {v : Option Nat} {t : List Exchange} (hy : ∀ e ∈ y, ¬ Loud e) (h : x ++ y = .lock 0 v :: t) :
    ∃ t', x = .lock 0 v :: t' := by
  cases x with
  | nil => exact absurd trivial (hy (.lock 0 v) (by rw [show y = _ from h]; exact .head _))
  | cons z x => exact ⟨x, by rw [(List.cons.inj h).1]⟩

variable (O : Z.Ok img os hw Q) (R : Z.Orders needs) (P : Z.Plots ls) (N : Z.Racked) (G : Z.Gives)
  (hap : S.Ledger.Apart os) (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)

include h

/-- A thread that runs and later is over ended in between. -/
theorem Cast.died (hs : Smooth tr a b) (hab : a ≤ b) (hu : (V a).threads k = some u) (hd : u.done = false) :
    b ≤ tr.length → (V b).threads k = some u' → u'.done = true → ∃ i s e, a ≤ i ∧ i < b ∧ tr[i]? = some (s, e) ∧
      howOf os e = some (k, .gone) := by
  induction b, hab using Nat.le_induction generalizing u' with
  | base =>
    intro _ h1 h2
    cases h1.symm.trans hu
    cases h2.symm.trans hd
  | succ b hab ih =>
    intro hb h1 h2
    have hs' := hs.sub (Nat.le_refl a) (Nat.le_succ b)
    obtain ⟨v, h3, _⟩ := Cast.slot h hs' hab hu (Nat.le_of_succ_le hb)
    cases h4 : v.done with
    | true =>
      obtain ⟨i, s, e, h5, h6, h7⟩ := ih hs' (Nat.le_of_succ_le hb) h3 h4
      exact ⟨i, s, e, h5, Nat.lt_succ_of_lt h6, h7⟩
    | false =>
      obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[b]? = some q := ⟨_, List.getElem?_eq_getElem hb⟩
      obtain ⟨rfl, hp, ⟨rfl, _⟩ | ⟨he, _⟩⟩ := Cast.went h hb hq
      · exact absurd hq (hs b _ hab (Nat.lt_succ_self b))
      obtain ⟨v', h5, _, h6⟩ := S.Ledger.calm_thread hp he.calm h3
      cases h5.symm.trans h1
      rcases h6 with h6 | ⟨nn, args, r, ps, rfl, h6, _⟩
      · cases h2.symm.trans (h6.trans h4)
      · exact ⟨b, _, _, hab, Nat.lt_succ_self b, hq, by rw [howOf, if_pos h6]⟩

include O R P N hap

/-- **Who made a region that did not end runs, and has it.** -/
theorem Cast.maker_has (M : Made tr img i m k r) (hi : i ≤ tr.length) : ∃ u, (V i).threads k = some u ∧
    u.done = false ∧ Z.Hand (γ i k) r := by
  obtain ⟨j, q, h1, h7, h2, h3⟩ := (Cast.fates O R P N hap h i hi).2 m M.lt _ _ _ M.alloc M.smooth.calm
  cases M.thread.symm.trans h2
  have h1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) h1
  have ended : ∀ {f}, S.FreesFrom tr img m f (8 * q.1) → f < i → False := fun h4 h5 =>
    M.opened.whole _ h4.1 h5 (h1 ▸ h4.2.1.elim (fun h => .inl ⟨_, h⟩) fun h => .inr (.inr h))
  cases h3 with
  | live h4 h5 h6 =>
    exact ⟨_, h4, h5, (Prod.ext h1 (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) h7) : r = q) ▸ h6⟩
  | fixed h4 h5 => exact (ended h4 h5).elim
  | room h4 h5 => exact (ended h4 h5).elim

theorem Cast.maker_runs (M : Made tr img i m k r) (hi : i ≤ tr.length) : ∃ u, (V i).threads k = some u ∧
    u.done = false := let ⟨u, h1, h2, _⟩ := Cast.maker_has O R P N hap h M hi; ⟨u, h1, h2⟩

include G

/-- **The context a place is handed to runs**: it waits for the gate. -/
theorem Cast.receiver (hE : S.LockExclusive tr img) (hi : i ≤ tr.length) (L : Z.Log tr img γ V i 0 w)
    (hy : ∀ e ∈ y, ¬ Loud e) (he : Enclosed (w.map Prod.snd ++ y) c) (hl : l ∈ Z.gifts c) :
    ∃ j u, (V i).threads j = some u ∧ u.done = false ∧ (γ i j).ctx = c := by
  obtain ⟨t1, v, t2, a1, a2, a3⟩ := he
  obtain ⟨w₁, a₀, w₂, rfl, rfl⟩ := split_log a1 hy
  rw [startsOf_append, starts_dull hy, List.append_nil] at a3
  obtain ⟨⟨b, e⟩, a4, a5⟩ := List.mem_map.mp (mem_startsOf a3)
  cases a5
  have a6 := L.sorted
  rw [List.pairwise_append] at a6
  have a7 : a₀ ≤ b := (List.pairwise_cons.mp a6.2.1).1 _ a4
  obtain ⟨b1, b2, b3, r₀, b4⟩ := L.seen (a₀, .lock 0 v) (List.mem_append_right _ (.head _))
  obtain ⟨c1, c2, c3, j, u, c4, c5, c6⟩ := L.seen (b, .start c true) (List.mem_append_right _ (.tail _ a4))
  replace c1 : b < i := c1
  replace c2 : tr.thread b = some 0 := c2
  replace c3 : Smooth tr b i := c3
  replace c4 : (V b).threads j = none := c4
  replace c5 : (V (b + 1)).threads j = some u := c5
  replace c6 : γ (b + 1) j = Z.start c := c6
  have c7 : (γ (b + 1) j).ctx = c := by rw [c6]; rfl
  have st := c3.sub (Nat.le_succ b) (Nat.le_refl i)
  obtain ⟨u', d1, _, d2, _⟩ := Cast.slot h st c1 c5 hi
  refine ⟨j, u', d1, ?_, d2.trans c7⟩
  cases d3 : u'.done with
  | false => rfl
  | true =>
    exfalso
    -- a thread that is over took the gate after its start, while context `0` holds it
    have d4 : u.done = false := by
      obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[b]? = some q := ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le c1 hi)⟩
      obtain ⟨rfl, hp, ⟨rfl, _⟩ | ⟨he, ⟨h2, _⟩ | ⟨_, _, _, _, _, _, T⟩⟩⟩ := Cast.went h (Nat.lt_of_lt_of_le c1 hi) hq
      · exact absurd hq (c3 b _ (Nat.le_refl b) c1)
      · obtain ⟨_, _, _, _, _, rfl, _⟩ := S.Ledger.calm_none hp he.calm c4 (by rw [c5]; exact nofun)
        cases h2
      · exact (T.born j u c4 c5).1
    obtain ⟨e, s, ev, e1, e2, e3, e4⟩ := Cast.died h st c1 c5 d4 hi d1 d3
    obtain ⟨w', L'⟩ := Cast.left O R P N G hap h e3 e4
    have e5 : (γ e j).ctx = c := by
      obtain ⟨_, _, _, h1, _⟩ := Cast.slot h (st.sub (Nat.le_refl _) (Nat.le_of_lt e2)) e1 c5
        (Nat.le_trans (Nat.le_of_lt e2) hi)
      exact h1.trans c7
    obtain ⟨a, _, f1, f2, f3, _, fs, ⟨r, f4⟩, _⟩ := L'.gate G (e5.symm ▸ hl)
    have f5 := Nat.lt_trans f1 f2
    have f6 : b < a := Nat.lt_of_not_le fun h1 => by
      obtain ⟨_, h2, _⟩ := Cast.op_slot O R h f4 f3
      cases (Cast.no_slot h (fs.sub (Nat.le_refl a) (Nat.le_trans (Nat.le_succ b) e1)) h1
        (Nat.le_trans (Nat.le_of_lt c1) hi) c4).symm.trans h2
    rcases hE a₀ a 0 j 0 r₀ r (Nat.lt_of_le_of_lt a7 f6) b2 b4 f3 f4 with ⟨t, g1, g2, g3, g4⟩ | ⟨m, z, g1, g2, g3⟩
    · have g3 := S.shb_lt g3
      have g4 : t < i := Nat.lt_trans (S.shb_lt g4) (Nat.lt_trans f5 e2)
      obtain ⟨v', g5⟩ := L.all t g4 g1 (b3.sub (Nat.le_of_lt g3) (Nat.le_refl i)) 0 g2
      rcases List.mem_append.mp g5 with g5 | g5
      · exact Nat.not_lt_of_le (a6.2.2 _ g5 _ (.head _)) g3
      · rcases List.mem_cons.mp g5 with g5 | g5
        · cases g5
        · exact a2 v' (List.mem_append_left _ (List.mem_map.mpr ⟨_, g5, rfl⟩))
    · exact b3 m z (Nat.le_of_lt g1) (Nat.lt_trans g2 (Nat.lt_trans f5 e2)) g3

end Gabbro.Core.Lang.M0a.OnS
