module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Held

/-
  Every region a thread makes lies in memory that was mapped before and still is (`Cast.mapped`): one at a fixed place
  in what the loader mapped, which no call gives back (`Cast.stays_loaded`), and a room in what a call of its thread
  mapped (`Cast.roomed`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (SHb Allocates CrashBetween Unmaps)
open Gabbro.Core.S.Ledger (How Sites Sight Few Book Annals howOf)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {a b c i j k l m n : Nat} {o : How} {μ ν : Sight} {t t' u : S.Thread} {r q p : Nat × Nat}
  {tr : S.STrace} {needs : Nat → List Nat} {ls : List (Nat × Nat × Nat)}
  {args : List Nat} {ps : List S.Pending}

theorem unmaps_how (hq : tr[n]? = some (s, e)) (h : Unmaps tr img n p) : howOf os e ≠ none := fun h1 => by
  obtain ⟨_, _, _, _, _, h2, _⟩ := h
  cases hq.symm.trans h2
  cases h1

/-- A call that asks to give memory back asks for the room whose mark ended. -/
theorem Cast.Turn.returned (O : Z.Ok img os hw Q) (hap : S.Ledger.Apart os)
    (T : Z.Turn img os hw Q s (.call j a args b ps) s' γ γ' k o μ ν t t') (h : img.io.unmaps a args = some p) :
    ∃ r, p = (8 * r.1, 8 * r.2) ∧ (γ k).due = .gone r.1 r.2 ∧ (γ k).rooms = r :: (γ' k).rooms := by
  rw [O.host.img_unmaps] at h
  cases T.traded O hap with
  | kept _ _ h4 => cases (h4 _ _ _ _ _ rfl).symm.trans h
  | map _ _ _ _ _ _ _ h4 =>
    cases h4
    cases (O.host.unmaps_other (n := 2) (by decide) _).symm.trans h
  | @unmap b m _ _ h4 _ h5 h6 h7 =>
    cases h6
    exact ⟨(b, m), Option.some.inj (h.symm.trans h7), h4, h5⟩

/-- A call that gives memory back gives back the room whose mark ended. -/
theorem Cast.Turn.unmapped (O : Z.Ok img os hw Q) (hap : S.Ledger.Apart os)
    (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (hq : tr[n]? = some (s, e)) (h : Unmaps tr img n p) :
    ∃ r, p = (8 * r.1, 8 * r.2) ∧ (γ k).due = .gone r.1 r.2 ∧ (γ k).rooms = r :: (γ' k).rooms := by
  obtain ⟨_, _, _, _, _, h2, h3⟩ := h
  cases hq.symm.trans h2
  exact T.returned O hap h3

section run

variable {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q) (R : Z.Orders needs)
  (P : Z.Plots ls) (N : Z.Racked) (hap : S.Ledger.Apart os)
  (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)

include O R P N hap h

/-- What the loader mapped for the contexts stays. -/
theorem Cast.stays_loaded (h1 : Unmaps tr img n p) : 8 * Z.top ≤ p.1 := by
  have hn : n < tr.length := let ⟨_, _, _, _, _, h2, _⟩ := h1; (List.getElem?_eq_some_iff.mp h2).1
  obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
  obtain ⟨rfl, k, o, μ, ν, t, t', x, T, _⟩ := Cast.at_turn O R h hq (unmaps_how hq h1)
  obtain ⟨r, rfl, _, h2⟩ := T.unmapped O hap hq h1
  exact Nat.mul_le_mul_left 8 ((Cast.fates O R P N hap h n (Nat.le_of_lt hn)).1.high T.stepped.before T.runs r
    (by rw [h2]; exact .head _))

/-- **A room was mapped by a call of its thread**, and no call gave it back. -/
theorem Cast.roomed : ∀ n ≤ tr.length, ∀ k u r, (V n).threads k = some u → u.done = false → r ∈ (γ n k).rooms →
    ∃ m < n, tr.thread m = some k ∧ Smooth tr m n ∧ MapsAt tr img m (8 * r.1, 8 * r.2) ∧
      ∀ u, m < u → u < n → ¬ Unmaps tr img u (8 * r.1, 8 * r.2) := by
  intro n
  induction n with
  | zero =>
    intro _ k u r _ _ h1
    rw [h.tale, Z.start_rooms] at h1
    cases h1
  | succ n ih =>
    intro hn k u r hu hd hr
    have hn' := Nat.le_of_succ_le hn
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
    obtain ⟨rfl, hs, ⟨rfl, h2⟩ | ⟨he, h2⟩⟩ := Cast.went h hn hq
    · rw [h2, Z.start_rooms] at hr
      cases hr
    have hc : ∀ s, tr[n]? ≠ some (s, .crash) := fun s h3 => by
      cases hq.symm.trans h3
      exact he
    have stay : ∀ {u}, (V n).threads k = some u → u.done = false → r ∈ (γ n k).rooms →
        ¬ Unmaps tr img n (8 * r.1, 8 * r.2) → ∃ m < n + 1, tr.thread m = some k ∧ Smooth tr m (n + 1) ∧
          MapsAt tr img m (8 * r.1, 8 * r.2) ∧ ∀ u, m < u → u < n + 1 → ¬ Unmaps tr img u (8 * r.1, 8 * r.2) :=
      fun h3 h4 h5 h6 =>
        let ⟨m, a1, a2, a3, a4, a5⟩ := ih hn' _ _ r h3 h4 h5
        ⟨m, Nat.lt_succ_of_lt a1, a2, a3.next hc, a4, fun u b1 b2 =>
          (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ b2)).elim (a5 u b1) fun b3 => b3 ▸ h6⟩
    rcases h2 with ⟨h2, h3⟩ | ⟨j, o, μ, ν, t, t', T⟩
    · rw [h3] at hr
      cases h4 : (V n).threads k with
      | some u' =>
        obtain ⟨_, a1, _, _, a2⟩ := Cast.slot h (fun m s a1 a2 => by
          cases Nat.le_antisymm a1 (Nat.le_of_lt_succ a2)
          exact hc s) (Nat.le_succ n) h4 hn
        cases hu.symm.trans a1
        have h5 : u'.done = false := (Bool.eq_false_or_eq_true _).resolve_left fun h5 => by
          cases hd.symm.trans (a2 h5)
        exact stay h4 h5 hr fun h6 => unmaps_how hq h6 h2
      | none =>
        obtain ⟨_, _, _, _, _, rfl, _⟩ := S.Ledger.calm_none hs he.calm h4 (by rw [hu]; exact nofun)
        cases h2
    have E := (Cast.fates O R P N hap h n hn').1
    rcases T.rooms_from O hap E hq hu hd hr with ⟨v, h3, h4, h5⟩ | ⟨h3, h4, _⟩
    · refine stay h3 h4 h5 fun h6 => ?_
      obtain ⟨q, h7, _, h8⟩ := T.unmapped O hap hq h6
      have h9 : r = q := Prod.ext (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (congrArg Prod.fst h7))
        (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (congrArg Prod.snd h7))
      subst h9
      have hp := (E.housed.room h3 h4 r h5).1
      have h9 : r ∈ (γ n j).rooms := by rw [h8]; exact .head _
      by_cases hj : k = j
      · subst hj
        have h10 := E.housed.off h3 h4
        rw [h8] at h10
        exact Off.not_self ((List.pairwise_cons.mp h10).1 _ hr) hp
      · exact Off.not_self (E.housed.across h3 h4 T.stepped.before T.runs hj r h5 r h9) hp
    · refine ⟨n, Nat.lt_succ_self n, h3, fun m s h7 h8 => ?_, h4, fun u h7 h8 =>
        absurd h7 (Nat.not_lt_of_le (Nat.le_of_lt_succ h8))⟩
      cases Nat.le_antisymm h7 (Nat.le_of_lt_succ h8)
      exact hc s

/-- **Every region lies in mapped memory** where it is made. -/
theorem Cast.mapped (hl : img.loaded = os.loaded) (h1 : Allocates tr img c b a l) : S.Mapped tr img c := by
  obtain ⟨j, r, t, rfl, rfl, hj, h2, h3, h4, _, E⟩ := Cast.made O R P N hap h h1
  have hc := op_inside h1.choose_spec.choose_spec.choose_spec
  rcases h4 with h4 | h4
  · obtain ⟨n, h5, h6⟩ := O.loaded
    refine .inl ⟨_, _, _, _, h1, hl ▸ h6, Nat.mul_le_mul_left 8 ?_, ?_, fun u _ h7 => ?_⟩
    · rcases h4 with ⟨rfl, _⟩ | ⟨h4, _, x, h7⟩
      · exact (O.under _ (E.mem h2)).1
      · obtain ⟨h8, h9⟩ := O.latched.cells 0 O.main _ _ h7
        rw [h9]
        exact (O.latched.under (.cell x) h8).1
    · rw [← Nat.mul_add]
      exact Nat.le_trans (Nat.mul_le_mul_left 8 (h4.below O.latched P (E.mem h2))) h5
    · exact absurd (Cast.stays_loaded O R P N hap h h7)
        (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left O.some_ (Nat.succ_pos 7)))
  · obtain ⟨m, a1, a2, a3, ⟨s, k, n, args, x, ps, a4, a5⟩, a6⟩ :=
      Cast.roomed O R P N hap h c (Nat.le_of_lt hc) j t r h2 h3 h4
    exact .inr ⟨_, _, _, m, k, s, n, args, x, ps, _, _, h1, a4, a5, same_thread a1 a2 hj, a3.calm, Nat.le_refl _,
      Nat.le_refl _, a6⟩

end run

end Gabbro.Core.Lang.M0a.OnS
