module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Regions.Disjoint
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Speech
public import Core.Lang.M0a.Proofs.Image.Regions.Lent

/-
  What the host has given away at every step of a run of several contexts (`Cast.Lent`): the rooms of the running
  threads, from the call that maps one to the call that asks the host to take it back, and nothing else.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (HeldMap CrashBetween)
open Gabbro.Core.S.Ledger (How Sites Sight Few Book Annals howOf norm)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {g g' : Tale} {i j k n : Nat} {o : How} {μ ν : Sight} {t t' u : S.Thread} {tr : S.STrace}
  {r x : Nat × Nat} {args : List Nat} {ls : List (Nat × Nat × Nat)} {needs : Nat → List Nat}

/-- A thread that ends has no room. -/
theorem Cast.Turn.emptied (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (hd : t'.done = true) :
    (γ k).rooms = [] ∧ (γ' k).rooms = [] := by
  cases T.done.mp hd
  rcases T.tale with ⟨v, hv, ha⟩ | ⟨_, h, _⟩
  · rw [← Tale.rooms_on hv]
    generalize ({ γ k with line := v } : Tale) = g at ha
    generalize γ' k = g' at ha
    cases ha with
    | exit _ hd h _ hu =>
      have h' := hu.rooms_eq.trans h
      rcases hd with rfl | ⟨rfl, _⟩ <;> exact ⟨h, h'⟩
  · cases h

section turn

variable (O : Z.Ok img os hw Q) (hap : S.Ledger.Apart os) (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t')

include O hap T

/-- A call that maps a range gives its thread that room. -/
theorem Cast.Turn.mapped_by {m r : Nat} {ps : List S.Pending} (he : e = .call j m args r ps)
    (hm : os.maps m args r = some x) : ∃ b n, x = (8 * b, 8 * n) ∧ (γ' k).rooms = (b, n) :: (γ k).rooms ∧ 0 < n ∧
      ∀ y ∈ s.mapped, 8 * b + 8 * n ≤ y.1 ∨ y.1 + y.2 ≤ 8 * b := by
  have H := O.host
  have key : ∃ b n, (γ' k).due = .room b n ∧ (γ k).due = .no := by
    subst he
    obtain ⟨_, h1, h2, h3⟩ := T.called
    have no : ∀ {m' a k'}, Asks img μ m' k' a → k' ≠ 2 → k' ≠ 5 → False := fun h4 h5 h6 => by
      have h7 : m ≠ 2 := fun h => h5 (h4.num.symm.trans (h1.trans h))
      have h8 : m ≠ 5 := fun h => h6 (h4.num.symm.trans (h1.trans h))
      cases (H.maps_other h7 h8 args r).symm.trans hm
    rcases T.tale with ⟨v, _, ha⟩ | ⟨h7, _⟩
    · generalize hg : ({ γ k with line := v } : Tale) = g at ha
      rw [show (γ k).due = g.due by rw [← hg]]
      generalize γ' k = g' at ha
      cases ha with
      | held h4 | drop h4 | given h4 | enter h4 | leave h4 | lent h4 | noted h4 | lock _ h4 | unlock _ h4 =>
        exact absurd h3 h4.code
      | unmap h4 | asked h4 | denied h4 | send h4 | look h4 | miss h4 | wait h4 | intr h4 | exit h4
        | joined _ _ _ h4 | started _ _ _ h4
        | refused _ _ _ h4 => exact (no h4 (by decide) (by decide)).elim
      | map => exact ⟨_, _, rfl, rfl⟩
      | @noRoom _ _ _ _ n h4 _ _ h5 =>
        obtain ⟨r', h6, h7, _, _, h8, _⟩ := h4.answer T.stepped T.sees (T.saw nofun)
        cases h6
        refine absurd hm ?_
        rw [(H.maps_two t.args r).2 fun h9 => ?_]
        · exact nofun
        · have h10 : t.args.getD 0 0 = 8 * n := h8
          obtain ⟨b, rfl⟩ := fits_word h9
          rw [h10] at h9
          exact h5 b h7 (fits_maps.mp h9)
    · exact absurd h3 h7.1.2
  obtain ⟨b, n, h1, h2⟩ := key
  cases T.traded O hap with
  | kept _ _ _ h3 => cases h2.symm.trans (h3 b n h1).1
  | map h3 _ _ h5 _ _ h6 h7 h8 =>
    cases he.symm.trans h7
    cases hm.symm.trans h8
    exact ⟨_, _, rfl, h5, h3, h6⟩
  | unmap h3 => cases h2.symm.trans h3

end turn

/-- What the host has given away before step `n`: the rooms of the running threads, each by one call. -/
structure Cast.Lent (tr : S.STrace) (img : S.SImage) (n : Nat) (γ : Nat → Tale) (s : S.SState) : Prop where
  kept : ∀ j a l, HeldMap tr img j n a l → ∃ k t r, s.threads k = some t ∧ t.done = false ∧ r ∈ (γ k).rooms ∧
    a = 8 * r.1 ∧ l = 8 * r.2
  once : ∀ j j' a l, HeldMap tr img j n a l → HeldMap tr img j' n a l → j = j'

/-- Behind a crash nothing is held. -/
theorem lent_crash (hq : tr[n]? = some (s, .crash)) : Cast.Lent tr img (n + 1) γ' s' := by
  have none_ : ∀ {j a l}, ¬ HeldMap tr img j (n + 1) a l := fun {j a l} h => by
    obtain ⟨⟨_, _, _, _, _, _, h4, _⟩, h5, h6, _⟩ := h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h5) with h7 | rfl
    · exact h6 ⟨n, s, h7, Nat.lt_succ_self n, hq⟩
    · cases hq.symm.trans h4
  exact ⟨fun _ _ _ h => (none_ h).elim, fun _ _ _ _ h => (none_ h).elim⟩

/-- **What the host has given away, step by step.** -/
theorem Cast.Lent.turn (O : Z.Ok img os hw Q) (hap : S.Ledger.Apart os) (E : Z.Estate γ s)
    (h : Cast.Lent tr img n γ s) (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (hq : tr[n]? = some (s, e)) :
    Cast.Lent tr img (n + 1) γ' s' := by
  -- a room of before is one behind the step, or the step is the call that gives it back
  have stay : ∀ {i u r}, s.threads i = some u → u.done = false → r ∈ (γ i).rooms →
      ¬ (∃ a args ps, e = .call k 10 args a ps ∧ os.unmaps 10 args = some (8 * r.1, 8 * r.2)) →
        ∃ k t q, s'.threads k = some t ∧ t.done = false ∧ q ∈ (γ' k).rooms ∧ q = r := fun {i u r} h1 h2 h3 h4 => by
    by_cases hi : i = k
    · subst hi
      have hd : t'.done = false := by
        rcases Bool.eq_false_or_eq_true t'.done with hd | hd
        · rw [(T.emptied hd).1] at h3
          cases h3
        · exact hd
      refine ⟨_, _, r, T.stepped.behind, hd, ?_, rfl⟩
      cases T.traded O hap with
      | kept h5 => exact (h5 r).mpr h3
      | map _ _ _ h5 => rw [h5]; exact .tail _ h3
      | @unmap b m a args _ _ h5 h6 h7 =>
        rw [h5] at h3
        rcases List.mem_cons.mp h3 with rfl | h3
        · exact absurd ⟨a, args, _, h6, h7⟩ h4
        · exact h3
    · obtain ⟨h5, h6⟩ := T.others i hi u h1
      exact ⟨i, u, r, h5, h2, h6 ▸ h3, rfl⟩
  have old : ∀ {j a l}, HeldMap tr img j n a l → HeldMap tr img j (n + 1) a l → ∃ k t r, s'.threads k = some t ∧
      t.done = false ∧ r ∈ (γ' k).rooms ∧ a = 8 * r.1 ∧ l = 8 * r.2 := fun {j a l} h1 h2 => by
    obtain ⟨i, u, r, h3, h4, h5, rfl, rfl⟩ := h.kept _ _ _ h1
    obtain ⟨k', t₁, _, h6, h7, h8, rfl⟩ := stay h3 h4 h5 fun ⟨a, args, ps, h6, h7⟩ =>
      h2.2.2.2 n s k 10 args a ps h1.2.1 (Nat.lt_succ_self n) (h6 ▸ hq) ((O.host.img_unmaps _ _).trans h7)
    exact ⟨k', t₁, _, h6, h7, h8, rfl, rfl⟩
  -- a range the step maps
  have new : ∀ {a l}, HeldMap tr img n (n + 1) a l → ∃ b m, a = 8 * b ∧ l = 8 * m ∧
      (γ' k).rooms = (b, m) :: (γ k).rooms ∧ 0 < m ∧ ∀ y ∈ s.mapped, 8 * b + 8 * m ≤ y.1 ∨ y.1 + y.2 ≤ 8 * b :=
          fun {a l} h1 => by
    obtain ⟨⟨_, _, _, _, _, _, h2, h3⟩, _⟩ := h1
    cases hq.symm.trans h2
    obtain ⟨b, m, h4, h5⟩ := T.mapped_by O hap rfl ((O.host.img_maps _ _ _).symm.trans h3)
    cases h4
    exact ⟨b, m, rfl, rfl, h5⟩
  have fresh : ∀ {j a l}, HeldMap tr img n (n + 1) a l → ¬ HeldMap tr img j n a l := fun {j a l} h1 h2 => by
    obtain ⟨b, m, rfl, rfl, _, h3, h4⟩ := new h1
    obtain ⟨i, u, r, h5, h6, h7, h8, h9⟩ := h.kept _ _ _ h2
    have h10 := h4 _ (E.housed.room h5 h6 r h7).2.1
    rw [← h8, ← h9] at h10
    exact h10.elim (fun h => Nat.not_lt_of_le h (Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos 7) h3)))
      fun h => Nat.not_lt_of_le h (Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos 7) h3))
  refine ⟨fun j a l h1 => ?_, fun j j' a l h1 h2 => ?_⟩
  · rcases held_before h1 with rfl | h3
    · obtain ⟨b, m, h4, h5, h6, _⟩ := new h1
      refine ⟨k, t', (b, m), T.stepped.behind, ?_, by rw [h6]; exact .head _, h4, h5⟩
      rcases Bool.eq_false_or_eq_true t'.done with hd | hd
      · cases h6.symm.trans (T.emptied hd).2
      · exact hd
    · exact old h3 h1
  · rcases held_before h1 with rfl | h3 <;> rcases held_before h2 with rfl | h4
    · rfl
    · exact (fresh h1 h4).elim
    · exact (fresh h2 h3).elim
    · exact h.once _ _ _ _ h3 h4

end Gabbro.Core.Lang.M0a.OnS
