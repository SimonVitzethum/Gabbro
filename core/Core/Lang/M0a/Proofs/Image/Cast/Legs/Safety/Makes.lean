module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Access
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Unwritten

/-
  Which regions a step makes (`Cast.Turn.kinds`): the room a call mapped for its thread, the private memory of a context
  that begins, or the place of a lock. A context makes its private memory once and each place once
  (`Cast.made_once`), so a region at a fixed place is made once in a start.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (Allocates CrashBetween)
open Gabbro.Core.S.Ledger (How Sites Sight Few Book Annals howOf)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {a b i j k l m n z : Nat} {s s' : S.SState}
  {e : S.SEv} {o : How} {μ ν : Sight} {t t' u : S.Thread} {r : Nat × Nat} {tr : S.STrace} {needs : Nat → List Nat}
  {ls : List (Nat × Nat × Nat)} {x : List Exchange}

/-- What a step makes: a room, private memory, or the place of a lock. -/
inductive Cast.Makes (Z : Cast) (g : Tale) (o : Option S.SOpV) (b z : Nat) : Prop where
  | room {c n : Nat} : g.due = .room c n → b = 8 * c → z = 8 * n → Makes Z g o b z
  | own : g.due = .before → b = 8 * (Z.img g.ctx).base → z = 8 * (Z.img g.ctx).marked → (Z.img g.ctx).marked ≠ 0 →
      Makes Z g o b z
  | place {a : Nat} : g.ctx = 0 → a ∈ Z.locks → a ≠ 0 → (Z.img 0).cell a = some (Z.latch (.cell a)) →
      b = 8 * Z.latch (.cell a) → z = 8 → (∃ ly, o = some (.alloc b z 0 0 a ly)) → Makes Z g o b z

/-- **Which regions a step makes.** -/
theorem Cast.Turn.kinds {γ γ' : Nat → Tale} (O : Z.Ok img os hw Q) (N : Z.Racked) (H : Z.Grounds ls)
    (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (hc : Z.mem (γ k).ctx) (ht : Z.Tells (γ k) x)
    (hq : tr[n]? = some (s, e)) (h : Allocates tr img n b z l) : Z.Makes (γ k) (tr.op img n) b z := by
  obtain ⟨a1, a2, a3, h⟩ := h
  have h0 := h
  rw [S.Ledger.op_read hq T.stepped.step T.stepped.before T.stepped.how] at h
  have hr : μ.t.rip = t.rip := by rw [T.sees]; rfl
  have hg : μ.t.reg = t.reg := by rw [T.sees]; rfl
  obtain ⟨op, h1, h2⟩ := Option.map_eq_some_iff.mp h
  rw [← hr] at h1
  rcases T.tale with ⟨v, hv, ha⟩ | ⟨h9, _⟩
  swap
  · cases h9.1.1.symm.trans h1
  obtain ⟨y, _, h3⟩ := ht.hush hv
  have key : Z.Makes { γ k with line := v } (tr.op img n) b z := by
    have hc : Z.mem ({ γ k with line := v } : Tale).ctx := hc
    generalize ({ γ k with line := v } : Tale) = g at ha h3 hc
    generalize γ' k = g' at ha
    cases ha with
    | held d1 | drop d1 | leave d1 | lent d1 | lock _ d1 | unlock _ d1 =>
      cases h1.symm.trans d1.ann
      cases h2
    | map d1 | noRoom d1 | asked d1 | denied d1 | unmap d1 | send d1 | look d1 | miss d1 | wait d1 | intr d1
      | exit d1 | joined _ _ _ d1
      | started _ _ _ d1 | refused _ _ _ d1 =>
      cases h1.symm.trans d1.ann
      try cases h2
    | given d1 d2 d3 =>
      cases h1.symm.trans d1.ann
      rw [hg] at d2 d3
      cases h2
      exact .room rfl d2 d3
    | enter d1 d2 d3 d4 =>
      cases h1.symm.trans d1.ann
      rw [hg] at d2 d3
      cases h2
      exact .own rfl d2 d3 d4
    | noted d1 d2 d3 =>
      cases h1.symm.trans d1.ann
      cases d3 with
      | free => cases h2
      | more hd hx =>
        cases hx with
        | place e1 e2 e3 =>
          have e4 := N.place hc (h3 rfl).here
          rw [d2, hg] at e2 e3
          obtain ⟨e5, rfl⟩ := O.latched.cells _ hc _ _ e1
          cases h2
          dsimp only at e4
          subst e4
          refine .place rfl e5 (fun e6 => ?_) e1 e2 e3 ⟨_, h0⟩
          subst e6
          cases H.gate.symm.trans e1
        | _ => cases h2
  cases key with
  | room c1 c2 c3 => exact .room c1 c2 c3
  | own c1 c2 c3 c4 => exact .own c1 c2 c3 c4
  | place c1 c2 c3 c4 c5 c6 c7 => exact .place c1 c2 c3 c4 c5 c6 c7

/-- A step of a thread whose private memory is still to be made makes nothing else. -/
theorem Cast.Turn.before {γ γ' : Nat → Tale} (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t')
    (hq : tr[n]? = some (s, e)) (h1 : (γ' k).due = .before) : (γ k).due = .before ∧ ∀ b z l,
      ¬ Allocates tr img n b z l := by
  have hr : μ.t.rip = t.rip := by rw [T.sees]; rfl
  have mute : (∀ p, img.ann μ.t.rip = some p → Dull p) → ∀ b z l, ¬ Allocates tr img n b z l := fun h2 b z l h3 => by
    obtain ⟨_, _, _, h3⟩ := h3
    rw [S.Ledger.op_read hq T.stepped.step T.stepped.before T.stepped.how] at h3
    obtain ⟨op, h4, h5⟩ := Option.map_eq_some_iff.mp h3
    have h6 := h2 op (hr ▸ h4)
    cases op <;> first | exact h6 | cases h5
  rcases T.tale with ⟨v, _, ha⟩ | ⟨h9, _, h10⟩
  · have key : ({ γ k with line := v } : Tale).due = .before ∧ ∀ p, img.ann μ.t.rip = some p → Dull p := by
      generalize ({ γ k with line := v } : Tale) = g at ha
      generalize γ' k = g' at ha h1
      cases ha with
      | lent d1 =>
        refine ⟨h1, fun p hp => ?_⟩
        cases hp.symm.trans d1.ann
        trivial
      | exit _ d1 =>
        rcases d1 with d1 | ⟨d1, _⟩ <;> cases d1.symm.trans h1
      | _ => cases h1
    exact ⟨key.1, mute key.2⟩
  · rw [h10] at h1
    exact ⟨h1, mute fun p hp => by cases h9.1.1.symm.trans hp⟩

section run

variable {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q) (R : Z.Orders needs)
  (P : Z.Plots ls) (N : Z.Racked) (G : Z.Gives) (hap : S.Ledger.Apart os)
  (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V) (H : Z.Grounds ls)

include O R h

/-- A thread whose private memory is still to be made made nothing. -/
theorem Cast.nothing_yet : ∀ n ≤ tr.length, ∀ k u, (V n).threads k = some u → (γ n k).due = .before →
    ∀ m < n, tr.thread m = some k → Smooth tr m n → ∀ b z l, ¬ Allocates tr img m b z l := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ m hm => absurd hm (Nat.not_lt_zero m)
  | succ n ih =>
    intro hn k u hu hd m hm hk hs b z l hm'
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
    have ih := ih (Nat.le_of_succ_le hn)
    have hle := Nat.le_of_lt_succ hm
    obtain ⟨rfl, hs', ⟨rfl, _⟩ | ⟨he, h2⟩⟩ := Cast.went h hn hq
    · exact hs n _ hle (Nat.lt_succ_self n) hq
    have old : ∀ u', (V n).threads k = some u' → (γ n k).due = .before → m ≠ n → False := fun u' h3 h4 h5 =>
      ih k u' h3 h4 m (Nat.lt_of_le_of_ne hle h5) hk (hs.sub (Nat.le_refl m) (Nat.le_succ n)) b z l hm'
    rcases h2 with ⟨h2, h3⟩ | ⟨j, o, μ, ν, t, t', T⟩
    · rw [h3] at hd
      have h5 : m ≠ n := fun h5 => by
        obtain ⟨_, _, _, h6⟩ := hm'
        rw [h5, S.Ledger.op_idle hq h2] at h6
        cases h6
      cases h4 : (V n).threads k with
      | some u' => exact old u' h4 hd h5
      | none =>
        obtain ⟨_, _, _, _, _, rfl, _⟩ := S.Ledger.calm_none hs' he.calm h4 (by rw [hu]; exact nofun)
        cases h2
    have hj := thread_how hq T.stepped.how
    rcases T.who hu with ⟨rfl, _⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, c, _, _, h5⟩
    · obtain ⟨h3, h4⟩ := T.before hq hd
      by_cases h5 : m = n
      · subst h5
        exact h4 b z l hm'
      · exact old _ T.stepped.before h3 h5
    · rw [h5] at hd
      exact old _ h4 hd fun h6 => h3 (Option.some.inj (hk.symm.trans (h6 ▸ hj)))
    · by_cases h6 : m = n
      · exact h3 (Option.some.inj (hk.symm.trans (h6 ▸ hj)))
      · obtain ⟨_, _, _, h7⟩ := hm'
        obtain ⟨_, h8, _⟩ := Cast.op_slot O R h h7 hk
        cases h8.symm.trans (Cast.no_slot h (hs.sub (Nat.le_refl m) (Nat.le_succ n)) hle (Nat.le_of_succ_le hn) h4)

include P N hap G H

/-- **A region at a fixed place is made once** in a start. -/
theorem Cast.made_once {c : Nat} (hc : Z.mem c) (hf : Z.Fixed c r) (h1 : Allocates tr img n (8 * r.1) z l) (hm : m < n)
    (hs : Smooth tr m n) (a l' : Nat) : ¬ Allocates tr img m (8 * r.1) a l' := fun h2 => by
  have hn : n < tr.length := let ⟨_, _, _, h3⟩ := h1; S.Ledger.op_lt h3
  have hop : ∃ q, tr.op img n = some q := let ⟨_, _, _, h3⟩ := h1; ⟨_, h3⟩
  have hop' : ∃ q, tr.op img m = some q := let ⟨_, _, _, h3⟩ := h2; ⟨_, h3⟩
  -- the one that makes the region is of the context `c`
  have who : ∀ {i j u r'}, Z.Estate (γ i) (V i) → (V i).threads j = some u → u.done = false → Z.Owns (γ i j) r' →
      8 * r.1 = 8 * r'.1 → (γ i j).ctx = c ∧ r' = r := fun {i j u r'} E h3 h4 h5 h6 => by
    have h6 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) h6
    rcases h5 with h5 | h5
    · exact (h5.off O.latched P hf (E.mem h3) hc).resolve_right fun h7 => off_ne h7 h5.pos hf.pos h6.symm
    · exact absurd (h6 ▸ E.high h3 h4 r' h5 : Z.top ≤ r.1) (Nat.not_le_of_lt (Nat.lt_of_lt_of_le
        (Nat.lt_add_of_pos_right hf.pos) (hf.below O.latched P hc)))
  obtain ⟨j, r1, u1, b1, _, b2, b3, b4, b5, _, E1⟩ := Cast.made O R P N hap h h1
  obtain ⟨i, r2, u2, c1, _, c2, c3, c4, c5, _, E2⟩ := Cast.made O R P N hap h h2
  obtain ⟨d1, _⟩ := who E1 b3 b4 b5 b1
  obtain ⟨d2, _⟩ := who E2 c3 c4 c5 c1
  obtain ⟨u3, e1, _, e2, _⟩ := Cast.slot h hs (Nat.le_of_lt hm) c3 (Nat.le_of_lt hn)
  cases E1.one e1 b3 (e2.trans (d2.trans d1.symm))
  obtain ⟨_, hop⟩ := hop
  obtain ⟨_, hop'⟩ := hop'
  obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
  obtain ⟨rfl, j', o, μ, ν, t, t', x, T, hx, ht⟩ := Cast.at_turn O R h hq (op_how hq hop)
  cases b2.symm.trans (thread_how hq T.stepped.how)
  obtain ⟨⟨s, e⟩, hq'⟩ : ∃ q, tr[m]? = some q := ⟨_, List.getElem?_eq_getElem (Nat.lt_trans hm hn)⟩
  obtain ⟨rfl, j', o', μ', ν', t1, t1', x', T', hx', ht'⟩ := Cast.at_turn O R h hq' (op_how hq' hop')
  cases c2.symm.trans (thread_how hq' T'.stepped.how)
  have top : r.1 < Z.top := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hf.pos) (hf.below O.latched P hc)
  have high : ∀ {i j u c n}, Z.Estate (γ i) (V i) → (V i).threads j = some u → u.done = false →
      (γ i j).due = .room c n → 8 * r.1 ≠ 8 * c := fun {i j u c n} E h3 h4 h5 h6 => by
    obtain ⟨L, h7⟩ := E.due h3 h4 c n h5
    have h8 : (c, n) ∈ (γ i j).rooms := by
      rw [Tale.rooms, h5]
      show (c, n) ∈ (γ i j).line.rooms
      rw [h7]
      exact .head _
    exact Nat.not_le_of_lt (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) h6 ▸ top) (E.high h3 h4 _ h8)
  cases T.kinds O N H hx ht hq h1 with
  | room f1 f2 => exact high E1 b3 b4 f1 f2
  | own f1 => exact Cast.nothing_yet O R h n (Nat.le_of_lt hn) j u1 b3 f1 m hm c2 hs _ _ _ h2
  | @place a f1 f2 f3 f4 f5 _ f6 =>
    have f5' := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) f5
    cases T'.kinds O N H hx' ht' hq' h2 with
    | room g1 g2 => exact high E2 c3 c4 g1 g2
    | own _ g2 =>
      have g3 := P.first (.cell a) f2 _ hx'
      rw [← f5', Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) g2] at g3
      exact Nat.lt_irrefl _ g3
    | @place a' g1 g2 g3 g4 g5 _ g6 =>
      have g5' := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) g5
      cases O.latched.single (.cell a) (.cell a') f2 g2 (f5'.symm.trans g5')
      obtain ⟨_, f6⟩ := f6
      obtain ⟨_, g6⟩ := g6
      obtain ⟨w, L⟩ := Cast.logged O R h G N n (Nat.le_of_lt hn) j t T.stepped.before
      obtain ⟨v, e, w1, w2, k1⟩ := L.makes m hm c2 hs _ _ _ _ _ _ g6 g3
      obtain ⟨_, hD⟩ := (h.passed n hn _ _ hq).2.tales
      obtain ⟨y, _, _, _, _, k2⟩ := T.heard O G N hD.few hx hq L.tells L.keyed
      obtain ⟨v', w3, e', y', _, k3, k4⟩ := k2.makes _ _ _ _ _ _ f6 f3
      rw [k1, List.append_assoc, List.cons_append, List.cons_append] at k3
      obtain ⟨w4, q, k5⟩ : ∃ w4 q, e :: (w2 ++ y') = w4 ++ [q] :=
        ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil e (w2 ++ y'))).symm⟩
      rw [k5, ← List.cons_append, ← List.append_assoc] at k3
      refine k4 v ?_
      rw [← (List.append_inj' k3 rfl).1]
      exact List.mem_append_right _ (.head _)

end run

end Gabbro.Core.Lang.M0a.OnS
