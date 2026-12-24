module

public import Core.Lang.M0a.Proofs.Run.Lock.Places

/-
  What machine A does at an allocation, at a lock that is free, and at the unlock is what the lines mean, with the same
  exchange.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R : Regs} {u v : CSys}
  {tr : List Exchange} {me : Ctx} {mo : Crowd} {a s w p l n : Nat}

/-- An allocation is granted, with zeros and as the place of lock `p` if it has a purpose, or refused. -/
theorem room_step (hc : Calm decl hw) (hn : Names ρ t W) (ha : a ∈ W) (hs : s ∈ W) (hw' : w ∈ W)
    (hu : Carries decl hw ρ W R u me mo) (hme : decl.outside me = false) (hk : mo = .many → R.key a = false)
    (hp : p = 0 ∨ mo = .many ∧ p = a ∧ a ≠ 0 ∧ me = 0 ∧ R.num w = 1 ∧ R.mine a ≠ none)
    (h : Acts code hw u (.allocS (ρ a) (ρ s) (ρ w) 0 0 p (fun _ => some (0, 1)) false) tr v me) :
    (tr = [.room (R.num w) true] ∧ Carries decl hw ρ W { R.setArr a (some (List.replicate (R.num w) 0)) with
        num := upd R.num s (1 % wordBound), key := keysAfter R a p } v me mo ∨
      tr = [.room (R.num w) false] ∧ Carries decl hw ρ W ((R.setArr a none).set s 0) v me mo) ∧
        (v.ctl me).pc = (u.ctl me).pc + 1 := by
  have hreg : ((u.ctl me).atJoin code).reg (ρ w) = R.num w := hu.num w hw'
  obtain ⟨d, tl, r, rd, h1, h2, h3, _⟩ := h
  have hnum : ∀ n, n < wordBound → (v.ctl me).reg = upd (u.ctl me).reg (ρ s) n →
      (∀ r ∈ W, (v.ctl me).reg (ρ r) = upd R.num s (n % wordBound) r) ∧
        ∀ r, upd R.num s (n % wordBound) r < wordBound := by
    intro n hlt hr
    rw [Nat.mod_eq_of_lt hlt]
    refine ⟨fun r hrw => ?_, fun r => ?_⟩
    · rw [hr, upd, upd]
      by_cases he : r = s
      · rw [if_pos he, if_pos (congrArg ρ he)]
      · rw [if_neg he, if_neg fun h => he (hn.inj r hrw s hs h)]
        exact hu.num r hrw
    · rw [upd]
      split
      · exact hlt
      · exact hu.word r
  generalize hl : v.ctl me = l at h1
  cases h1 with
  | allocS _ _ _ _ _ _ _ _ base g1 g2 g3 g4 g5 g6 =>
    rw [hreg] at h2 g1 g3 g5
    have hgr : Grants u.ref me p := hp.imp_right fun ⟨g7, g8, _, g9, _, g10⟩ => by
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp g10
      subst g8 g9
      exact ⟨rfl, r, ((hu.locks g7).mine _ r).mpr hr⟩
    obtain ⟨h4, h5⟩ := alloc_world (c := me) (lb := 0) (kd := kindOf 0) (pu := p) (d := d)
      (ly := fun _ => some (0, 1)) (ex := false) (sh := joinLabel ((u.ctl me).lab (ρ w))
          ((u.ctl me).atJoin code).ctlLab) (me := .ctx me)
      hu.world g3 g4 g5 (fun h => by rw [hme] at h; cases h) fun h0 h' => by
        obtain ⟨g7, g8, _, _, g9, _⟩ := hp.resolve_left h'
        exact ⟨g9, by rw [g8]; exact (hu.locks g7).none h0 a (hk g7)⟩
    have hcap : ∀ b ∈ W, b ≠ a → (v.ctl me).cap (ρ b) = (u.ctl me).cap (ρ b) := fun b hb hba => by
      rw [hl]
      exact if_neg fun h => hba (hn.inj b hb a ha h)
    have hself : (v.ctl me).cap (ρ a) = ⟨base, (u.ref.cells base).elim 0 fun cell => cell.gen + 1, true⟩ := by
      rw [hl]
      exact if_pos rfl
    refine ⟨.inl ⟨by rw [h3]; exact congrArg (fun n => [Exchange.room n true]) (hu.num w hw'),
      hu.arrays (N := upd R.num s (1 % wordBound))
      (d := d) (rd := rd) rfl h4 h2 rfl ?_ (hnum 1 one_lt_word (by rw [hl]; rfl)).1
        (hnum 1 one_lt_word (by rw [hl]; rfl)).2
        hcap ?_ ?_ ?_ ?_ ?_ fun hm => ?_⟩, rfl⟩
    · rw [hl]; rfl
    · exact fun b hb _ l hl' => h5.filled (hu.arr b hb l hl')
    · intro l hl'
      cases hl'
      rw [hself]
      exact alloc_filled hu.world.durable hgr
    · intro _ b hb hba l hl' he
      rw [hself] at he
      obtain ⟨x, h6, _⟩ := hu.arr b hb l hl'
      exact h6.live (g4 x ((congrArg u.ref.cells he).symm.trans h6.1))
    · intro b hb _ hr
      obtain ⟨l, hl'⟩ := Option.ne_none_iff_exists'.mp hr
      obtain ⟨x, h6, _⟩ := hu.arr b hb l hl'
      exact alloc_grip (hu.grip b hb hr) fun he => h6.live (g4 x ((congrArg u.ref.cells he).symm.trans h6.1))
    · intro _
      rw [hself]
      exact new_grip
    · exact (hu.locks hm).made ha (hk hm) (hp.imp_right fun ⟨_, g8, g9, g10, _⟩ => ⟨g8, g9, g10⟩) g4 hu.owned hcap hself
  | allocSFail =>
    refine ⟨.inr ⟨by rw [h3]; exact congrArg (fun n => [Exchange.room n false]) (hu.num w hw'),
      hu.arrays (N := upd R.num s (0 % wordBound)) (K := (R.setArr a none).key) (s := u.ref) (d := d) (rd := rd) rfl
      hu.world h2 rfl ?_ (hnum 0 word_pos (by rw [hl]; rfl)).1 (hnum 0 word_pos (by rw [hl]; rfl)).2 ?_ ?_ ?_ ?_
      (fun b hb _ hr => hu.grip b hb hr) (fun h => absurd rfl h) fun hm => ?_⟩,
      rfl⟩
    · rw [hl]; rfl
    · intro b hb hba
      rw [hl]
      exact if_neg fun h => hba (hn.inj b hb a ha h)
    · exact fun b hb _ l hl' => hu.arr b hb l hl'
    · exact fun l hl' => by cases hl'
    · exact fun h => absurd rfl h
    · refine (hu.locks hm).dropped (hk hm) fun b hb hba => ?_
      rw [hl]
      exact if_neg fun h => hba (hn.inj b hb a ha h)
  | allocSFresh =>
    have hz : hw.zeroesFresh = false := by assumption
    rw [hc.zeroes] at hz
    cases hz

/-- A lock is taken: the context has the place, with the word that lies there. -/
theorem lock_step (hn : Names ρ t W) (hu : Carries decl hw ρ W R u me .many) (hme : decl.outside me = false)
    (hf : R.key l = true ∨ me = 0 ∨ l = 0) (h : Acts code hw u (.lock l n) tr v me) :
    ∃ x, tr = [.lock l x] ∧ R.Finds l x ∧ Carries decl hw ρ W (R.took l n x) v me .many ∧
      (v.ctl me).pc = (u.ctl me).pc + 1 := by
  obtain ⟨d, tl, r, rd, h1, h2, h3, hnw⟩ := h
  generalize hl : v.ctl me = m at h1
  cases h1 with
  | lockWait => exact absurd trivial hnw
  | lock _ _ g1 g2 =>
    have hL := hu.locks rfl
    have hr := relocked_take (s := u.ref) (l := l) (c := me) (n := n)
    have hv : (v.ctl me).cap = (u.ctl me).cap ∧ (v.ctl me).msg = (u.ctl me).msg ∧ (v.ctl me).reg = (u.ctl me).reg := by
      rw [hl]
      exact ⟨rfl, rfl, rfl⟩
    have hm : ∀ k r, (Step.apply u.ref (.lockAcquire me l n)).locks k = some (me, r) ↔ upd R.mine l (some n)
      k = some r :=
      fun k r => by
        by_cases hk : k = l
        · rw [hk, take_locks, upd, if_pos rfl]
          exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩
        · rw [hr.locks k hk, upd, if_neg hk]
          exact hL.mine k r
    refine ⟨placeWord u.ref me l, h3, ?_⟩
    rcases hL.finds hu.world hf with ⟨g3, g4, g5⟩ | ⟨g3, g4, g5⟩ <;> rw [g4]
    · refine ⟨⟨g3.symm, fun v hv => by cases hv; exact g5⟩, ?_, rfl⟩
      refine Carries.ticked hn (hu.relock hr (take_world hu.world hme) hv ⟨rfl, rfl, rfl, rfl⟩ hm fun a haw hra => ?_)
        h2
      by_cases hal : a = l
      · exact .inr ⟨hal, g3, by rw [hal]; exact if_pos rfl, n, take_locks⟩
      · exact .inl ⟨if_neg hal, fun h => absurd h hal⟩
    · refine ⟨⟨g3.symm, nofun⟩, ?_, rfl⟩
      exact Carries.ticked hn (hu.relock hr (take_world hu.world hme) hv ⟨rfl, rfl, rfl, rfl⟩ hm fun a haw hra =>
        .inl ⟨rfl, fun h => by rw [h]; exact g3⟩) h2

/-- A lock is given back, and with it the place and the word in it. -/
theorem unlock_step (hn : Names ρ t W) (hu : Carries decl hw ρ W R u me .many)
    (hf : R.key l = true ∨ me = 0 ∨ l = 0) (h0 : R.mine l ≠ none) (hb : ∃ x, R.Leaves l x)
    (h : Acts code hw u (.unlock l) tr v me) :
    ∃ x, tr = [.unlock l x] ∧ R.Leaves l x ∧ Carries decl hw ρ W (R.gave l x) v me .many ∧
      (v.ctl me).pc = (u.ctl me).pc + 1 := by
  obtain ⟨d, tl, r, rd, h1, h2, h3, hnw⟩ := h
  generalize hl : v.ctl me = m at h1
  cases h1
  have hL := hu.locks rfl
  obtain ⟨n, h0⟩ := Option.ne_none_iff_exists'.mp h0
  have hloc := (hL.mine l n).mpr h0
  have hr := relocked_give (s := u.ref) (l := l) (c := me)
  have hv : (v.ctl me).cap = (u.ctl me).cap ∧ (v.ctl me).msg = (u.ctl me).msg ∧ (v.ctl me).reg = (u.ctl me).reg := by
    rw [hl]
    exact ⟨rfl, rfl, rfl⟩
  have hm : ∀ k r, (Step.apply u.ref (.lockRelease me l)).locks k = some (me, r) ↔ upd R.mine l none k = some r :=
    fun k r => by
      by_cases hk : k = l
      · rw [hk, give_locks hloc, upd, if_pos rfl]
        exact ⟨nofun, nofun⟩
      · rw [hr.locks k hk, upd, if_neg hk]
        exact hL.mine k r
  refine ⟨placeWord u.ref me l, h3, ?_⟩
  rcases hL.finds hu.world hf with ⟨g3, g4, g5⟩ | ⟨g3, g4, g5⟩ <;> rw [g4]
  · obtain ⟨x, hx⟩ := hb
    cases x with
    | none =>
      replace hx : R.key l = false := hx
      rw [g3] at hx
      cases hx
    | some w =>
      obtain ⟨_, hx⟩ := hx
      obtain ⟨hlw, _, _, x, g6, _⟩ := hL.key l g3
      obtain ⟨y, _, _, g7⟩ := hu.arr l hlw _ hx
      have hw' : u.ref.word ((u.ctl me).cap (ρ l)).loc = w := g7 0 w rfl
      refine ⟨⟨g3, by rw [hw']; exact hx⟩, ?_, rfl⟩
      refine Carries.ticked hn (hu.relock hr (give_world hu.world) hv ⟨rfl, rfl, rfl, rfl⟩ hm fun a haw hra => ?_) h2
      replace hra : upd R.arr l none a ≠ none := hra
      rw [upd] at hra
      split at hra
      · exact absurd rfl hra
      · exact .inl ⟨if_neg ‹_›, fun h => absurd h ‹_›⟩
  · refine ⟨g3, ?_, rfl⟩
    exact Carries.ticked hn (hu.relock hr (give_world hu.world) hv ⟨rfl, rfl, rfl, rfl⟩ hm fun a haw hra =>
      .inl ⟨rfl, fun h => by rw [h]; exact g3⟩) h2

/-- **A context that holds no handle of the place of a lock does not see the value last left there.** A start gives no
    handle (`spawn_held`), so this is so for every started context until another one shares the place with it. -/
theorem lock_unheld (h : ∀ cap ∈ u.ref.held me, ∀ x, ¬ LockPlace u.ref l cap.loc x)
    (ha : Acts code hw u (.lock l n) tr v me) : tr = [.lock l none] := by
  obtain ⟨d, tl, r, rd, h1, _, h3, hnw⟩ := ha
  generalize v.ctl me = c at h1
  cases h1 with
  | lockWait => exact absurd trivial hnw
  | lock =>
    rw [h3]
    show [Exchange.lock l (placeWord u.ref me l)] = _
    rw [placeWord_unheld h]

theorem spawn_held {s : State} {c d : Ctx} {e : Domain} : (Step.apply s (.spawn c d e)).held = s.held := rfl

end Gabbro.Core.Lang.M0a
