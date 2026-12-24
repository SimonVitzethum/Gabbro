module

public import Core.Lang.M0a.Proofs.Run.Lock.Latch

/-
  What a context knows of the locks and their places stays true through a store, an allocation and a free of its own.
  The place of a lock comes to be by an allocation of context 0 while it holds the lock.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R S : Regs} {u v : CSys} {s s' : State}
  {me c : Ctx} {mo : Crowd} {a l b p : Nat} {x : Ref.Cell} {pw : Nat} {cap cap' : Reg → Cap}

/-- A step that changes no cell, no handle of the context and no lock. -/
theorem Latched.same (h : Latched ρ W R s cap me) (h1 : s'.cells = s.cells) (h2 : s'.creator = s.creator)
    (h3 : s'.held me = s.held me) (h4 : s'.locks = s.locks)
    (h5 : s'.started = s.started) (hk : S.key = R.key) (hm : S.mine = R.mine) (hg : S.given = R.given)
    (ha : ∀ a, S.arr a ≠ .none → R.arr a ≠ .none) : Latched ρ W S s' cap me := by
  refine ⟨fun l hl => ?_, fun h0 l hl b x hx => h.none h0 l (hk ▸ hl) b x ((place_same h1 h2).mp hx),
    fun l r => by rw [h4, hm]; exact h.mine l r, fun a haw har l x hx => ?_, by rw [h5]; exact h.on, fun hne => ?_⟩
  · obtain ⟨g1, g2, g3, x, g4, g5⟩ := h.key l (hk ▸ hl)
    exact ⟨g1, by rw [h3]; exact g2, g3, x, (place_same h1 h2).mpr g4, g5⟩
  · rw [hk]
    exact h.tied a haw (ha a har) l x ((place_same h1 h2).mp hx)
  · rw [hg] at hne ⊢
    exact (h.gifts hne).imp_right fun h' => h'.same h1 h2 h3

/-- The array behind register `a` ends. -/
theorem Latched.freed {d : Nat} {sh : Label} (h : Latched ρ W R s cap me) (hw' : World decl pw s mo) (ha : a ∈ W)
    (har : R.arr a ≠ .none) (hx : Mine s (cap (ρ a)).loc x me) (hgr : Grip s (cap (ρ a)) me)
    (hz : R.key a = true → me = 0) : Latched ρ W (R.setArr a .none) (Step.apply s (.free me (cap (ρ a)) d sh))
      cap me := by
  have hkeys : (R.setArr a .none).key = upd R.key a false := if_pos (Option.isSome_iff_ne_none.mpr har)
  have hkey : ∀ k, (R.setArr a .none).key k = true → k ≠ a ∧ R.key k = true := fun k hk => by
    rw [hkeys, upd] at hk
    split at hk
    · cases hk
    · exact ⟨‹_›, hk⟩
  have hoff : ∀ {k}, k ≠ a → (R.setArr a .none).key k = R.key k := fun hk => by rw [hkeys]; exact if_neg hk
  refine ⟨fun k hk => ?_, fun h0 k hk b x hx => ?_, h.mine, fun b hb hrb k x hx => ?_, h.on,
    fun hne => (h.gifts hne).imp_right fun h' => h'.freed ⟨hgr.write, x, hx, ?_, hgr.gen x hx⟩⟩
  · obtain ⟨g0, g1⟩ := hkey k hk
    obtain ⟨g2, g3, g4, x, g5, g6⟩ := h.key k g1
    have hne : (cap (ρ k)).loc ≠ (cap (ρ a)).loc := fun he => g0 (h.tied a ha har k x (he ▸ g5)).1
    refine ⟨g2, ?_, g4, x, ⟨(if_neg hne).trans g5.1, g5.2⟩, g6⟩
    show _ ∈ upd s.held me _ me
    rw [upd_self]
    exact List.mem_filter.mpr ⟨g3, decide_eq_true fun he => hne (congrArg Cap.loc he)⟩
  · obtain ⟨g1, g2⟩ := place_freed hx
    by_cases hka : k = a
    · subst hka
      cases hr : R.key k with
      | true =>
        obtain ⟨_, _, _, y, g5, _⟩ := h.key k hr
        exact g1 (hw'.single k _ _ x y g2 g5)
      | false => exact h.none h0 k hr b x g2
    · exact h.none h0 k ((hoff hka).symm.trans hk) b x g2
  · have hba : b ≠ a := fun he => hrb (by rw [he]; exact if_pos rfl)
    obtain ⟨g1, g2⟩ := h.tied b hb (fun h => hrb ((if_neg hba).trans h)) k x (place_freed hx).2
    exact ⟨g1, (hoff hba).trans g2⟩
  · refine Option.eq_none_iff_forall_ne_some.mpr fun k hk => (h.gifts hne).1 (hz ?_)
    exact (h.tied a ha har k x ⟨hx.1, hx.2.1, hk⟩).2

/-- No room was found for a new array behind register `a`. -/
theorem Latched.dropped (h : Latched ρ W R s cap me) (hk : R.key a = false)
    (hc : ∀ b ∈ W, b ≠ a → cap' (ρ b) = cap (ρ b)) : Latched ρ W (R.setArr a .none) s cap' me := by
  have hkey : (R.setArr a .none).key = R.key := by
    refine funext fun k => ?_
    show (if (R.arr a).isSome then upd R.key a false else R.key) k = R.key k
    split
    · rw [upd]
      split
      · rename_i he
        rw [he, hk]
      · rfl
    · rfl
  refine ⟨fun k hk' => ?_, fun h0 k hk' => h.none h0 k (hkey ▸ hk'), h.mine, fun b hb hrb k x hx => ?_, h.on, h.gifts⟩
  · rw [hkey] at hk'
    obtain ⟨g1, g2⟩ := h.key k hk'
    rw [hc k g1 fun he => by rw [he, hk] at hk'; cases hk']
    exact ⟨g1, g2⟩
  · have hba : b ≠ a := fun he => hrb (by rw [he]; exact if_pos rfl)
    rw [hc b hb hba] at hx
    rw [hkey]
    exact h.tied b hb (fun h => hrb ((if_neg hba).trans h)) k x hx

/-- What register `l` names after an allocation with the purpose `p` behind register `a`. -/
def keysAfter (R : Regs) (a p : Nat) : Nat → Bool := if p = 0 then R.key else upd R.key a true

/-- A new array behind register `a`; with a purpose it is the place of lock `a`, made by context 0. -/
theorem Latched.made {n e : Nat} {sh : Label} {ws : List Nat} {N : Nat → Nat} (h : Latched ρ W R s cap me) (ha : a ∈ W)
    (hk : R.key a = false) (hp : p = 0 ∨ p = a ∧ a ≠ 0 ∧ me = 0)
    (h2 : ∀ cell, s.cells b = some cell → cell.state = .freed)
    (hm : ∀ b ∈ W, R.arr b ≠ .none → ∃ x, Mine s (cap (ρ b)).loc x me) (hc : ∀ b ∈ W, b ≠ a → cap' (ρ b) = cap (ρ b))
    (hca : cap' (ρ a) = ⟨b, (s.cells b).elim 0 fun cell => cell.gen + 1, true⟩) :
    Latched ρ W { R.setArr a (some ws) with num := N, key := keysAfter R a p }
      (Step.apply s (.alloc me b n 0 (kindOf 0) p e (fun _ => some (0, 1)) false sh)) cap' me := by
  have hheld : ∀ g ∈ s.held me, g ∈ (Step.apply s (.alloc me b n 0 (kindOf 0) p e (fun _ => some (0, 1))
    false sh)).held me :=
    fun g hg => by
      show g ∈ upd s.held me _ me
      rw [upd_self]
      exact List.mem_cons_of_mem _ hg
  have hoff : ∀ k, k ≠ a → keysAfter R a p k = R.key k := fun k hka => by
    rw [keysAfter]
    split
    · rfl
    · exact if_neg hka
  have hon : keysAfter R a p a = true → p = a ∧ a ≠ 0 ∧ me = 0 := fun h' => by
    refine hp.resolve_left fun h0 => ?_
    rw [keysAfter, if_pos h0, hk] at h'
    cases h'
  have hself : ∀ {k d y}, k = p → p ≠ 0 → LockPlace (Step.apply s (.alloc me b n 0 (kindOf 0) p e (fun _ => some (0, 1))
      false sh)) k d y → k = a ∧ keysAfter R a p a = true := fun h1 h2 _ => by
    refine ⟨h1.trans (hp.resolve_left h2).1, ?_⟩
    rw [keysAfter, if_neg h2]
    exact if_pos rfl
  refine ⟨fun k hk' => ?_, fun h0 k hk' d x hx => ?_, h.mine, fun d hd hrd k x hx => ?_, h.on, fun hne => ?_⟩
  · by_cases hka : k = a
    · subst hka
      obtain ⟨rfl, h4, rfl⟩ := hon hk'
      rw [hca]
      refine ⟨ha, ?_, rfl, _, ⟨if_pos rfl, rfl, lockOf_place rfl h4 (if_pos ⟨rfl, rfl⟩)⟩, rfl⟩
      show _ ∈ upd s.held 0 _ 0
      rw [upd_self]
      exact List.mem_cons_self
    · obtain ⟨g1, g2, g3, x, g4, g5⟩ := h.key k ((hoff k hka).symm.trans hk')
      rw [hc k g1 hka]
      exact ⟨g1, hheld _ g2, g3, x, place_old h2 g4, g5⟩
  · rcases place_new hx with ⟨_, _, g1, g2, _⟩ | ⟨_, g1⟩
    · obtain ⟨g3, g4⟩ := hself g1 g2 hx
      replace hk' : keysAfter R a p k = false := hk'
      rw [g3, g4] at hk'
      cases hk'
    · by_cases hka : k = a
      · exact h.none h0 k (hka ▸ hk) d x g1
      · exact h.none h0 k ((hoff k hka).symm.trans hk') d x g1
  · by_cases hda : d = a
    · subst hda
      rw [hca] at hx
      rcases place_new hx with ⟨_, _, g1, g2, _⟩ | ⟨g1, _⟩
      · exact hself g1 g2 hx
      · exact absurd rfl g1
    · replace hrd : upd R.arr a (some ws) d ≠ .none := hrd
      rw [upd, if_neg hda] at hrd
      rw [hc d hd hda] at hx
      obtain ⟨y, hy⟩ := hm d hd hrd
      rcases place_new hx with ⟨g1, _⟩ | ⟨_, g1⟩
      · exact absurd (h2 y (g1 ▸ hy.1)) (live_ne hy.2.1)
      · obtain ⟨g2, g3⟩ := h.tied d hd hrd k x g1
        exact ⟨g2, (hoff d hda).trans g3⟩
  · obtain ⟨g1, g2⟩ := h.gifts hne
    cases hp.resolve_right fun h' => g1 h'.2.2
    exact ⟨g1, g2.made h2⟩

end Gabbro.Core.Lang.M0a
