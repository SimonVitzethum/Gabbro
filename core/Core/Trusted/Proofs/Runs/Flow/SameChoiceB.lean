module

public import Core.Trusted.Proofs.Runs.Flow.Same.Events
public import Core.Trusted.Proofs.Runs.Flow.SamePicks

/-
  Two valid adversaries of B whose shown choices agree, over executions of a program all of whose answers and outside
  writes are public to the observer, give every observation the same probability (`probNoninterferentB_public`): the
  execution a chain goes on to is determined by the chain and by what the choice shows.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x y z : Execution} {code : Code} {hw : Hw} {decl : Decl} {device : Ctx → Bool} {clearance : Ctx → Nat}
  {dom0 : Ctx → Nat} {t0 : Ctx → TCtl} {img ua0 : Nat → Nat} {dur : Option (Nat × Nat)} {ℓ : Nat}

/-- No context is started twice in one start (the second part of `SpawnsConfined`, which every accepted text keeps). -/
def Execution.SpawnsOnce (x : Execution) : Prop :=
  ∀ i j c₁ c₂ c' d₁ d₂, x.event i = some (.spawn c₁ c' d₁) → x.event j = some (.spawn c₂ c' d₂) → i ≠ j →
    x.CrashBetween i j ∨ x.CrashBetween j i

/-- Where one execution takes a lock the other does not wait for it: the record of the waits before the event tells. -/
theorem Into.notWaited {c n : Nat} (R : Into x y c n) (hx : Runtime x) (hy : Runtime y) {l r : Nat}
    (he : x.event n = some (.lockAcquire c l r)) : y.event n ≠ some (.lockWait c l) := by
  intro he'
  have own : Ev.LeadsTo c (.lockWait c l) := Or.inl ⟨rfl, rfl⟩
  obtain ⟨w, h1, h2, h3, h4⟩ := hx.waitBeforeAcquire _ _ _ _ he
  have hw := R.ltx h2
  rcases hy.waitOnce w n c l (R.old hw h1) he' (R.hby hw h1 own) with h5 | ⟨a, r', h5, h6, h7⟩
  · exact h3 (R.symm.crashBetween h5)
  · have ha := R.symm.ltx h7
    exact h4 a r' (R.symm.old ha h5) ((R.hb _ _ ha).mp h6) (R.symm.hby ha h5 (Or.inl ⟨rfl, rfl⟩))

/-- The two executions are of one program and go on after `z` by one event. -/
structure Split (code : Code) (hw : Hw) (decl : Decl) (device : Ctx → Bool) (clearance : Ctx → Nat) (dom0 : Ctx → Nat)
    (t0 : Ctx → TCtl) (img ua0 : Nat → Nat) (z x y : Execution) : Prop where
  X : ExecutionOfFrom code hw decl.outside device clearance dom0 t0 img ua0 x
  Y : ExecutionOfFrom code hw decl.outside device clearance dom0 t0 img ua0 y
  dur : y.durRegion = x.durRegion
  ax : z.Extends x
  ay : z.Extends y
  sx : x.size = z.size + 1
  sy : y.size = z.size + 1
  ox : x.SpawnsOnce
  oy : y.SpawnsOnce
  free : ∀ k, k ≤ z.size → y.free k = x.free k
  recorded : ∀ k, k ≤ z.size → (x.free k).isSome = true

namespace Split

variable (S : Split code hw decl device clearance dom0 t0 img ua0 z x y)
include S

theorem symm : Split code hw decl device clearance dom0 t0 img ua0 z y x where
  X := S.Y
  Y := S.X
  dur := S.dur.symm
  ax := S.ay
  ay := S.ax
  sx := S.sy
  sy := S.sx
  ox := S.oy
  oy := S.ox
  free k hk := (S.free k hk).symm
  recorded k hk := by rw [S.free k hk]; exact S.recorded k hk

theorem forks : Forks z x y where
  ax := S.ax
  ay := S.ay
  wx := S.X.parts.2.2.1
  wy := S.Y.parts.2.2.1
  hx := S.X.parts.2.2.2.2.2
  hy := S.Y.parts.2.2.2.2.2
  img0 := S.Y.parts.1.trans S.X.parts.1.symm
  ua0 := S.Y.parts.2.1.trans S.X.parts.2.1.symm
  durRegion := S.dur

theorem event_last : ∃ e, x.event z.size = some e :=
  Option.isSome_iff_exists.mp ((S.forks.wx.domain _).mpr (by rw [S.sx]; exact Nat.lt_succ_self _))

theorem near {e e' : Ev} (he : x.event z.size = some e) (he' : y.event z.size = some e') (hr : e.reads ≠ [])
    (hr' : e'.reads ≠ []) : Near x y z.size :=
  have key : ∀ {x : Execution} {e : Ev}, x.WellFormed → x.size = z.size + 1 → x.event z.size = some e → e.reads ≠ [] →
      ∀ k b s g o l kd p, x.Created k b s g o l kd p → k < z.size := by
    intro x e hx hs he hr k b s g o l kd p hc
    have hk : k < z.size + 1 := by
      rw [← hs]
      refine (hx.domain k).mp ?_
      rcases hc with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> rw [h] <;> rfl
    refine Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) fun h => ?_
    subst h
    rcases hc with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> cases he.symm.trans h <;> exact hr rfl
  { S.forks.below with
    wx := S.forks.wx
    wy := S.forks.wy
    ex := ⟨e, he⟩
    ey := ⟨e', he'⟩
    cx := key S.forks.wx S.sx he hr
    cy := key S.forks.wy S.sy he' hr' }

theorem into (hz : hw.zeroesFresh = true) {c : Ctx} {e e' : Ev} (he : x.event z.size = some e)
    (he' : y.event z.size = some e') (hc : e.ctx = c) (hc' : e'.ctx = c) (hh : e.ofHw = false) (hh' : e'.ofHw = false) :
    Into x y c z.size :=
  { S.forks.below with
    sx := S.X.settled hz S.ox
    sy := S.Y.settled hz S.oy
    ox := ⟨e, he, hc, hh⟩
    oy := ⟨e', he', hc', hh'⟩
    free := S.free }

/-- The last events of one context are the same where they show the same choices. -/
theorem last_alike (hst : hw.stableHw = true) (hz : hw.zeroesFresh = true) {c : Ctx} (ho : decl.outside c = false)
    {e e' : Ev} (he : x.event z.size = some e) (he' : y.event z.size = some e') (hc : e.ctx = c) (hc' : e'.ctx = c)
    (hh : e.ofHw = false) (hh' : e'.ofHw = false) (hn : ¬ e.isAnswer) (hn' : ¬ e'.isAnswer) (hr : ¬ e.isRestart c)
    (hr' : ¬ e'.isRestart c)
    (hs : ∀ (i : Nat) (p q : (Nat × Bytes) × Nat), (staleB decl x e)[i]? = some p → (staleB decl y e')[i]? = some q →
      p.1 = q.1 → p.2 = q.2)
    (A : (∀ (j : Nat) (p q : (Nat × Bytes) × Option Nat), e.reads[j]? = some p → e'.reads[j]? = some q →
      p.1 = q.1 → p.2 = q.2) →
      Ev.Alike c e e') : e = e' := by
  have R := S.into hz he he' hc hc' hh hh'
  obtain ⟨pre, h1, h2, h3, h4⟩ := S.X.last hz S.sx he hc hh ho
  obtain ⟨pre', h1', h2', h3', h4'⟩ := S.Y.last hz S.sy he' hc' hh' ho
  have hpre : pre = pre' := sorted_unique h3 h3' fun p => by
    rw [h4, h4']
    exact and_congr_right fun hp => by rw [R.event _ hp]
  subst hpre
  refine ThreadSteps.determined R hst S.recorded he he' hn hn' hr hr' (A fun j p q hp hq hpq => ?_) _ pre _
    (Nat.le_refl _) (fun p hp => (h4 p).mp hp) h1 h1'
  refine (S.near he he' ?_ ?_).reads S.sx S.sy (by rw [hc]; exact ho) (by rw [hc']; exact ho) h2 h2' hs j p q hp hq hpq
  · intro h; rw [h] at hp; cases hp
  · intro h; rw [h] at hq; cases hq

/-- The last events are the same where their choices look the same and what they bring from outside is public. -/
theorem last (hst : hw.stableHw = true) (hz : hw.zeroesFresh = true) {e e' : Ev} (he : x.event z.size = some e)
    (he' : y.event z.size = some e') (hp : PickMatchB decl ℓ x y (some e) (some e'))
    (ht : ∀ p q, e.told = some p → e'.told = some q → p = q) (hpub : e.PublicAt decl ℓ x)
    (hpub' : e'.PublicAt decl ℓ y) : e = e' := by
  obtain ⟨h1, h2, -, h4, h5, h6, h7, -⟩ := hp
  have h1 : progCtx decl e = progCtx decl e' := h1
  have h4 : glitchOfB e = glitchOfB e' := h4
  cases hc : progCtx decl e with
  | some c =>
    obtain ⟨c1, ho, c2⟩ := progCtx_some hc
    obtain ⟨c1', -, c2'⟩ := progCtx_some (h1.symm.trans hc)
    have hw : ∀ {e : Ev}, e.acts = true → e.ofHw = false ∧ ¬ e.isAnswer ∧ ¬ e.isRestart c := by
      intro e h
      refine ⟨?_, ?_, ?_⟩
      · cases e <;> first | rfl | cases h
      · rintro ⟨_, _, rfl⟩; cases h
      · rintro (rfl | rfl | rfl) <;> cases h
    obtain ⟨w1, w2, w3⟩ := hw c2
    obtain ⟨w1', w2', w3'⟩ := hw c2'
    have R := S.into hz he he' c1 c1' w1 w1'
    refine S.last_alike hst hz ho he he' c1 c1' w1 w1' w2 w2' w3 w3' h7 fun hr =>
      { acts := c2.trans c2'.symm
        touch := fun _ _ h => by subst h; cases c2
        spec := fun _ _ _ _ _ _ h => by subst h; cases c2
        glitch := fun _ _ _ _ h => by subst h; cases c2
        glitchPc := fun _ _ _ _ _ h => by subst h; cases c2
        other := fun h => by cases c2.symm.trans h
        outcome := h6
        base := h2
        reads := hr
        told := ht
        taken := fun l r h h' => R.notWaited S.X.parts.2.2.2.2.1 S.Y.parts.2.2.2.2.1 (h ▸ he) (h' ▸ he')
        waited := fun l r h h' => R.symm.notWaited S.Y.parts.2.2.2.2.1 S.X.parts.2.2.2.2.1 (h ▸ he') (h' ▸ he) }
  | none =>
    have inside : ∀ {e : Ev} {x : Execution} {c : Ctx},
        ExecutionOfFrom code hw decl.outside device clearance dom0 t0 img ua0 x → x.event z.size = some e → e.ctx = c →
        e.ofHw = false → (glitchOfB e ≠ none ∨ ∃ pc m cell w sc ds, e = .spec c pc m cell w sc ds) →
        decl.outside c = false := by
      intro e x c X he hc hh h
      cases ho : decl.outside c with
      | false => rfl
      | true =>
        obtain ⟨k1, k2, -⟩ := X.outside_plain ho he hc hh
        rcases h with h | ⟨_, _, _, _, _, _, h⟩
        · exact (h k1).elim
        · exact (k2 _ _ _ _ _ _ h).elim
    have glitch_of : ∀ {e : Ev} {g}, glitchOfB e = some g → ∃ c r v h, (∃ pc, e = .glitch c pc r v h ∧
        g = (c, r, v, h, none)) ∨ ∃ pc npc, e = .glitchPc c pc r v h npc ∧ g = (c, r, v, h, some npc) := by
      intro e g h
      cases e <;> cases h
      · exact ⟨_, _, _, _, Or.inl ⟨_, rfl, rfl⟩⟩
      · exact ⟨_, _, _, _, Or.inr ⟨_, _, rfl, rfl⟩⟩
    cases hg : glitchOfB e with
    | some g =>
      obtain ⟨c, r, v, h, hs⟩ := glitch_of hg
      obtain ⟨c', r', v', h', hs'⟩ := glitch_of (h4.symm.trans hg)
      rcases hs with ⟨pc, rfl, rfl⟩ | ⟨pc, npc, rfl, rfl⟩ <;> rcases hs' with ⟨pc', rfl, hg'⟩ | ⟨pc', npc', rfl, hg'⟩
          <;>
        cases hg'
      · have ho := inside S.X he rfl rfl (Or.inl nofun)
        exact S.last_alike hst hz ho he he' rfl rfl rfl rfl (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, _, h⟩; cases
            h)
          (by rintro (h | h | h) <;> cases h) (by rintro (h | h | h) <;> cases h) h7 fun hr =>
          { acts := rfl
            touch := nofun
            spec := nofun
            glitch := fun _ _ _ _ h => by cases h; exact ⟨_, rfl⟩
            glitchPc := nofun
            other := fun _ _ h => (h _ _ _ _ rfl).elim
            outcome := nofun
            base := nofun
            reads := hr
            told := nofun
            taken := nofun
            waited := nofun }
      · have ho := inside S.X he rfl rfl (Or.inl nofun)
        exact S.last_alike hst hz ho he he' rfl rfl rfl rfl (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, _, h⟩; cases
            h)
          (by rintro (h | h | h) <;> cases h) (by rintro (h | h | h) <;> cases h) h7 fun hr =>
          { acts := rfl
            touch := nofun
            spec := nofun
            glitch := nofun
            glitchPc := fun _ _ _ _ _ h => by cases h; exact ⟨_, rfl⟩
            other := fun _ _ _ h => (h _ _ _ _ _ rfl).elim
            outcome := nofun
            base := nofun
            reads := hr
            told := nofun
            taken := nofun
            waited := nofun }
    | none =>
      have hp := h5 (by exact hc) hg
      rcases pickB_shown hc hg hpub (h1.symm.trans hc) (h4.symm.trans hg) hpub' (Option.some.inj hp) with h |
        ⟨c, cell, w, cell', w', rfl, rfl⟩ | ⟨c, sc, pc, m, cell, w, ds, pc', m', cell', w', ds', rfl, rfl⟩
      · exact h
      · cases ho : decl.outside c with
        | true =>
          have k : ∀ {x : Execution} {cell w}, pickB decl ℓ x (.touch c cell w) = .touch c cell w := fun {x cell w} =>
            if_pos (Or.inl ho)
          exact k.symm.trans ((Option.some.inj hp).trans k)
        | false =>
          exact S.last_alike hst hz ho he he' rfl rfl rfl rfl (by rintro ⟨_, _, h⟩; cases h)
            (by rintro ⟨_, _, h⟩; cases h) (by rintro (h | h | h) <;> cases h) (by rintro (h | h | h) <;> cases h) h7
            fun hr =>
            { acts := rfl
              touch := fun _ _ h => by cases h; exact ⟨_, _, rfl⟩
              spec := nofun
              glitch := nofun
              glitchPc := nofun
              other := fun _ h => nomatch h
              outcome := nofun
              base := nofun
              reads := hr
              told := nofun
              taken := nofun
              waited := nofun }
      · have ho := inside S.X he rfl rfl (Or.inr ⟨_, _, _, _, _, _, rfl⟩)
        exact S.last_alike hst hz ho he he' rfl rfl rfl rfl (by rintro ⟨_, _, h⟩; cases h)
          (by rintro ⟨_, _, h⟩; cases h) (by rintro (h | h | h) <;> cases h) (by rintro (h | h | h) <;> cases h) h7
          fun hr =>
          { acts := rfl
            touch := nofun
            spec := fun _ _ _ _ _ _ h => by cases h; exact ⟨_, _, _, _, _, rfl⟩
            glitch := nofun
            glitchPc := nofun
            other := fun _ h => nomatch h
            outcome := nofun
            base := nofun
            reads := hr
            told := nofun
            taken := nofun
            waited := nofun }

end Split

end Gabbro.Core.Axiomatic
