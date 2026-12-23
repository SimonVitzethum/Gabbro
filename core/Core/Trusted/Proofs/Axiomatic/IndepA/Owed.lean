module

public import Core.Trusted.Axiomatic.Memory

/-
  What a context owes on B: an owed handle is held, and an execution in which no held handle leaks leaks no
  owed one.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- An owed handle is held. -/
theorem Execution.Owes.holds {x : Execution} {c : Ctx} {h : Handle} {i : Nat} (ho : x.Owes c h i) :
    x.Holds c h i := by
  cases ho with
  | @made _ _ s _ hev hw hk =>
    refine ⟨s, hk.1, ?_, hk.2⟩
    rcases hev with ⟨size, o, lb, kd, pu, du, ly, shp, hev⟩ | ⟨size, o, lb, kd, pu, du, ly, shp, w, hev⟩
    · exact Or.inl ⟨size, o, lb, kd, pu, du, ly, shp, hev, hw⟩
    · exact Or.inr (Or.inl ⟨size, o, lb, kd, pu, du, ly, shp, w, hev, hw⟩)
  | @give _ _ s _ d hev _ hk =>
    refine ⟨s, hk.1, ?_, hk.2⟩
    rcases hev with ⟨a, shp, hev⟩ | ⟨shp, hev⟩
    · exact Or.inr (Or.inr (Or.inl ⟨d, a, shp, hev⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, shp, hev⟩)))
  | @protect _ _ s _ h0 _ shp hev hb hg hw _ _ _ hk =>
    exact ⟨s, hk.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, shp, hev, hb, hg, hw⟩)))), hk.2⟩
  | @force _ _ s _ c' hs shp hev hne hm _ hk =>
    exact ⟨s, hk.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c', hs, shp, hev, hne, hm⟩)))), hk.2⟩
  | @used _ _ g _ _ _ _ _ hg hk _ _ _ _ _ _ _ => exact ⟨g, hk.1, hg, hk.2⟩

/-- A context that was given a handle, kept it and used it owes it, whoever gave it, if a context of the program
    created the cell. -/
theorem Execution.owes_of_use {x : Execution} {c : Ctx} {h : Handle} {g s i : Nat} {ev : Ev} {z : Nat} {st : CellState}
    (hg : x.Gives c h g) (hk : x.Keeps c h g i) (hgs : Hb x g s) (hsi : Hb x s i) (hev : x.event s = some ev)
    (hc : ev.ctx = c) (hu : ev.Uses c h) (hcell : x.cellsAt s h.base = some (z, h.gen, st)) (hp : x.ByProgram h s) :
    x.Owes c h i :=
  .used hg hk (Or.inr hgs) hsi hev hc (Or.inl ⟨c, h, Or.inl hu, rfl⟩) hcell hp

/-- The clause of `NoLeak` on the cell of a handle `h` when a context is left at event `i`. -/
def Execution.CellSettled (x : Execution) (h : Handle) (i : Nat) : Prop :=
  (∀ f, x.Ends f h.base h.gen → f < i → Hb x f i) ∧
    ((∀ n c' size o lb k pu du ly shp, (x.event n = some (.alloc c' h.base size h.gen o lb k pu du ly shp) ∨
        ∃ content, x.event n = some (.allocFresh c' h.base size h.gen o lb k pu du ly shp content)) →
      x.StartedAt c' i) →
    ∃ f, x.Ends f h.base h.gen ∧ Hb x f i)

/-- The clause of `NoLeak` on the lock `l` when the context `c` is left at event `i`. -/
def Execution.LockSettled (x : Execution) (c : Ctx) (l r i : Nat) : Prop :=
  (∀ a, x.event a = some (.lockAcquire c l r) → Hb x a i →
      x.CrashBetween a i ∨ ∃ t, Hb x a t ∧ Hb x t i ∧ x.event t = some (.lockRelease c l)) ∧
    ∀ w, x.event w = some (.lockWait c l) → Hb x w i →
      x.CrashBetween w i ∨ ∃ a r', x.event a = some (.lockAcquire c l r') ∧ Hb x w a ∧ Hb x a i

/-- `NoLeak` follows from its clauses over every held handle, owed or not. -/
theorem noLeak_of_held {x : Execution}
    (h : (∀ i c h shp, x.event i = some (.endCtx c shp) → x.Holds c h i → x.CellSettled h i) ∧
      (∀ i c l r shp, x.event i = some (.endCtx c shp) → x.LockSettled c l r i) ∧
      (∀ i c d h shp, x.event i = some (.switchDomain c d shp) → x.Holds c h i → x.CellSettled h i) ∧
      (∀ i c d l r shp, x.event i = some (.switchDomain c d shp) → x.LockSettled c l r i) ∧
      ∀ i c₀ c hs l r shp, x.event i = some (.preempt c₀ c hs shp) → x.LockSettled c l r i) : NoLeak x :=
  ⟨fun i c h' shp he ho => ⟨(h.1 i c h' shp he ho.holds).1, fun hp => (h.1 i c h' shp he ho.holds).2 hp.1⟩, h.2.1,
    fun i c d h' shp he ho => h.2.2.1 i c d h' shp he ho.holds, h.2.2.2.1, h.2.2.2.2⟩

/-- A handle whose only givings are grants and shares by outside parties, and whose cell its holder never touches,
    is not owed. -/
theorem not_owes_of_outside {x : Execution} {c : Ctx} {h : Handle} {i : Nat}
    (hg : ∀ s, x.Gives c h s → ∃ d, ¬ x.StartedAt d s ∧ ((∃ a shp, x.event s = some (.grant d c h a shp)) ∨
      ∃ shp, x.event s = some (.share d c h shp)))
    (hu : ∀ s ev, x.event s = some ev → ev.ctx = c → ¬ ev.Touches h.base) : ¬ x.Owes c h i := by
  intro ho
  cases ho with
  | @made _ _ s _ hev hw hk =>
    have hgs : x.Gives c h s := by
      rcases hev with ⟨size, o, lb, kd, pu, du, ly, shp, hev⟩ | ⟨size, o, lb, kd, pu, du, ly, shp, w, hev⟩
      · exact Or.inl ⟨size, o, lb, kd, pu, du, ly, shp, hev, hw⟩
      · exact Or.inr (Or.inl ⟨size, o, lb, kd, pu, du, ly, shp, w, hev, hw⟩)
    obtain ⟨d, _, hd⟩ := hg s hgs
    rcases hev with ⟨_, _, _, _, _, _, _, _, hev⟩ | ⟨_, _, _, _, _, _, _, _, _, hev⟩ <;>
      rcases hd with ⟨a, shp, hd⟩ | ⟨shp, hd⟩ <;> (rw [hev] at hd; cases hd)
  | @give _ _ s _ d hev hst hk =>
    have hgs : x.Gives c h s := by
      rcases hev with ⟨a, shp, hev⟩ | ⟨shp, hev⟩
      · exact Or.inr (Or.inr (Or.inl ⟨d, a, shp, hev⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, shp, hev⟩)))
    obtain ⟨d', hns, hd⟩ := hg s hgs
    rcases hev with ⟨a, shp, hev⟩ | ⟨shp, hev⟩ <;> rcases hd with ⟨b, shp', hd⟩ | ⟨shp', hd⟩ <;>
      (rw [hev] at hd; cases hd)
    · exact hns hst
    · exact hns hst
  | @protect _ _ s _ h0 _ shp hev hb hgn hw _ _ _ hk =>
    obtain ⟨d, _, hd⟩ := hg s (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, shp, hev, hb, hgn, hw⟩)))))
    rcases hd with ⟨a, shp', hd⟩ | ⟨shp', hd⟩ <;> (rw [hev] at hd; cases hd)
  | @force _ _ s _ c' hs shp hev hne hm _ hk =>
    obtain ⟨d, _, hd⟩ := hg s (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c', hs, shp, hev, hne, hm⟩)))))
    rcases hd with ⟨a, shp', hd⟩ | ⟨shp', hd⟩ <;> (rw [hev] at hd; cases hd)
  | @used _ _ _ s _ ev _ _ _ _ _ _ hev hc ht _ _ => exact hu s ev hev hc ht

end Gabbro.Core.Axiomatic
