module

public import Core.Lang.M0a.Proofs.A.Done
public import Core.Trusted.Proofs.AB.Runtime.Tickets

/-
  The queues at the locks in a run of a program: the tickets of a lock are in order, each one between the served and the
  next one is held by a context that waits, and who waits or holds a lock runs.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref
open Gabbro.Core.AB (TicketInv ticketInv_step ticket_upd_other ticket_upd_hit)

/-- The queues at the locks are in order, and each held lock has its rank. -/
structure Queued (ranks : Nat → Nat) (s : State) : Prop where
  order : ∀ l, TicketInv s l
  /-- No ticket was drawn in vain. -/
  waits : ∀ l n, s.serving l ≤ n → n < s.nextTicket l → ∃ c, s.ticket c l = some n
  waiter : ∀ c l n, s.ticket c l = some n → s.started c = true ∧ s.ended c = false
  holder : ∀ l c r, s.locks l = some (c, r) → s.started c = true ∧ s.ended c = false ∧ r = ranks l

variable {ranks : Nat → Nat} {s t : State} {r : Step} {outside : Ctx → Bool} {cs qs : List Nat}

/-- Where no ticket was drawn and no lock is held nobody waits. -/
theorem Queued.start (h1 : s.serving = s.nextTicket) (h2 : ∀ c l, s.ticket c l = none) (h3 : ∀ l, s.locks l = none) :
    Queued ranks s where
  order l := by
    have h : ∀ {c n}, s.ticket c l ≠ some n := fun {c n} h => by
      rw [h2] at h
      cases h
    exact ⟨Nat.le_of_eq (congrFun h1 l), fun _ _ hx => absurd hx h, fun _ _ _ hx => absurd hx h⟩
  waits l n h h' := by rw [h1] at h; exact absurd h' (Nat.not_lt.mpr h)
  waiter c l n h := by rw [h2] at h; cases h
  holder l c r h := by rw [h3] at h; cases h

theorem Queued.same (h : Queued ranks s) (h1 : t.serving = s.serving) (h2 : t.nextTicket = s.nextTicket)
    (h3 : t.ticket = s.ticket) (h4 : t.locks = s.locks) (h5 : ∀ c, s.started c = true → t.started c = true)
    (h6 : ∀ c, s.started c = true → s.ended c = false → (∃ l n, s.ticket c l = some n) ∨ (∃ l r, s.locks l = some (c, r))
      → t.ended c = false) : Queued ranks t where
  order l := by rw [TicketInv, h1, h2, h3]; exact h.order l
  waits := by rw [h1, h2, h3]; exact h.waits
  waiter c l n hn := by
    rw [h3] at hn
    obtain ⟨g1, g2⟩ := h.waiter c l n hn
    exact ⟨h5 c g1, h6 c g1 g2 (.inl ⟨l, n, hn⟩)⟩
  holder l c r hr := by
    rw [h4] at hr
    obtain ⟨g1, g2, g3⟩ := h.holder l c r hr
    exact ⟨h5 c g1, h6 c g1 g2 (.inr ⟨l, r, hr⟩), g3⟩

/-- Every step keeps the queues in order. Who takes a lock or draws a ticket runs, and takes the lock at its rank. -/
theorem Queued.step (h : Queued ranks s) (hm : Mild outside cs qs s r)
    (h1 : ∀ c l n, r = .lockAcquire c l n → s.started c = true ∧ s.ended c = false ∧ n = ranks l)
    (h2 : ∀ c l, r = .lockWait c l → s.started c = true ∧ s.ended c = false) : Queued ranks (r.apply s) := by
  have hno : ∀ snap, r ≠ .restore snap := fun snap hr => by subst hr; exact hm
  cases r with
  | crash => exact .start rfl (fun _ _ => rfl) fun _ => rfl
  | endCtx c sh =>
    obtain ⟨_, _, _, g1, g2, _⟩ := hm
    refine h.same rfl rfl rfl rfl (fun _ => id) fun d _ he hd => ?_
    refine (if_neg fun hdc => ?_).trans he
    subst hdc
    rcases hd with ⟨l, n, hd⟩ | ⟨l, r, hd⟩
    · rw [g2] at hd
      cases hd
    · exact g1 l r hd
  | spawn a c d => exact h.same rfl rfl rfl rfl (fun _ => upd_on) fun _ _ he _ => he
  | lockRelease c l =>
    have h3 : ∀ k d r, (Step.apply s (.lockRelease c l)).locks k = some (d, r) → s.locks k = some (d, r) :=
      fun k d r hk => by
        have hk : (if k = l ∧ (s.locks l).map Prod.fst = some c then none else s.locks k) = some (d, r) := hk
        split at hk
        · cases hk
        · exact hk
    exact ⟨h.order, h.waits, h.waiter, fun k d r hk => h.holder k d r (h3 k d r hk)⟩
  | lockAcquire c l n =>
    obtain ⟨_, _, g1, _, g2⟩ := hm
    obtain ⟨g3, g4, g5⟩ := h1 c l n rfl
    have hs : ∀ k, (Step.apply s (.lockAcquire c l n)).serving k = if k = l then s.serving l + 1 else s.serving k :=
      fun k => rfl
    refine ⟨fun k => ticketInv_step s _ hno k (h.order k) fun d m hd => by cases hd; exact g2, fun k m h3 h4 => ?_,
      fun d k m hd => ?_, fun k d r hk => ?_⟩
    · rw [hs] at h3
      obtain ⟨d, hd⟩ := h.waits k m (by split at h3 <;> [(rename_i hk; rw [hk]; omega); exact h3]) h4
      refine ⟨d, (ticket_upd_other s c l k _ d fun hx => ?_).trans hd⟩
      obtain ⟨rfl, rfl⟩ := hx
      rw [g2] at hd
      cases hd
      rw [if_pos rfl] at h3
      omega
    · by_cases hx : d = c ∧ k = l
      · obtain ⟨rfl, rfl⟩ := hx
        cases (ticket_upd_hit s d k _).symm.trans hd
      · exact h.waiter d k m ((ticket_upd_other s c l k _ d hx).symm.trans hd)
    · have hk : (if k = l then some (c, n) else s.locks k) = some (d, r) := hk
      split at hk
      · rename_i hkl
        cases hk
        exact ⟨g3, g4, by rw [hkl]; exact g5⟩
      · exact h.holder k d r hk
  | lockWait c l =>
    obtain ⟨g3, g4⟩ := h2 c l rfl
    have hs : ∀ k, (Step.apply s (.lockWait c l)).nextTicket k = if k = l then s.nextTicket l + 1 else s.nextTicket k :=
      fun k => rfl
    refine ⟨fun k => ticketInv_step s _ hno k (h.order k) nofun, fun k m h3 h4 => ?_, fun d k m hd => ?_, h.holder⟩
    · rw [hs] at h4
      by_cases hx : k = l ∧ m = s.nextTicket l
      · obtain ⟨rfl, rfl⟩ := hx
        exact ⟨c, ticket_upd_hit s c k _⟩
      · obtain ⟨d, hd⟩ := h.waits k m h3 (by
          split at h4
          · rename_i hk
            subst hk
            have : m ≠ s.nextTicket k := fun hm => hx ⟨rfl, hm⟩
            omega
          · exact h4)
        refine ⟨d, (ticket_upd_other s c l k _ d fun hx => ?_).trans hd⟩
        obtain ⟨rfl, rfl⟩ := hx
        rw [hm.2] at hd
        cases hd
    · by_cases hx : d = c ∧ k = l
      · rw [hx.1]
        exact ⟨g3, g4⟩
      · exact h.waiter d k m ((ticket_upd_other s c l k _ d hx).symm.trans hd)
  | alloc | access | free | send | ask | grant | share | clause | recv | allocFail | tick | touch | flushDev
  | writeBack | spec | noise | clockJump | spawnFail | join | mark | require =>
    exact h.same rfl rfl rfl rfl (fun _ => id) fun _ _ he _ => he
  | _ => exact hm.elim

end Gabbro.Core.Lang.M0a
