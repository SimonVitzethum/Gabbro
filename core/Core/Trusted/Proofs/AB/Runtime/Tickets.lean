module

public import Core.Trusted.Proofs.AB.Runtime.Lock

/-
  The tickets of a lock in a run of A: every step changes the ticket a context holds, the next ticket and the
  served ticket of a lock only in the ways the lock steps and a crash allow, and the tickets of a lock stay in
  order: served at most drawn, every held ticket between served and drawn, no ticket held twice.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref

theorem upd_eq {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) (x : α) :
    upd f a b x = if x = a then b else f x := rfl

/-- The tickets of lock `l` are in order. -/
def TicketInv (s : State) (l : Lock) : Prop :=
  s.serving l ≤ s.nextTicket l ∧ (∀ c t, s.ticket c l = some t → s.serving l ≤ t ∧ t < s.nextTicket l) ∧
  ∀ c c' t, s.ticket c l = some t → s.ticket c' l = some t → c = c'

theorem ticket_upd_other (s : State) (c' : Ctx) (l' l : Lock) (v : Option Nat) (c : Ctx)
    (h : ¬ (c = c' ∧ l = l')) : upd s.ticket c' (upd (s.ticket c') l' v) c l = s.ticket c l := by
  rw [upd_eq]
  split
  · next hc =>
    subst hc
    rw [upd_eq, if_neg (fun hl => h ⟨rfl, hl⟩)]
  · rfl

theorem ticket_upd_hit (s : State) (c : Ctx) (l : Lock) (v : Option Nat) :
    upd s.ticket c (upd (s.ticket c) l v) c l = v := by
  rw [upd_eq, if_pos rfl, upd_eq, if_pos rfl]

/-- What a step does to the ticket context `c` holds for lock `l`. -/
theorem apply_ticket (s : State) (r : Step) (hr : ∀ snap : Snap, r ≠ .restore snap) (c : Ctx) (l : Lock) :
    (r.apply s).ticket c l = s.ticket c l ∨
      (r = .lockWait c l ∧ (r.apply s).ticket c l = some (s.nextTicket l)) ∨
      (∃ rank, r = .lockAcquire c l rank ∧ (r.apply s).ticket c l = none) ∨ (r = .crash ∨ r = .crashWarm) := by
  cases r with
  | lockWait c' l' =>
    by_cases h : c = c' ∧ l = l'
    · obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inl ⟨rfl, ticket_upd_hit s c l _⟩)
    · exact Or.inl (ticket_upd_other s c' l' l _ c h)
  | lockAcquire c' l' rank =>
    by_cases h : c = c' ∧ l = l'
    · obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inr (Or.inl ⟨rank, rfl, ticket_upd_hit s c l _⟩))
    · exact Or.inl (ticket_upd_other s c' l' l _ c h)
  | crash => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | crashWarm => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | restore snap => exact absurd rfl (hr snap)
  | _ => exact Or.inl rfl

/-- A step never lowers the next ticket of a lock. -/
theorem apply_next (s : State) (r : Step) (hr : ∀ snap : Snap, r ≠ .restore snap) (l : Lock) :
    s.nextTicket l ≤ (r.apply s).nextTicket l := by
  cases r with
  | lockWait c' l' =>
    show s.nextTicket l ≤ upd s.nextTicket l' (s.nextTicket l' + 1) l
    rw [upd_eq]
    split
    · next h => rw [h]; omega
    · exact Nat.le_refl _
  | restore snap => exact absurd rfl (hr snap)
  | _ => exact Nat.le_refl _

/-- A wait for lock `l` draws its next ticket. -/
theorem apply_wait_next (s : State) (c : Ctx) (l : Lock) :
    (Step.apply s (.lockWait c l)).nextTicket l = s.nextTicket l + 1 := by
  show upd s.nextTicket l (s.nextTicket l + 1) l = _
  rw [upd_eq, if_pos rfl]

/-- What a step does to the served ticket of lock `l`. -/
theorem apply_serving (s : State) (r : Step) (hr : ∀ snap : Snap, r ≠ .restore snap) (l : Lock) :
    (r.apply s).serving l = s.serving l ∨
      (∃ c rank, r = .lockAcquire c l rank ∧ (r.apply s).serving l = s.serving l + 1) ∨ (r = .crash ∨ r = .crashWarm) := by
  cases r with
  | lockAcquire c' l' rank =>
    by_cases h : l = l'
    · subst h
      exact Or.inr (Or.inl ⟨c', rank, rfl, by
        show upd s.serving l (s.serving l + 1) l = _
        rw [upd_eq, if_pos rfl]⟩)
    · left
      show upd s.serving l' (s.serving l' + 1) l = _
      rw [upd_eq, if_neg h]
  | crash => exact Or.inr (Or.inr (Or.inl rfl))
  | crashWarm => exact Or.inr (Or.inr (Or.inr rfl))
  | restore snap => exact absurd rfl (hr snap)
  | _ => exact Or.inl rfl

/-- One step keeps the tickets in order, when an acquisition is by the holder of the served ticket. -/
theorem ticketInv_step (s : State) (r : Step) (hr : ∀ snap : Snap, r ≠ .restore snap) (l : Lock) (hi : TicketInv s l)
    (hacq : ∀ c rank, r = .lockAcquire c l rank → s.ticket c l = some (s.serving l)) :
    TicketInv (r.apply s) l := by
  obtain ⟨h1, h2, h3⟩ := hi
  cases r with
  | lockWait c' l' =>
    by_cases hl : l = l'
    · subst hl
      have hn := apply_wait_next s c' l
      have hs : (Step.apply s (.lockWait c' l)).serving l = s.serving l := rfl
      have ht : ∀ c, (Step.apply s (.lockWait c' l)).ticket c l =
          if c = c' then some (s.nextTicket l) else s.ticket c l := by
        intro c
        by_cases hc : c = c'
        · subst hc
          rw [if_pos rfl]
          exact ticket_upd_hit s c l _
        · rw [if_neg hc]
          exact ticket_upd_other s c' l l _ c (fun h => hc h.1)
      refine ⟨by rw [hn, hs]; omega, fun c t hct => ?_, fun c c'' t hct hct' => ?_⟩
      · rw [ht c] at hct
        rw [hn, hs]
        split at hct
        · cases hct
          exact ⟨h1, by omega⟩
        · have := h2 c t hct
          omega
      · rw [ht c] at hct
        rw [ht c''] at hct'
        split at hct <;> split at hct'
        · next hc hc'' => rw [hc, hc'']
        · next _ _ =>
          cases hct
          have := (h2 c'' _ hct').2
          omega
        · next _ _ =>
          cases hct'
          have := (h2 c _ hct).2
          omega
        · exact h3 c c'' t hct hct'
    · have hn : (Step.apply s (.lockWait c' l')).nextTicket l = s.nextTicket l := by
        show upd s.nextTicket l' (s.nextTicket l' + 1) l = _
        rw [upd_eq, if_neg hl]
      have hs : (Step.apply s (.lockWait c' l')).serving l = s.serving l := rfl
      have ht : ∀ c, (Step.apply s (.lockWait c' l')).ticket c l = s.ticket c l :=
        fun c => ticket_upd_other s c' l' l _ c (fun h => hl h.2)
      refine ⟨by rw [hn, hs]; exact h1, fun c t hct => ?_, fun c c'' t hct hct' => ?_⟩
      · rw [ht c] at hct
        rw [hn, hs]
        exact h2 c t hct
      · rw [ht c] at hct
        rw [ht c''] at hct'
        exact h3 c c'' t hct hct'
  | lockAcquire c' l' rank =>
    have hn : (Step.apply s (.lockAcquire c' l' rank)).nextTicket l = s.nextTicket l := rfl
    by_cases hl : l = l'
    · subst hl
      have hc' := hacq c' rank rfl
      have hs : (Step.apply s (.lockAcquire c' l rank)).serving l = s.serving l + 1 := by
        show upd s.serving l (s.serving l + 1) l = _
        rw [upd_eq, if_pos rfl]
      have ht : ∀ c, (Step.apply s (.lockAcquire c' l rank)).ticket c l =
          if c = c' then none else s.ticket c l := by
        intro c
        by_cases hc : c = c'
        · subst hc
          rw [if_pos rfl]
          exact ticket_upd_hit s c l _
        · rw [if_neg hc]
          exact ticket_upd_other s c' l l _ c (fun h => hc h.1)
      have hlt := (h2 c' _ hc').2
      refine ⟨by rw [hn, hs]; omega, fun c t hct => ?_, fun c c'' t hct hct' => ?_⟩
      · rw [ht c] at hct
        rw [hn, hs]
        split at hct
        · cases hct
        · next hc =>
          have hb := h2 c t hct
          have hne : t ≠ s.serving l := fun he => hc (h3 c c' t hct (by rw [he]; exact hc'))
          exact ⟨by omega, hb.2⟩
      · rw [ht c] at hct
        rw [ht c''] at hct'
        split at hct
        · cases hct
        · split at hct'
          · cases hct'
          · exact h3 c c'' t hct hct'
    · have hs : (Step.apply s (.lockAcquire c' l' rank)).serving l = s.serving l := by
        show upd s.serving l' (s.serving l' + 1) l = _
        rw [upd_eq, if_neg hl]
      have ht : ∀ c, (Step.apply s (.lockAcquire c' l' rank)).ticket c l = s.ticket c l :=
        fun c => ticket_upd_other s c' l' l _ c (fun h => hl h.2)
      refine ⟨by rw [hn, hs]; exact h1, fun c t hct => ?_, fun c c'' t hct hct' => ?_⟩
      · rw [ht c] at hct
        rw [hn, hs]
        exact h2 c t hct
      · rw [ht c] at hct
        rw [ht c''] at hct'
        exact h3 c c'' t hct hct'
  | crash =>
    refine ⟨Nat.le_refl _, fun c t hct => ?_, fun c c'' t hct _ => ?_⟩
    · cases hct
    · cases hct
  | crashWarm =>
    refine ⟨Nat.le_refl _, fun c t hct => ?_, fun c c'' t hct _ => ?_⟩
    · cases hct
    · cases hct
  | restore snap => exact absurd rfl (hr snap)
  | _ => exact ⟨h1, h2, h3⟩

end Gabbro.Core.AB
