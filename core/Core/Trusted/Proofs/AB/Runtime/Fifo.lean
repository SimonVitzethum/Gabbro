module

public import Core.Trusted.Proofs.AB.Runtime.Tickets
public import Core.Trusted.Proofs.AB.Runtime.Seen

/-
  A lock of A goes to its waiters in the order they came. Tickets are drawn in increasing order, the served
  ticket rises by one at each acquisition and only its holder acquires; so between the wait of `c₁` and an
  acquisition by a later waiter `c₂` the served ticket passes the ticket of `c₁`, at an acquisition that
  only `c₁` can make. Read as events, this is B's axiom that no later waiter takes the lock first, and the
  waits for one lock are ordered by their hand-over.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- The state after the first `n` steps of the run. -/
abbrev stAt (dom : Ctx → Domain) (dR : Option (Nat × Nat)) (run : Run) (n : Nat) : State := (State.empty dom dR).after (run.take n)

theorem stAt_succ {dom : Ctx → Domain} {run : Run} {n : Nat} (hn : n < run.length) :
    stAt dom dR run (n + 1) = Step.apply (stAt dom dR run n) run[n] := after_succ _ run hn

theorem get_of_some {run : Run} {k : Nat} {r : Step} (h : run[k]? = some r) (hk : k < run.length) : run[k] = r := by
  rw [List.getElem?_eq_getElem hk] at h
  exact Option.some.inj h

/-- The tickets of every lock stay in order along a run of A. -/
theorem ticketInv_run {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) (l : Lock)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ n, n ≤ run.length → TicketInv (stAt dom dR run n) l := by
  intro n
  induction n with
  | zero => intro _; exact ⟨Nat.le_refl _, (fun c t h => by cases h), (fun c c' t h => by cases h)⟩
  | succ n ih =>
    intro hn
    have hnl : n < run.length := by omega
    rw [stAt_succ hnl]
    refine ticketInv_step _ _ (fun snap heq => hres snap (heq ▸ List.getElem_mem hnl)) l (ih (by omega)) fun c rank hr => ?_
    have ho := allSteps_at horig hnl
    rw [hr] at ho
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hTk, _⟩
    · exact hp
    · exact ho.elim
    · cases hTk

/-- In a run of A, a context that started waiting for a lock before another acquires it before the other's
    next acquisition, unless a crash comes between. -/
theorem fifo_run {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw))
    (hres : ∀ snap : Snap, .restore snap ∉ run) {w₁ w₂ a₂ : Nat} {c₁ c₂ : Ctx} {l : Lock} {r₂ : Nat}
    (hw₁ : run[w₁]? = some (.lockWait c₁ l)) (hw₂ : run[w₂]? = some (.lockWait c₂ l))
    (h12 : w₁ < w₂) (ha₂ : run[a₂]? = some (.lockAcquire c₂ l r₂)) (h2a : w₂ < a₂)
    (hnc : ∀ k, w₁ < k → k < a₂ → run[k]? ≠ some .crash ∧ run[k]? ≠ some .crashWarm) :
    ∃ a₁ r₁, w₁ < a₁ ∧ a₁ < a₂ ∧ run[a₁]? = some (.lockAcquire c₁ l r₁) := by
  have hlen : a₂ < run.length := (List.getElem?_eq_some_iff.mp ha₂).1
  obtain ⟨t₁, ht₁⟩ : ∃ t, (stAt dom dR run w₁).nextTicket l = t := ⟨_, rfl⟩
  obtain ⟨t₂, ht₂⟩ : ∃ t, (stAt dom dR run w₂).nextTicket l = t := ⟨_, rfl⟩
  have hS1 : stAt dom dR run (w₁ + 1) = Step.apply (stAt dom dR run w₁) (.lockWait c₁ l) := by
    rw [stAt_succ (by omega), get_of_some hw₁ (by omega)]
  have hS2 : stAt dom dR run (w₂ + 1) = Step.apply (stAt dom dR run w₂) (.lockWait c₂ l) := by
    rw [stAt_succ (by omega), get_of_some hw₂ (by omega)]
  have hT1 : (stAt dom dR run (w₁ + 1)).ticket c₁ l = some t₁ := by rw [hS1, ← ht₁]; exact ticket_upd_hit _ _ _ _
  have hN1 : (stAt dom dR run (w₁ + 1)).nextTicket l = t₁ + 1 := by rw [hS1, ← ht₁]; exact apply_wait_next _ _ _
  have hT2 : (stAt dom dR run (w₂ + 1)).ticket c₂ l = some t₂ := by rw [hS2, ← ht₂]; exact ticket_upd_hit _ _ _ _
  have hmono : ∀ m d, m + d ≤ run.length →
      (stAt dom dR run m).nextTicket l ≤ (stAt dom dR run (m + d)).nextTicket l := by
    intro m d
    induction d with
    | zero => intro _; exact Nat.le_refl _
    | succ d ih =>
      intro h
      have h1 := ih (by omega)
      rw [show m + (d + 1) = (m + d) + 1 by omega, stAt_succ (by omega)]
      exact Nat.le_trans h1 (apply_next _ _ (fun snap heq => hres snap (heq ▸ List.getElem_mem (show m + d < run.length by omega))) _)
  have h21 : t₁ + 1 ≤ t₂ := by
    have := hmono (w₁ + 1) (w₂ - (w₁ + 1)) (by omega)
    rw [show w₁ + 1 + (w₂ - (w₁ + 1)) = w₂ by omega, hN1, ht₂] at this
    exact this
  -- `c₁` keeps its ticket until it acquires
  have hA : ∀ d, w₁ + 1 + d ≤ a₂ →
      (∃ a₁ r₁, w₁ < a₁ ∧ a₁ < w₁ + 1 + d ∧ run[a₁]? = some (.lockAcquire c₁ l r₁)) ∨
        (stAt dom dR run (w₁ + 1 + d)).ticket c₁ l = some t₁ := by
    intro d
    induction d with
    | zero => intro _; exact Or.inr hT1
    | succ d ih =>
      intro hd
      rcases ih (by omega) with ⟨a, r, h1, h2, h3⟩ | hcur
      · exact Or.inl ⟨a, r, h1, by omega, h3⟩
      · have hk : w₁ + 1 + d < run.length := by omega
        rw [show w₁ + 1 + (d + 1) = (w₁ + 1 + d) + 1 by omega, stAt_succ hk]
        rcases apply_ticket (stAt dom dR run (w₁ + 1 + d)) run[w₁ + 1 + d] (fun snap heq => hres snap (heq ▸ List.getElem_mem hk)) c₁ l with
          he | ⟨hr, _⟩ | ⟨rank, hr, _⟩ | hr
        · exact Or.inr (he.trans hcur)
        · have ho := allSteps_at horig hk
          rcases hr with hr | hr <;> rw [hr] at ho
          rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hTk, _⟩
          · exact absurd ((hp : (stAt dom dR run (w₁ + 1 + d)).ticket c₁ l = none).symm.trans hcur)
              (fun h => by cases h)
          · exact ho.elim
          · cases hTk
        · exact Or.inl ⟨w₁ + 1 + d, rank, by omega, by omega, by rw [List.getElem?_eq_getElem hk, hr]⟩
        · rcases hr with hr | hr
          · exact absurd (by rw [List.getElem?_eq_getElem hk, hr]) (hnc (w₁ + 1 + d) (by omega) (by omega)).1
          · exact absurd (by rw [List.getElem?_eq_getElem hk, hr]) (hnc (w₁ + 1 + d) (by omega) (by omega)).2
  -- every ticket `c₂` holds after its wait is at least its first one
  have hB : ∀ d, w₂ + 1 + d ≤ a₂ → ∀ t, (stAt dom dR run (w₂ + 1 + d)).ticket c₂ l = some t → t₂ ≤ t := by
    intro d
    induction d with
    | zero =>
      intro _ t ht
      rw [show w₂ + 1 + 0 = w₂ + 1 by omega, hT2] at ht
      cases ht
      exact Nat.le_refl _
    | succ d ih =>
      intro hd t ht
      have hk : w₂ + 1 + d < run.length := by omega
      rw [show w₂ + 1 + (d + 1) = (w₂ + 1 + d) + 1 by omega, stAt_succ hk] at ht
      rcases apply_ticket (stAt dom dR run (w₂ + 1 + d)) run[w₂ + 1 + d] (fun snap heq => hres snap (heq ▸ List.getElem_mem hk)) c₂ l with
        he | ⟨_, he⟩ | ⟨rank, _, he⟩ | hr
      · rw [he] at ht
        exact ih (by omega) t ht
      · rw [he] at ht
        cases ht
        have h1 := hmono w₂ (1 + d) (by omega)
        rw [show w₂ + (1 + d) = w₂ + 1 + d by omega, ht₂] at h1
        exact h1
      · rw [he] at ht
        cases ht
      · rcases hr with hr | hr
        · exact absurd (by rw [List.getElem?_eq_getElem hk, hr]) (hnc (w₂ + 1 + d) (by omega) (by omega)).1
        · exact absurd (by rw [List.getElem?_eq_getElem hk, hr]) (hnc (w₂ + 1 + d) (by omega) (by omega)).2
  -- the served ticket at the acquisition of `c₂` is above the ticket of `c₁`
  have hσ : t₁ < (stAt dom dR run a₂).serving l := by
    have ho := allSteps_at horig hlen
    rw [get_of_some ha₂ hlen] at ho
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hTk, _⟩
    · have hp' : (stAt dom dR run a₂).ticket c₂ l = some ((stAt dom dR run a₂).serving l) := hp
      have h1 := hB (a₂ - (w₂ + 1)) (by omega) _ (by rw [show w₂ + 1 + (a₂ - (w₂ + 1)) = a₂ by omega]; exact hp')
      omega
    · exact ho.elim
    · cases hTk
  have hs1 : (stAt dom dR run (w₁ + 1)).serving l ≤ t₁ :=
    ((ticketInv_run horig l hres (w₁ + 1) (by omega)).2.1 c₁ t₁ hT1).1
  -- the served ticket passes the ticket of `c₁` at an acquisition
  have hC : ∀ d, w₁ + 1 + d ≤ a₂ → t₁ < (stAt dom dR run (w₁ + 1 + d)).serving l →
      ∃ k c r, w₁ < k ∧ k < w₁ + 1 + d ∧ run[k]? = some (.lockAcquire c l r) ∧ (stAt dom dR run k).serving l = t₁ := by
    intro d
    induction d with
    | zero => intro _ h; rw [show w₁ + 1 + 0 = w₁ + 1 by omega] at h; omega
    | succ d ih =>
      intro hd hlt
      by_cases hprev : t₁ < (stAt dom dR run (w₁ + 1 + d)).serving l
      · obtain ⟨k, c, r, h1, h2, h3, h4⟩ := ih (by omega) hprev
        exact ⟨k, c, r, h1, by omega, h3, h4⟩
      · have hk : w₁ + 1 + d < run.length := by omega
        rw [show w₁ + 1 + (d + 1) = (w₁ + 1 + d) + 1 by omega, stAt_succ hk] at hlt
        rcases apply_serving (stAt dom dR run (w₁ + 1 + d)) run[w₁ + 1 + d] (fun snap heq => hres snap (heq ▸ List.getElem_mem hk)) l with he | ⟨c, rank, hr, he⟩ | hr
        · rw [he] at hlt
          omega
        · rw [he] at hlt
          exact ⟨w₁ + 1 + d, c, rank, by omega, by omega, by rw [List.getElem?_eq_getElem hk, hr], by omega⟩
        · rcases hr with hr | hr
          · exact absurd (by rw [List.getElem?_eq_getElem hk, hr]) (hnc (w₁ + 1 + d) (by omega) (by omega)).1
          · exact absurd (by rw [List.getElem?_eq_getElem hk, hr]) (hnc (w₁ + 1 + d) (by omega) (by omega)).2
  obtain ⟨k, c, r, hk1, hk2, hkr, hks⟩ :=
    hC (a₂ - (w₁ + 1)) (by omega) (by rw [show w₁ + 1 + (a₂ - (w₁ + 1)) = a₂ by omega]; exact hσ)
  have hka : k < a₂ := by omega
  have hkl : k < run.length := by omega
  have hck : (stAt dom dR run k).ticket c l = some t₁ := by
    have ho := allSteps_at horig hkl
    rw [get_of_some hkr hkl] at ho
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hTk, _⟩
    · have hp' : (stAt dom dR run k).ticket c l = some ((stAt dom dR run k).serving l) := hp
      rw [hp', hks]
    · exact ho.elim
    · cases hTk
  rcases hA (k - (w₁ + 1)) (by omega) with ⟨a, r1, h1, h2, h3⟩ | hcur
  · exact ⟨a, r1, h1, by omega, h3⟩
  · rw [show w₁ + 1 + (k - (w₁ + 1)) = k by omega] at hcur
    have hcc := (ticketInv_run horig l hres k (by omega)).2.2 c c₁ t₁ hck hcur
    subst hcc
    exact ⟨k, r, hk1, hka, hkr⟩

end Gabbro.Core.AB
