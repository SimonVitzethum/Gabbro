module

public import Core.Trusted.Axiomatic.FlowB
public import Core.Trusted.Axiomatic.OfEvents
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Sort

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Concrete two-context execution for the B witness in `SecrecyRefutableB2`: an outside receive and
    grant, then context `0`'s tick, touch, store access, tick and touch. -/
def witBMsg : Message := ⟨7, 8, 42⟩
def witBHandle : Handle := ⟨4096, 0, true⟩

def witBX : Execution := Execution.ofList [
  .recv 1 witBMsg,
  .grant 1 0 witBHandle none 8,
  .tick 0 0 true,
  .touch 0 0 0,
  .access witBHandle ⟨0, .write, 4096, .rlx, 0, none, 0, 0, 0⟩ none 0,
  .tick 0 0 false,
  .touch 0 0 0] (fun _ => 0)

theorem witBEvent {k : Nat} {e : Ev} (h : witBX.event k = some e) :
    (k = 0 ∧ e = .recv 1 witBMsg) ∨ (k = 1 ∧ e = .grant 1 0 witBHandle none 8) ∨
    (k = 2 ∧ e = .tick 0 0 true) ∨ (k = 3 ∧ e = .touch 0 0 0) ∨
    (k = 4 ∧ e = .access witBHandle ⟨0, .write, 4096, .rlx, 0, none, 0, 0, 0⟩ none 0) ∨
    (k = 5 ∧ e = .tick 0 0 false) ∨ (k = 6 ∧ e = .touch 0 0 0) := by
  by_cases hk : k < 7
  · interval_cases k <;> simp only [witBX, Execution.ofList, List.getElem?_cons_zero,
      List.getElem?_cons_succ] at h
    · exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
    · exact Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (Option.some.inj h).symm⟩)))))
  · have hnone : witBX.event k = none := by
      show ([.recv 1 witBMsg, .grant 1 0 witBHandle none 8, .tick 0 0 true, .touch 0 0 0,
        .access witBHandle ⟨0, .write, 4096, .rlx, 0, none, 0, 0, 0⟩ none 0,
        .tick 0 0 false, .touch 0 0 0] : List Ev)[k]? = none
      rw [List.getElem?_eq_none]
      simp only [List.length_cons, List.length_nil]
      omega
    rw [hnone] at h
    cases h

theorem witBSw {i j : Nat} (h : Sw witBX i j) : i < j := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hij⟩ := h
    exact hij
  · exact h.1
  · obtain ⟨_, _, _, _, hij, _, _, _, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, hij⟩ := h
    exact hij
  · exact h.1
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, hij, _, _, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, hnw, _⟩ := h
    exact hnw.2.2.2.1
  · obtain ⟨_, _, _, _, _, hpdr⟩ := h
    exact hpdr.2.2.2.1
  · obtain ⟨_, _, _, _, _, _, _, _, hij, _⟩ := h
    exact hij

theorem witBHb {a b : Nat} (h : Hb witBX a b) : a < b := by
  induction h with
  | po hpo => exact hpo.1
  | sw hsw => exact witBSw hsw
  | trans _ _ ih1 ih2 => exact lt_trans ih1 ih2

/-- No crash event lies in the witness execution, so no crash lies between any two of its indices. -/
theorem witBNoCrash {a b : Nat} : ¬ witBX.CrashBetween a b := by
  rintro ⟨k, hk, -, -⟩
  rcases hk with hk | hk <;>
    rcases witBEvent hk with ⟨-, he⟩ | ⟨-, he⟩ | ⟨-, he⟩ | ⟨-, he⟩ | ⟨-, he⟩ | ⟨-, he⟩ | ⟨-, he⟩ <;>
    cases he

/-- Context `0`'s events in the witness execution, in order. -/
def witBEv0 : List (Nat × Ev) := [(2, .tick 0 0 true), (3, .touch 0 0 0),
  (4, .access witBHandle ⟨0, .write, 4096, .rlx, 0, none, 0, 0, 0⟩ none 0),
  (5, .tick 0 0 false), (6, .touch 0 0 0)]

theorem witBEventsOf0 {evs : List (Nat × Ev)} (h : witBX.EventsOf 0 evs) : evs = witBEv0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hmem : ∀ p ∈ evs, p ∈ witBEv0 := by
    intro p hp
    obtain ⟨hev, hctx⟩ := h2 p hp
    rcases witBEvent hev with ⟨hk, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ |
      ⟨hk, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩
    · have hp2 : p = (0, .recv 1 witBMsg) := Prod.ext hk he
      subst hp2
      rcases hctx with ⟨h01, -⟩ | hcr | hcrw
      · cases h01
      · cases hcr
      · cases hcrw
    · have hp2 : p = (1, .grant 1 0 witBHandle none 8) := Prod.ext hk he
      subst hp2
      rcases hctx with ⟨h01, -⟩ | hcr | hcrw
      · cases h01
      · cases hcr
      · cases hcrw
    · have hp2 : p = (2, .tick 0 0 true) := Prod.ext hk he
      subst hp2
      exact List.mem_cons_self
    · have hp2 : p = (3, .touch 0 0 0) := Prod.ext hk he
      subst hp2
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · have hp2 : p = (4, .access witBHandle ⟨0, .write, 4096, .rlx, 0, none, 0, 0, 0⟩ none 0) :=
        Prod.ext hk he
      subst hp2
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · have hp2 : p = (5, .tick 0 0 false) := Prod.ext hk he
      subst hp2
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · have hp2 : p = (6, .touch 0 0 0) := Prod.ext hk he
      subst hp2
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hsuper : ∀ p ∈ witBEv0, p ∈ evs := by
    intro p hp
    simp only [witBEv0, List.mem_cons, List.mem_singleton] at hp
    rcases hp with hp | hp | hp | hp | hp
    · obtain rfl := hp
      exact h1 2 _ rfl (Or.inl ⟨rfl, rfl⟩)
    · obtain rfl := hp
      exact h1 3 _ rfl (Or.inl ⟨rfl, rfl⟩)
    · obtain rfl := hp
      exact h1 4 _ rfl (Or.inl ⟨rfl, rfl⟩)
    · obtain rfl := hp
      exact h1 5 _ rfl (Or.inl ⟨rfl, rfl⟩)
    · rcases hp with hp | hp
      · obtain rfl := hp
        exact h1 6 _ rfl (Or.inl ⟨rfl, rfl⟩)
      · cases hp
  have hnodup : ∀ {l : List (Nat × Ev)}, l.Pairwise (fun p q => Hb witBX p.1 q.1) → l.Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons p ps ih =>
      intro hpair
      rw [List.pairwise_cons] at hpair
      rw [List.nodup_cons]
      exact ⟨fun hp => absurd (witBHb (hpair.1 p hp)) (lt_irrefl _), ih hpair.2⟩
  have hpair : evs.Pairwise (fun p q => p.1 < q.1) :=
    h3.imp (fun h => witBHb h)
  have hpair0 : witBEv0.Pairwise (fun p q => p.1 < q.1) := by
    simp only [witBEv0, List.pairwise_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, List.Pairwise.nil⟩
    · intro x hx
      simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | hx <;> first | omega | cases hx
    · intro x hx
      simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff] at hx
      rcases hx with rfl | rfl | rfl | hx <;> first | omega | cases hx
    · intro x hx
      simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff] at hx
      rcases hx with rfl | rfl | hx <;> first | omega | cases hx
    · intro x hx
      simp only [List.mem_singleton] at hx
      obtain rfl := hx
      omega
    · intro x hx
      exact absurd hx List.not_mem_nil
  have hirr : Std.Irrefl (fun p q : Nat × Ev => p.1 < q.1) :=
    ⟨fun a h => (lt_irrefl a.1 h).elim⟩
  exact List.Subset.antisymm_of_pairwise hpair hpair0 hmem hsuper

theorem witBEventsOfNe {c : Nat} (hc0 : c ≠ 0) (hc1 : c ≠ 1) {evs : List (Nat × Ev)}
    (h : witBX.EventsOf c evs) : evs = [] := by
  obtain ⟨-, h2, -⟩ := h
  cases evs with
  | nil => rfl
  | cons p ps =>
    have hp : p ∈ p :: ps := List.mem_cons_self
    obtain ⟨hev, hctx⟩ := h2 p hp
    rcases witBEvent hev with ⟨hk, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ |
      ⟨hk, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩
    · have hp2 : p = (0, .recv 1 witBMsg) := Prod.ext hk he
      subst hp2
      rcases hctx with ⟨hcc, -⟩ | hcr | hcrw
      · exact absurd hcc.symm hc1
      · cases hcr
      · cases hcrw
    · have hp2 : p = (1, .grant 1 0 witBHandle none 8) := Prod.ext hk he
      subst hp2
      rcases hctx with ⟨hcc, -⟩ | hcr | hcrw
      · exact absurd hcc.symm hc1
      · cases hcr
      · cases hcrw
    · have hp2 : p = (2, .tick 0 0 true) := Prod.ext hk he
      subst hp2
      rcases hctx with ⟨hcc, -⟩ | hcr | hcrw
      · exact absurd hcc.symm hc0
      · cases hcr
      · cases hcrw
    · have hp2 : p = (3, .touch 0 0 0) := Prod.ext hk he
      subst hp2
      rcases hctx with ⟨hcc, -⟩ | hcr | hcrw
      · exact absurd hcc.symm hc0
      · cases hcr
      · cases hcrw
    · have hp2 : p = (4, .access witBHandle ⟨0, .write, 4096, .rlx, 0, none, 0, 0, 0⟩ none 0) :=
        Prod.ext hk he
      subst hp2
      rcases hctx with ⟨hcc, -⟩ | hcr | hcrw
      · exact absurd hcc.symm hc0
      · cases hcr
      · cases hcrw
    · have hp2 : p = (5, .tick 0 0 false) := Prod.ext hk he
      subst hp2
      rcases hctx with ⟨hcc, -⟩ | hcr | hcrw
      · exact absurd hcc.symm hc0
      · cases hcr
      · cases hcrw
    · have hp2 : p = (6, .touch 0 0 0) := Prod.ext hk he
      subst hp2
      rcases hctx with ⟨hcc, -⟩ | hcr | hcrw
      · exact absurd hcc.symm hc0
      · cases hcr
      · cases hcrw


end Gabbro.Core.Axiomatic
