module

public import Core.Trusted.Proofs.Bridge.Control.Domain

/-
  The domains of `Ref` correspond to the domain switches read so far, and at every domain switch no cell
  allocated before it for the domain of the switching context is secret. So erasure holds in the reading.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv optAllB_sound)

/-- Domains correspond, and no domain switch leaves a secret cell of its domain behind. -/
structure DomInv (dom0 : Nat) (P : List Ev) (rd : Reader) : Prop where
  dom : ∀ c : Ctx, DA P dom0 c P.length (rd.state.dom c)
  erase : ∀ (i c d' : Nat), P[i]? = some (Ev.switchDomain c d') → ∀ d, DA P dom0 c i d →
    ∀ (m c0 base sz gen l pu du : Nat) (kd : CellKind), m < i →
      P[m]? = some (Ev.alloc c0 base sz gen d l kd pu du) → l = 0

theorem event_eq_switch {rd : Reader} {r : Step} {c d : Nat} (h : rd.event r = Ev.switchDomain c d) :
    r = .switchDomain c d := by
  cases r with
  | switchDomain a b =>
      simp only [Reader.event, Ev.switchDomain.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | _ => cases h

theorem dom_other {s : State} {r : Step} (hr : ∀ c d, r ≠ .switchDomain c d)
    (hsp : ∀ c c' d, r = .spawn c c' d → d = s.dom c') : (Step.apply s r).dom = s.dom := by
  cases r with
  | switchDomain c d => exact absurd rfl (hr c d)
  | spawn c c' d =>
      have hd := hsp c c' d rfl
      show upd s.dom c' d = s.dom
      funext x
      unfold upd
      split
      · next hx =>
          subst hx
          exact hd
      · rfl
  | _ => rfl

theorem domInv_step {P : List Ev} {rd : Reader} {k : Book} {r : Step} {d0 : Nat} {budget : Domain → Option Nat}
    {dom0 : Nat} (hdi : DomInv dom0 P rd) (hc : CellInv P rd k) (hb : BookInv budget rd.state k)
    (hg : stepGuarantees d0 budget rd.state r) (hadm : admitted k rd.state r = true) :
    DomInv dom0 (P ++ [rd.event r]) (rd.next P.length r) := by
  have hs := adm_step hadm
  refine ⟨?_, ?_⟩
  · intro c
    by_cases hr : ∃ c0 dd, r = .switchDomain c0 dd
    · obtain ⟨c0, dd, rfl⟩ := hr
      show DA _ dom0 c _ (upd rd.state.dom c0 dd c)
      unfold upd
      split
      · next hc0 =>
          subst hc0
          exact da_switch
      · next hc0 =>
          refine da_extend (hdi.dom c) ?_
          intro d' h'
          injection h' with h1
          exact hc0 h1.symm
    · have hr' : ∀ c d, r ≠ .switchDomain c d := fun c d h => hr ⟨c, d, h⟩
      have hsp : ∀ c c' d, r = .spawn c c' d → d = rd.state.dom c' := by
        intro c c' d hrs
        subst hrs
        simp only [admittedStep, Bool.and_eq_true] at hs
        exact holds_of_decide hs.1
      show DA _ dom0 c _ ((Step.apply rd.state r).dom c)
      rw [dom_other hr' hsp]
      refine da_extend (hdi.dom c) ?_
      intro d' h'
      exact hr' c d' (event_eq_switch h')
  · intro i c d' hi d hda m c0 base sz gen l pu du kd hm hal
    rcases get_append_cases hi with ⟨hil, hi'⟩ | ⟨rfl, heq⟩
    · rw [get_append_lt (Nat.lt_trans hm hil)] at hal
      exact hdi.erase i c d' hi' d ((da_append (Nat.le_of_lt hil)).mp hda) m c0 base sz gen l pu du kd hm hal
    · have hr := event_eq_switch heq.symm
      subst hr
      have hda' := (da_append (Nat.le_refl _)).mp hda
      have hdd := da_unique hda' (hdi.dom c)
      subst hdd
      rw [get_append_lt hm] at hal
      obtain ⟨cell, hcell, _, _, ho, hl, _⟩ := hc.ofEvent m c0 base sz gen _ l pu du kd hal
      have hmem := hb.cells base (by rw [hcell]; exact Option.some_ne_none _)
      simp only [admittedStep, List.all_eq_true] at hs
      have h1 := holds_of_decide (optAllB_sound (hs base hmem) cell hcell) ho
      rw [← hl]
      exact h1

end Gabbro.Core.Bridge
