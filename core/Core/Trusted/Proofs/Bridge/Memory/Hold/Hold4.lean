module

public import Core.Trusted.Proofs.Bridge.Memory.Hold.Hold3

/-
  The parts of `HoldInv` that every admitted step keeps the same way (the obligations of uses, grants and
  wrap targets), and `HoldInv` across a neutral step.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv usableB_sound)

theorem gives_back {P : List Ev} {e : Ev} {c : Ctx} {h : Handle} {g : Nat} (hl : g < P.length)
    (hg : (XL (P ++ [e])).Gives c h g) : (XL P).Gives c h g := by
  have gg : (P ++ [e])[g]? = P[g]? := get_append_lt hl
  rcases hg with ⟨size, owner, label, kind, purpose, dur, hev, hw⟩ | ⟨d, a, hev⟩ | ⟨h0, hev, hb, hgn, hwr⟩
  · exact Or.inl ⟨size, owner, label, kind, purpose, dur, gg.symm.trans hev, hw⟩
  · exact Or.inr (Or.inl ⟨d, a, gg.symm.trans hev⟩)
  · exact Or.inr (Or.inr ⟨h0, gg.symm.trans hev, hb, hgn, hwr⟩)

/-- Holding after the appended event, given by an old event, is holding before it. -/
theorem hh_back {P : List Ev} {e : Ev} {c : Ctx} {h : Handle} {g : Nat} (hgl : g < P.length)
    (hgv : (XL (P ++ [e])).Gives c h g)
    (hno : ∀ l, g < l → l < (P ++ [e]).length → ¬ (XL (P ++ [e])).Loses c h l) : HH P c h P.length :=
  ⟨g, hgl, gives_back hgl hgv, fun l hgl' hli hlos =>
    hno l hgl' (by rw [len_append_one]; exact Nat.lt_succ_of_lt hli) (by
      rcases hlos with ⟨d, a, hev⟩ | ⟨d, hev⟩ | hev | hev | hev | ⟨r, hev⟩ | hev
      · exact Or.inl ⟨d, a, get_append_of_some hev⟩
      · exact Or.inr (Or.inl ⟨d, get_append_of_some hev⟩)
      · exact Or.inr (Or.inr (Or.inl (get_append_of_some hev)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (get_append_of_some hev))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (get_append_of_some hev)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, get_append_of_some hev⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (get_append_of_some hev)))))))⟩

theorem allocAt_lift' {P : List Ev} {e : Ev} {a c b sz : Nat} (h : AllocAt P a c b sz) :
    AllocAt (P ++ [e]) a c b sz := allocAt_append h

theorem event_eq_wrap {rd : Reader} {r : Step} {c dest : Nat} {key : Handle} (h : rd.event r = Ev.wrap c key dest) :
    ∃ k0, r = .wrap c k0 dest := by
  cases r with
  | wrap c0 k0 d0 =>
      simp only [Reader.event, Ev.wrap.injEq] at h
      obtain ⟨rfl, _, rfl⟩ := h
      exact ⟨k0, rfl⟩
  | _ => cases h

/-- The obligations of uses, grants and wrap targets after an admitted step. -/
theorem usesWraps_step {P : List Ev} {rd : Reader} {k : Book} {r : Step} {d : Nat} {budget : Domain → Option Nat}
    (hh : HoldInv P rd) (hc : CellInv P rd k) (hg : stepGuarantees d budget rd.state r)
    (hadm : admitted k rd.state r = true) :
    (∀ (i : Nat) (ev : Ev) (c : Ctx) (h : Handle), (P ++ [rd.event r])[i]? = some ev →
      (ev.Uses c h ∨ ∃ d a, ev = .grant c d h a) →
      HH (P ++ [rd.event r]) c h i ∧ NoEndBefore (P ++ [rd.event r]) h.base h.gen i ∧
        ∃ a sz o l kd pu du, a < i ∧ (P ++ [rd.event r])[a]? = some (Ev.alloc c h.base sz h.gen o l kd pu du)) ∧
    (∀ (i c : Nat) (key : Handle) (dest : Nat), (P ++ [rd.event r])[i]? = some (Ev.wrap c key dest) →
      ∃ gen, NoEndBefore (P ++ [rd.event r]) dest gen i ∧
        ∃ a sz o l kd pu du, a < i ∧ (P ++ [rd.event r])[a]? = some (Ev.alloc c dest sz gen o l kd pu du)) := by
  refine ⟨?_, ?_⟩
  · intro i ev c h hi hu
    rcases get_append_cases hi with ⟨hil, hi'⟩ | ⟨rfl, heq⟩
    · obtain ⟨h1, h2, a, sz, o, l, kd, pu, du, ha, hev⟩ := hh.uses i ev c h hi' hu
      exact ⟨hh_lift (Nat.le_of_lt hil) h1, noEnd_lift (Nat.le_of_lt hil) h2, a, sz, o, l, kd, pu, du, ha,
        get_append_of_some hev⟩
    · subst heq
      obtain ⟨via, hus, rfl⟩ := uses_usable hg hadm hu
      obtain ⟨h1, h2, a, sz, o, l, kd, pu, du, ha, hev⟩ := usable_obl hh hc hus
      exact ⟨hh_lift (Nat.le_refl _) h1, noEnd_lift (Nat.le_refl _) h2, a, sz, o, l, kd, pu, du, ha,
        get_append_of_some hev⟩
  · intro i c key dest hi
    rcases get_append_cases hi with ⟨hil, hi'⟩ | ⟨rfl, heq⟩
    · obtain ⟨gen, h2, a, sz, o, l, kd, pu, du, ha, hev⟩ := hh.wraps i c key dest hi'
      exact ⟨gen, noEnd_lift (Nat.le_of_lt hil) h2, a, sz, o, l, kd, pu, du, ha, get_append_of_some hev⟩
    · obtain ⟨k0, rfl⟩ := event_eq_wrap heq.symm
      have hs := adm_step hadm
      simp only [admittedStep, List.any_eq_true, Bool.and_eq_true] at hs
      obtain ⟨cap, hcap, hu, hloc⟩ := hs
      have hloc' : cap.loc = dest := holds_of_decide hloc
      subst hloc'
      obtain ⟨_, h2, a, sz, o, l, kd, pu, du, ha, hev⟩ := usable_obl hh hc (usableB_sound hu)
      exact ⟨cap.gen, noEnd_lift (Nat.le_refl _) h2, a, sz, o, l, kd, pu, du, ha, get_append_of_some hev⟩

end Gabbro.Core.Bridge
