module

public import Core.Trusted.Proofs.AB.Inv.VisStep

/-
  A pending device write stays pending in the reading after an appending step that clears no queue
  at its word (`segment_extend`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A pending device write stays pending in the reading after a further step that clears no queue
    at its word. -/
theorem segment_extend {s : State} {evs : List Ev} {r : Step} {entry : Ctx × Cap × Event} {w : Nat}
    (hw : evs[w]? = some (.devWrite (toHandle entry.2.1) entry.2.2))
    (hseg : ∀ k, w < k → k < evs.length → evs[k]? ≠ some (.drainDev entry.2.2.loc) ∧
      evs[k]? ≠ some .crash ∧ (∀ d, evs[k]? ≠ some (.resetDev d)) ∧
      ∀ h' e' v, evs[k]? ≠ some (.drainDevTo h' e' v) ∨ ¬(h' = toHandle entry.2.1 ∧ e' = entry.2.2))
    (hclear : readStep s evs r ≠ .drainDev entry.2.2.loc ∧ readStep s evs r ≠ .crash ∧
      (∀ d, readStep s evs r ≠ .resetDev d) ∧
      ∀ h' e' v, readStep s evs r ≠ .drainDevTo h' e' v ∨ ¬(h' = toHandle entry.2.1 ∧ e' = entry.2.2)) :
    ∃ w', (evs ++ [readStep s evs r])[w']? = some (.devWrite (toHandle entry.2.1) entry.2.2) ∧
      ∀ k, w' < k → k < (evs ++ [readStep s evs r]).length →
        (evs ++ [readStep s evs r])[k]? ≠ some (.drainDev entry.2.2.loc) ∧
        (evs ++ [readStep s evs r])[k]? ≠ some .crash ∧
        (∀ d, (evs ++ [readStep s evs r])[k]? ≠ some (.resetDev d)) ∧
        ∀ h' e' v, (evs ++ [readStep s evs r])[k]? ≠ some (.drainDevTo h' e' v) ∨
          ¬(h' = toHandle entry.2.1 ∧ e' = entry.2.2) := by
      refine ⟨w, ?_, ?_⟩
      · rw [get_snoc_lt (List.getElem?_eq_some_iff.mp hw).1]
        exact hw
      · intro k hk1 hk2
        rw [length_snoc] at hk2
        by_cases hk : k < evs.length
        · obtain ⟨h1, h2, h3, h4⟩ := hseg k hk1 hk
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro hkEv
            exact h1 (by rw [get_snoc_lt hk] at hkEv; exact hkEv)
          · intro hkEv
            exact h2 (by rw [get_snoc_lt hk] at hkEv; exact hkEv)
          · intro d hkEv
            exact h3 d (by rw [get_snoc_lt hk] at hkEv; exact hkEv)
          · intro h' e' v'
            rcases h4 h' e' v' with hh | hh
            · exact Or.inl (fun hkEv => hh (by rw [get_snoc_lt hk] at hkEv; exact hkEv))
            · exact Or.inr hh
        · have hkeq : k = evs.length := by omega
          subst hkeq
          rw [get_snoc_eq]
          refine ⟨fun hh => hclear.1 (Option.some.inj hh), fun hh => hclear.2.1 (Option.some.inj hh),
            fun d hh => hclear.2.2.1 d (Option.some.inj hh), ?_⟩
          intro h' e' v'
          rcases hclear.2.2.2 h' e' v' with hh1 | hh1
          · exact Or.inl (fun hh => hh1 (Option.some.inj hh))
          · exact Or.inr hh1

end Gabbro.Core.AB
