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
      ∀ h' e' v, evs[k]? ≠ some (.drainDevTo h' e' v) ∨ ¬(h' = toHandle entry.2.1 ∧ e' = entry.2.2) ∨
        identAlive (fun j => evs[j]?) entry.2.2.loc (toHandle entry.2.1) entry.2.2 w (k + 1) = true)
    (hclear : readStep s evs r ≠ .drainDev entry.2.2.loc ∧ readStep s evs r ≠ .crash ∧
      (∀ d, readStep s evs r ≠ .resetDev d) ∧
      ∀ h' e' v, readStep s evs r ≠ .drainDevTo h' e' v ∨ ¬(h' = toHandle entry.2.1 ∧ e' = entry.2.2) ∨
        identAlive (fun j => (evs ++ [readStep s evs r])[j]?) entry.2.2.loc (toHandle entry.2.1)
          entry.2.2 w (evs.length + 1) = true) :
    ∃ w', (evs ++ [readStep s evs r])[w']? = some (.devWrite (toHandle entry.2.1) entry.2.2) ∧
      ∀ k, w' < k → k < (evs ++ [readStep s evs r]).length →
        (evs ++ [readStep s evs r])[k]? ≠ some (.drainDev entry.2.2.loc) ∧
        (evs ++ [readStep s evs r])[k]? ≠ some .crash ∧
        (∀ d, (evs ++ [readStep s evs r])[k]? ≠ some (.resetDev d)) ∧
        ∀ h' e' v, (evs ++ [readStep s evs r])[k]? ≠ some (.drainDevTo h' e' v) ∨
          ¬(h' = toHandle entry.2.1 ∧ e' = entry.2.2) ∨
          identAlive (fun j => (evs ++ [readStep s evs r])[j]?) entry.2.2.loc
            (toHandle entry.2.1) entry.2.2 w' (k + 1) = true := by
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
            rcases h4 h' e' v' with hh | hh | hh
            · exact Or.inl (fun hkEv => hh (by rw [get_snoc_lt hk] at hkEv; exact hkEv))
            · exact Or.inr (Or.inl hh)
            · refine Or.inr (Or.inr ?_)
              have h1 : identAlive (fun j => (evs ++ [readStep s evs r])[j]?) entry.2.2.loc
                  (toHandle entry.2.1) entry.2.2 w (k + 1) =
                  identAlive (fun j => evs[j]?) entry.2.2.loc (toHandle entry.2.1) entry.2.2
                    w (k + 1) := by
                unfold identAlive
                rw [identState_congr
                  (fun j hj => get_snoc_lt (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) hk))]
              rw [h1]
              exact hh
        · have hkeq : k = evs.length := by omega
          subst hkeq
          rw [get_snoc_eq]
          refine ⟨fun hh => hclear.1 (Option.some.inj hh), fun hh => hclear.2.1 (Option.some.inj hh),
            fun d hh => hclear.2.2.1 d (Option.some.inj hh), ?_⟩
          intro h' e' v'
          rcases hclear.2.2.2 h' e' v' with hh1 | hh1 | hh1
          · exact Or.inl (fun hh => hh1 (Option.some.inj hh))
          · exact Or.inr (Or.inl hh1)
          · exact Or.inr (Or.inr hh1)

/-- The segment conditions (no coalescing drain, crash or reset of the word since the posting,
    and every landed drain naming the entry leaves it queued) keep the posting pending. -/
theorem identAlive_of_segment {evs : List Ev} {entry : Ctx × Cap × Event} {w : Nat}
    (hw : evs[w]? = some (.devWrite (toHandle entry.2.1) entry.2.2))
    (hseg : ∀ k, w < k → k < evs.length → evs[k]? ≠ some (.drainDev entry.2.2.loc) ∧
      evs[k]? ≠ some .crash ∧ (∀ d, evs[k]? ≠ some (.resetDev d)) ∧
      ∀ h' e' v, evs[k]? ≠ some (.drainDevTo h' e' v) ∨ ¬(h' = toHandle entry.2.1 ∧ e' = entry.2.2) ∨
        identAlive (fun j => evs[j]?) entry.2.2.loc (toHandle entry.2.1) entry.2.2 w (k + 1) = true) :
    identAlive (fun j => evs[j]?) entry.2.2.loc (toHandle entry.2.1) entry.2.2 w evs.length = true := by
  have key : ∀ u, w < u → u ≤ evs.length →
      identAlive (fun j => evs[j]?) entry.2.2.loc (toHandle entry.2.1) entry.2.2 w u = true := by
    intro u
    induction u with
    | zero => intro hu _; exact absurd hu (Nat.not_lt_zero w)
    | succ u ih =>
      intro hu hu2
      by_cases huw : u = w
      · subst huw
        exact identAlive_posting hw
      · have hwu : w < u := by omega
        have hult : u < evs.length := by omega
        have ih' := ih hwu (by omega)
        obtain ⟨hc1, hc2, hc3, hc4⟩ := hseg u hwu hult
        unfold identAlive at ih' ⊢
        rw [identState_succ]
        cases hev' : evs[u]? with
        | none =>
          simp only [identStep, hev']
          exact ih'
        | some x =>
          cases x with
          | devWrite h' e' =>
            by_cases hid : (decide (h' = toHandle entry.2.1) && e'.same entry.2.2) = true
            · simp only [identStep, hev', hid, eq_self_iff_true, ite_true,
                decide_eq_false (show ¬u = w by omega), Bool.or_false]
              exact ih'
            · have hnf : (decide (h' = toHandle entry.2.1) && e'.same entry.2.2) = false := by
                rw [← Bool.not_eq_true]; exact hid
              simp only [identStep, hev', hnf, Bool.false_eq_true, ite_false]
              exact ih'
          | drainDevTo h' e' v' =>
            rcases hc4 h' e' v' with h1 | h1 | h1
            · exact absurd hev' h1
            · have hnf : (decide (h' = toHandle entry.2.1) && e'.same entry.2.2) = false := by
                rw [← Bool.not_eq_true]
                intro htrue
                rw [Bool.and_eq_true] at htrue
                apply h1
                refine ⟨?_, Event.same_eq htrue.2⟩
                by_contra hc
                rw [decide_eq_false hc] at htrue
                cases htrue.1
              simp only [identStep, hev', hnf, Bool.false_eq_true, ite_false]
              exact ih'
            · unfold identAlive at h1
              rw [identState_succ] at h1
              exact h1
          | drainDev l'' =>
            by_cases hl'' : l'' = entry.2.2.loc
            · subst hl''
              exact absurd hev' hc1
            · simp only [identStep, hev', hl'', if_false]
              exact ih'
          | crash => exact absurd hev' hc2
          | resetDev d' => exact absurd hev' (hc3 d')
          | _ =>
            simp only [identStep, hev']
            exact ih'
  exact key evs.length (List.getElem?_eq_some_iff.mp hw).1 (Nat.le_refl _)

theorem exists_killing_event {evs : List Ev} {l : Loc} {h : Handle} {e : Event} {w : Nat}
    (hw : evs[w]? = some (.devWrite h e)) :
    ∀ {u : Nat}, w < u → identAlive (fun j => evs[j]?) l h e w u = false →
      ∃ k, w < k ∧ k < u ∧ (evs[k]? = some (.drainDev l) ∨ evs[k]? = some .crash ∨
        (∃ d, evs[k]? = some (.resetDev d)) ∨
        (∃ v, evs[k]? = some (.drainDevTo h e v) ∧
          identAlive (fun j => evs[j]?) l h e w (k + 1) = false)) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hwu hfalse
    by_cases hu0 : u = 0
    · subst hu0
      exact absurd hwu (Nat.not_lt_zero w)
    by_cases huw1 : u = w + 1
    · subst huw1
      rw [identAlive_posting hw] at hfalse
      cases hfalse
    · by_cases hprev : identAlive (fun j => evs[j]?) l h e w (u - 1) = false
      · obtain ⟨k, hk1, hk2, hk3⟩ := ih (u - 1) (by omega) (by omega) hprev
        exact ⟨k, hk1, by omega, hk3⟩
      · have hprevT : identAlive (fun j => evs[j]?) l h e w (u - 1) = true := by
          cases hb : identAlive (fun j => evs[j]?) l h e w (u - 1) with
          | false => exact absurd hb hprev
          | true => rfl
        have hkstep : (identStep (fun j => evs[j]?) l h e w
            (identState (fun j => evs[j]?) l h e w (u - 1)) (u - 1)).2 = false := by
          have h1 := hfalse
          unfold identAlive at h1
          have hu1 : u = (u - 1) + 1 := by omega
          rw [hu1, identState_succ] at h1
          exact h1
        have hprev2 : (identState (fun j => evs[j]?) l h e w (u - 1)).2 = true := hprevT
        cases hev : evs[u - 1]? with
        | none =>
          simp only [identStep, hev] at hkstep
          rw [hprev2] at hkstep
          cases hkstep
        | some x =>
          cases x with
          | devWrite h' e' =>
            by_cases hid : (decide (h' = h) && e'.same e) = true
            · simp only [identStep, hev, hid, eq_self_iff_true, ite_true,
                decide_eq_false (show ¬u - 1 = w by omega), Bool.or_false, hprev2] at hkstep
              cases hkstep
            · have hnf : (decide (h' = h) && e'.same e) = false := by
                rw [← Bool.not_eq_true]; exact hid
              simp only [identStep, hev, hnf, Bool.false_eq_true, ite_false, hprev2] at hkstep
              cases hkstep
          | drainDevTo h' e' v =>
            by_cases hid : (decide (h' = h) && e'.same e) = true
            · rw [Bool.and_eq_true] at hid
              have hh1 : h' = h := by
                by_contra hc
                rw [decide_eq_false hc] at hid
                cases hid.1
              have hh2 : e' = e := Event.same_eq hid.2
              subst hh1
              subst hh2
              refine ⟨u - 1, by omega, by omega, Or.inr (Or.inr (Or.inr ⟨v, hev, ?_⟩))⟩
              have hu1 : u - 1 + 1 = u := by omega
              rw [hu1]
              exact hfalse
            · have hnf : (decide (h' = h) && e'.same e) = false := by
                rw [← Bool.not_eq_true]; exact hid
              simp only [identStep, hev, hnf, Bool.false_eq_true, ite_false, hprev2] at hkstep
              cases hkstep
          | drainDev l' =>
            by_cases hl' : l' = l
            · subst hl'
              exact ⟨u - 1, by omega, by omega, Or.inl hev⟩
            · simp only [identStep, hev, hl', if_false, hprev2] at hkstep
              cases hkstep
          | crash => exact ⟨u - 1, by omega, by omega, Or.inr (Or.inl hev)⟩
          | resetDev d => exact ⟨u - 1, by omega, by omega, Or.inr (Or.inr (Or.inl ⟨d, hev⟩))⟩
          | _ =>
            simp only [identStep, hev, hprev2] at hkstep
            cases hkstep

end Gabbro.Core.AB
