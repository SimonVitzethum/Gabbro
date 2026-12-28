module

public import Core.Staged.Textbook

/-
  Proofs of the textbook implications of `Textbook`. Every theorem here is a leaf checked by the
  kernel: the pinned guarantees imply their textbook formulations, prefix agreement gives TINI,
  and the run-length reading of TINI is refuted by a two-run counterexample.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Memory safety gives spatial safety. -/
theorem memorySafe_spatial : memorySafe_spatialAussage := by
  intro init steps h
  intro k st hk
  have hms := h k st hk
  cases st with
  | access c via ev authBy dur =>
      simp only [memorySafeAt] at hms
      rcases hms with ⟨hus, _, cell, hcell, hle, hlt, hwrite, hlayout, hexec, hwidth, _⟩
      simp only [Usable] at hus
      rcases hus with ⟨_, cellU, hcellU, hlive, hgen⟩
      rw [hcell] at hcellU
      cases hcellU
      simp only [spatialSafeAt]
      exact ⟨cell, hcell, hlive, hgen, hle, hlt, fun h => hwrite (Or.inl h), fun h => hexec (Or.inl h), hlayout, hwidth⟩
  | ctEq c a b dur told =>
      simp only [memorySafeAt] at hms
      rcases hms with ⟨hua, hub, ⟨cellA, hcellA, hsizeA⟩, cellB, hcellB, hsizeB⟩
      simp only [Usable] at hua hub
      rcases hua with ⟨_, cellAU, hcellAU, hliveA, hgenA⟩
      rcases hub with ⟨_, cellBU, hcellBU, hliveB, hgenB⟩
      rw [hcellA] at hcellAU
      cases hcellAU
      rw [hcellB] at hcellBU
      cases hcellBU
      simp only [spatialSafeAt]
      exact ⟨⟨cellA, hcellA, hliveA, hgenA, hsizeA⟩, ⟨cellB, hcellB, hliveB, hgenB, hsizeB⟩⟩
  | devWrite c via ev =>
      simp only [memorySafeAt] at hms
      rcases hms with ⟨_, hus, _, cell, hcell, hle, hlt, hwrite, hlayout, hexec, hwidth, _⟩
      simp only [Usable] at hus
      rcases hus with ⟨_, cellU, hcellU, hlive, hgen⟩
      rw [hcell] at hcellU
      cases hcellU
      simp only [spatialSafeAt]
      exact ⟨cell, hcell, hlive, hgen, hle, hlt, fun _ => hwrite, fun _ => hexec, hlayout, hwidth⟩
  | _ => simp only [spatialSafeAt]

/-- Memory safety gives temporal safety: every handle a step uses is usable by memory safety (a grant and
    a share included), and a comparison's two handles are usable. -/
theorem memorySafe_temporal : memorySafe_temporalAussage := by
  intro init steps h k st hk
  have hms := h k st hk
  refine ⟨?_, ?_⟩
  · intro cap hcap
    cases st with
    | access c via ev authBy dur =>
        simp only [Step.capUsed, Option.some.injEq] at hcap
        subst hcap
        simp only [memorySafeAt] at hms
        rcases hms with ⟨hus, _⟩
        simp only [Usable] at hus
        rcases hus with ⟨hheld, cell, hcell, hlive, hgen⟩
        exact Or.inl ⟨hheld, cell, hcell, hlive, hgen⟩
    | free c via dur shp =>
        simp only [Step.capUsed, Option.some.injEq] at hcap
        subst hcap
        rcases hms with ⟨⟨hheld, cell, hcell, hlive, hgen⟩, _⟩ | hrec
        · exact Or.inl ⟨hheld, cell, hcell, hlive, hgen⟩
        · exact Or.inr (Or.inl ⟨c, dur, shp, rfl, hrec⟩)
    | quarantine c via =>
        simp only [Step.capUsed, Option.some.injEq] at hcap
        subst hcap
        simp only [memorySafeAt] at hms
        simp only [Usable] at hms
        rcases hms with ⟨hheld, cell, hcell, hlive, hgen⟩
        exact Or.inl ⟨hheld, cell, hcell, hlive, hgen⟩
    | protect c via =>
        simp only [Step.capUsed, Option.some.injEq] at hcap
        subst hcap
        simp only [memorySafeAt] at hms
        simp only [Usable] at hms
        rcases hms with ⟨hheld, cell, hcell, hlive, hgen⟩
        exact Or.inl ⟨hheld, cell, hcell, hlive, hgen⟩
    | crypto c key nonce purpose algo dur =>
        simp only [Step.capUsed, Option.some.injEq] at hcap
        subst hcap
        simp only [memorySafeAt] at hms
        rcases hms with ⟨hus, _⟩
        simp only [Usable] at hus
        rcases hus with ⟨hheld, cell, hcell, hlive, hgen⟩
        exact Or.inl ⟨hheld, cell, hcell, hlive, hgen⟩
    | wrap c key dest =>
        simp only [Step.capUsed, Option.some.injEq] at hcap
        subst hcap
        simp only [memorySafeAt] at hms
        rcases hms with ⟨hus, _⟩
        simp only [Usable] at hus
        rcases hus with ⟨hheld, cell, hcell, hlive, hgen⟩
        exact Or.inl ⟨hheld, cell, hcell, hlive, hgen⟩
    | erase c via =>
        simp only [Step.capUsed, Option.some.injEq] at hcap
        subst hcap
        simp only [memorySafeAt] at hms
        rcases hms with ⟨hus | hrec, _⟩
        case inr => exact Or.inr (Or.inr ⟨c, rfl, hrec⟩)
        simp only [Usable] at hus
        rcases hus with ⟨hheld, cell, hcell, hlive, hgen⟩
        exact Or.inl ⟨hheld, cell, hcell, hlive, hgen⟩
    | persist c via =>
        simp only [Step.capUsed, Option.some.injEq] at hcap
        subst hcap
        simp only [memorySafeAt] at hms
        simp only [Usable] at hms
        rcases hms with ⟨hheld, cell, hcell, hlive, hgen⟩
        exact Or.inl ⟨hheld, cell, hcell, hlive, hgen⟩
    | revoke c via =>
        simp only [Step.capUsed, Option.some.injEq] at hcap
        subst hcap
        simp only [memorySafeAt] at hms
        simp only [Usable] at hms
        rcases hms with ⟨hheld, cell, hcell, hlive, hgen⟩
        exact Or.inl ⟨hheld, cell, hcell, hlive, hgen⟩
    | grant c d cap0 auth =>
        simp only [Step.capUsed, Option.some.injEq] at hcap
        subst hcap
        simp only [memorySafeAt] at hms
        simp only [Usable] at hms
        rcases hms with ⟨hheld, cell, hcell, hlive, hgen⟩
        exact Or.inl ⟨hheld, cell, hcell, hlive, hgen⟩
    | share c d cap0 =>
        simp only [Step.capUsed, Option.some.injEq] at hcap
        subst hcap
        simp only [memorySafeAt] at hms
        simp only [Usable] at hms
        rcases hms with ⟨hheld, cell, hcell, hlive, hgen⟩
        exact Or.inl ⟨hheld, cell, hcell, hlive, hgen⟩
    | devWrite c via ev =>
        simp only [Step.capUsed, Option.some.injEq] at hcap
        subst hcap
        simp only [memorySafeAt] at hms
        rcases hms with ⟨_, hus, _⟩
        simp only [Usable] at hus
        rcases hus with ⟨hheld, cell, hcell, hlive, hgen⟩
        exact Or.inl ⟨hheld, cell, hcell, hlive, hgen⟩
    | _ =>
        simp only [Step.capUsed] at hcap
        cases hcap
  · cases st with
    | ctEq c a b dur told =>
        simp only [memorySafeAt] at hms
        rcases hms with ⟨hua, hub, _, _⟩
        simp only [Usable] at hua hub
        rcases hua with ⟨hheldA, cellA, hcellA, hliveA, hgenA⟩
        rcases hub with ⟨hheldB, cellB, hcellB, hliveB, hgenB⟩
        exact ⟨⟨hheldA, cellA, hcellA, hliveA, hgenA⟩, ⟨hheldB, cellB, hcellB, hliveB, hgenB⟩⟩
    | wrap c key dest =>
        simp only [memorySafeAt] at hms
        rcases hms with ⟨_, _, _, _, _, _, dcap, husd, hlocd, hwrd⟩
        simp only [Usable] at husd
        rcases husd with ⟨hheld, cellD, hcellD, hliveD, hgenD⟩
        rw [hlocd] at hcellD
        exact ⟨dcap, hheld, hlocd, hwrd, cellD, hcellD, hliveD, hgenD⟩
    | crypto c key nonce purpose algo dur =>
        cases nonce with
        | none => exact True.intro
        | some n =>
            simp only [memorySafeAt] at hms
            rcases hms with ⟨_, hnonce⟩
            obtain ⟨ncap, husn, hlocn⟩ := hnonce n rfl
            simp only [Usable] at husn
            rcases husn with ⟨hheld, cell, hcell, hlive, hgen⟩
            rw [hlocn] at hcell
            exact ⟨ncap, hheld, hlocn, cell, hcell, hlive, hgen⟩
    | _ => exact True.intro

/-- Race freedom gives the C11 formulation. -/
theorem raceFree_c11 : raceFree_c11Aussage := by
  intro init steps h
  intro i j c1 v1 e1 a1 d1 c2 v2 e2 a2 d2 ha hb hconf hatom
  by_cases hij : StepHb steps i j
  · exact Or.inl hij
  · by_cases hji : StepHb steps j i
    · exact Or.inr hji
    · exfalso
      exact h.1 i j (Or.inl ⟨c1, v1, e1, a1, d1, c2, v2, e2, a2, d2, ha, hb, hconf, hatom.imp id Or.inl, hij, hji⟩)

/-- Two conflicting atomic events are never a race. -/
theorem atomicConflictNotRace : atomicConflictNotRaceAussage := by
  intro es i j a b ha hb hat hbt
  intro hr
  rcases hr with ⟨a', b', ha', hb', _, hatom', _, _⟩
  rw [ha] at ha'
  cases ha'
  rw [hb] at hb'
  cases hb'
  rcases hatom' with hatom' | hatom'
  · rw [hat] at hatom'
    cases hatom'
  · rw [hbt] at hatom'
    cases hatom'

/-- Prefix lists agree on the shorter length. -/
theorem prefix_take_min_eq : prefix_take_min_eqAussage := by
  intro α l₁ l₂ h
  rcases h with h | h
  · rcases h with ⟨t, ht⟩
    have hlen : l₁.length ≤ l₂.length := by
      rw [← ht, List.length_append]
      exact Nat.le_add_right _ _
    rw [Nat.min_eq_left hlen, List.take_length, ← ht, List.take_append_length]
  · rcases h with ⟨t, ht⟩
    have hlen : l₂.length ≤ l₁.length := by
      rw [← ht, List.length_append]
      exact Nat.le_add_right _ _
    rw [Nat.min_eq_right hlen, List.take_length, ← ht, List.take_append_length]

/-- Non-interference gives TINI on the shorter output trace. -/
theorem ni_tini : ni_tiniAussage := by
  intro runs h
  intro r₁ r₂ hr1 hr2 hlow
  exact prefix_take_min_eq (h r₁ r₂ hr1 hr2 hlow)

/-- The run-length reading of TINI is not derivable from `NI`. -/
theorem ni_not_runPrefixTini : ni_not_runPrefixTiniAussage := by
  let out1 : Msg := { qid := 0, label := 0, payload := 1 }
  let out2 : Msg := { qid := 1, label := 0, payload := 2 }
  let r₁ : Run := [.send 0 out1 0 false none, .send 0 out2 0 false none]
  let r₂ : Run := [.send 0 out1 0 false none, .clockRead 0 0, .send 0 out2 0 false none]
  let runs : Run → Prop := fun r => r = r₁ ∨ r = r₂
  refine ⟨runs, ?_, ?_⟩
  · intro x y hx hy hlow
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl
      · left; exact ⟨[], rfl⟩
      · left; exact ⟨[], rfl⟩
    · rcases hy with rfl | rfl
      · left; exact ⟨[], rfl⟩
      · left; exact ⟨[], rfl⟩
  · intro hclaim
    have hc := hclaim r₁ r₂ (Or.inl rfl) (Or.inr rfl) (by rfl)
    change [(0, 1), (1, 2)] = [(0, 1)] at hc
    cases hc

/-- Freedom from time-of-check/time-of-use gives no stale effect. -/
theorem toctouFree_noStale : toctouFree_noStaleAussage := by
  intro init steps h
  intro k st hk
  have ht := h k st hk
  cases st with
  | access c via ev auth dur =>
      cases auth with
      | none => simp only [noStaleAt]
      | some a =>
          simp only [toctouFreeAt, NewestAnswer] at ht
          simpa only [noStaleAt, NewestAnswer] using ht.1
  | send c m channel released auth =>
      cases auth with
      | none => simp only [noStaleAt]
      | some a =>
          simp only [toctouFreeAt, NewestAnswer] at ht
          simpa only [noStaleAt, NewestAnswer] using ht.1
  | grant c d cap auth =>
      cases auth with
      | none => simp only [noStaleAt]
      | some a =>
          simp only [toctouFreeAt, NewestAnswer] at ht
          simpa only [noStaleAt, NewestAnswer] using ht.1
  | _ => simp only [noStaleAt]

/-- Leak freedom gives clean context ends. -/
theorem leakFree_clean : leakFree_cleanAussage := by
  intro init steps h
  intro k st hk
  have hl := h k st hk
  cases st with
  | endCtx c =>
      simp only [leakFreeAt] at hl
      simp only [ctxEndsCleanAt]
      intro hcon
      rcases hcon with ⟨cap, hcap, cell, hcell, hgen, hst, hdur, hlive⟩
      exact hl.1 cap hcap cell hcell hgen ⟨hst, hdur⟩ hlive
  | _ => simp only [ctxEndsCleanAt]

end Gabbro.Core.Ref
