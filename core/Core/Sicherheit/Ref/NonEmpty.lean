module

public import Core.Sicherheit.Ref.Properties

@[expose] public section

namespace Gabbro.Core.Ref

theorem notAllSteps_of_notAt {P : State → Step → Prop} (s : State) (t : Step)
    (hnot : ¬ P s t) : ¬ AllSteps s [t] P := by
  intro h
  exact hnot (h 0 t rfl)

theorem allSteps_singleton_of {P : State → Step → Prop} (s : State) (t : Step)
    (hPt : P s t) : AllSteps s [t] P := by
  intro k st hk
  cases k with
  | zero =>
      change some t = some st at hk
      cases hk
      exact hPt
  | succ k =>
      change none = some st at hk
      cases hk

theorem noHB_into_one (es : List Event) (r : Event)
    (h1 : es[1]? = some r) (hrf : r.rf = none)
    (hctx : ∀ a, es[0]? = some a → a.ctx ≠ r.ctx) :
    ∀ {i}, HB es i 1 → False := by
  intro i h
  refine HB.rec (motive := fun i j _ => j = 1 → False) ?_ ?_ ?_ h rfl
  · intro i j hp hj
    subst j
    rcases hp with ⟨hlt, a, b, ha, hb, hctxeq⟩
    have hbe : b = r := by
      rw [h1] at hb
      cases hb
      rfl
    have hi0 : i = 0 := Nat.lt_one_iff.mp hlt
    subst i
    have hctxeq' : a.ctx = r.ctx := by
      rw [hbe] at hctxeq
      exact hctxeq
    exact hctx a ha hctxeq'
  · intro i j hs hj
    subst j
    rcases hs with ⟨w, r', hw, hr', hrf', hwrt, hrel, hacq⟩
    have hre : r' = r := by
      rw [h1] at hr'
      cases hr'
      rfl
    rw [hre, hrf] at hrf'
    cases hrf'
  · intro i j k h1k ih1k h2k ih2k hk
    exact ih2k hk

theorem noHB_into_zero (es : List Event) (a : Event)
    (h0 : es[0]? = some a) (hrf : a.rf = none) :
    ∀ {i}, HB es i 0 → False := by
  intro i h
  refine HB.rec (motive := fun i j _ => j = 0 → False) ?_ ?_ ?_ h rfl
  · intro i j hp hj
    subst j
    rcases hp with ⟨hlt, _, _, _, _, _⟩
    exact Nat.not_lt_zero i hlt
  · intro i j hs hj
    subst j
    rcases hs with ⟨w, r, hw, hr, hrf', hwrt, hrel, hacq⟩
    have hre : r = a := by
      rw [h0] at hr
      cases hr
      rfl
    rw [hre, hrf] at hrf'
    cases hrf'
  · intro i j k h1k ih1k h2k ih2k hk
    exact ih2k hk

theorem refMemorySafeViolated : ∃ init steps, ¬ MemorySafe init steps := by
  let ev : Event := { ctx := 0, kind := .read, loc := 7, order := .na, value := 0, rf := none }
  let step : Step := .access 0 ev 0 none 0
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  rcases h with ⟨cell, hmem, _⟩
  change none = some cell at hmem
  cases hmem

theorem refRaceFreeViolated : ∃ init steps, ¬ RaceFree init steps := by
  let evA : Event := { ctx := 0, kind := .write, loc := 11, order := .na, value := 1, rf := none }
  let evB : Event := { ctx := 1, kind := .read, loc := 11, order := .na, value := 0, rf := none }
  let stepA : Step := .access 0 evA 0 none 0
  let stepB : Step := .access 1 evB 0 none 0
  let init : State := State.empty (fun _ => 0)
  let steps : Run := [stepA, stepB]
  refine ⟨init, steps, ?_⟩
  have hes : (init.after steps).events = [evA, evB] := by rfl
  intro hRF
  have hRace := hRF 0 1
  apply hRace
  refine ⟨evA, evB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hes]
    rfl
  · rw [hes]
    rfl
  · simp only [Conflict]
    constructor
    · rfl
    · constructor
      · decide
      · left
        rfl
  · left
    rfl
  · rw [hes]
    refine noHB_into_one [evA, evB] evB rfl rfl ?_
    intro a ha
    change some evA = some a at ha
    cases ha
    decide
  · rw [hes]
    exact noHB_into_zero [evA, evB] evA rfl rfl

theorem refToctouFreeViolated : ∃ init steps, ¬ ToctouFree init steps := by
  let msgOld : Msg := { qid := 3, label := 0, payload := 10 }
  let msgNew : Msg := { qid := 3, label := 0, payload := 11 }
  let ev : Event := { ctx := 0, kind := .read, loc := 7, order := .na, value := 0, rf := none }
  let step : Step := .access 0 ev 0 (some msgOld) 0
  let init : State := { State.empty (fun _ => 0) with answered := [msgOld, msgNew] }
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [toctouFreeAt] at h
  change some msgNew = some msgOld at h
  have hne : msgNew ≠ msgOld := by
    intro heq
    have hp := congrArg Msg.payload heq
    change 11 = 10 at hp
    cases hp
  injection h with heq
  exact hne heq

theorem refLeakFreeViolated : ∃ init steps, ¬ LeakFree init steps := by
  let step : Step := .send 0 { qid := 0, label := 1, payload := 5 } 0 false
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [leakFreeAt] at h
  rcases h with h | h <;> cases h

theorem refCryptoHygienicViolated : ∃ init steps, ¬ CryptoHygienic init steps := by
  let allocStep : Step := .alloc 0 7 1 .key 0
  let ev : Event := { ctx := 0, kind := .read, loc := 7, order := .na, value := 0, rf := none }
  let accessStep : Step := .access 0 ev 0 none 0
  let init : State := State.empty (fun _ => 0)
  let cellVal : Cell := { value := 0, owner := 0, gen := 0, label := 1, kind := .key, live := true }
  refine ⟨init, [allocStep, accessStep], ?_⟩
  intro h
  have h1 := h 1 accessStep rfl
  simp only [cryptoHygienicAt] at h1
  have hmem : (init.after [allocStep]).mem 7 = some cellVal := by rfl
  have hc := h1 cellVal hmem
  exact hc rfl

theorem refErasureViolated : ∃ init steps, ¬ Erasure init steps := by
  let allocStep : Step := .alloc 0 7 1 .data 0
  let writeEv : Event := { ctx := 0, kind := .write, loc := 7, order := .na, value := 5, rf := none }
  let writeStep : Step := .access 0 writeEv 0 none 0
  let freeStep : Step := .free 0 7 0
  let init : State := State.empty (fun _ => 0)
  let cellVal : Cell := { value := 5, owner := 0, gen := 0, label := 1, kind := .data, live := true }
  refine ⟨init, [allocStep, writeStep, freeStep], ?_⟩
  intro h
  have h2 := h 2 freeStep rfl
  simp only [erasureAt] at h2
  have hmem : (init.after [allocStep, writeStep]).mem 7 = some cellVal := by rfl
  have hc := h2 cellVal hmem
  rcases hc with hc | hc <;> cases hc

theorem refConfinementViolated : ∃ init steps, ¬ Confinement init steps := by
  let cap : Cap := { loc := 7, gen := 0, write := true }
  let step : Step := .grant 0 1 cap
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [confinementAt] at h
  change cap ∈ ([] : List Cap) at h
  cases h

theorem refTimeIsolationViolated : ∃ iso init steps, ¬ TimeIsolation iso init steps := by
  let iso : Domain → Domain → Prop := fun _ _ => True
  let step : Step := .clockRead 0 5
  let init : State := State.empty (fun _ => 0)
  refine ⟨iso, init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [timeIsolationAt] at h
  have hEq := h ⟨0, trivial⟩
  cases hEq

theorem refBudgetsMetViolated : ∃ budget init steps, ¬ BudgetsMet budget init steps := by
  let budget : Domain → Option Nat := fun _ => some 0
  let step : Step := .alloc 0 7 0 .data 1
  let init : State := State.empty (fun _ => 0)
  refine ⟨budget, init, [step], ?_⟩
  intro hB
  have hb := hB 1 0 0 rfl
  change 1 ≤ 0 at hb
  cases hb

theorem refNIViolated : ∃ runs, ¬ NI runs := by
  let msg1 : Msg := { qid := 0, label := 0, payload := 1 }
  let msg2 : Msg := { qid := 0, label := 0, payload := 2 }
  let r₁ : Run := [.send 0 msg1 0 false]
  let r₂ : Run := [.send 0 msg2 0 false]
  let runs : Run → Prop := fun r => r = r₁ ∨ r = r₂
  refine ⟨runs, ?_⟩
  intro hNI
  have h := hNI r₁ r₂ (Or.inl rfl) (Or.inr rfl) ?_
  · rcases h with h | h
    · rcases h with ⟨w, hw⟩
      change [1] ++ w = [2] at hw
      cases hw
    · rcases h with ⟨w, hw⟩
      change [2] ++ w = [1] at hw
      cases hw
  · rfl

theorem refSatisfyingRunNonTrivial :
    ∃ init steps, steps ≠ [] ∧
      MemorySafe init steps ∧ RaceFree init steps ∧ ToctouFree init steps ∧
      LeakFree init steps ∧ CryptoHygienic init steps ∧ Erasure init steps ∧
      Confinement init steps := by
  let step : Step := .alloc 0 7 0 .data 0
  let init : State := State.empty (fun _ => 0)
  let steps : Run := [step]
  refine ⟨init, steps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    change [step] = [] at h
    cases h
  · exact allSteps_singleton_of init step trivial
  · intro i j hRace
    rcases hRace with ⟨a, b, ha, hb, hconf, hatom, hnot1, hnot2⟩
    change none = some a at ha
    cases ha
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial

theorem refNonEmpty : RefNonEmptyStatement := by
  refine ⟨refMemorySafeViolated, refRaceFreeViolated, refToctouFreeViolated,
    refLeakFreeViolated, refCryptoHygienicViolated, refErasureViolated,
    refConfinementViolated, refTimeIsolationViolated, refBudgetsMetViolated,
    refNIViolated, ?_⟩
  rcases refSatisfyingRunNonTrivial with
    ⟨init, steps, hne, hmem, hrace, htoctou, hleak, hcrypto, herasure, hconf⟩
  exact ⟨init, steps, hmem, hrace, htoctou, hleak, hcrypto, herasure, hconf⟩

end Gabbro.Core.Ref
