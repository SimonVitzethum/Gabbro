module

public import Core.Trusted.Properties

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

theorem allSteps_double_of {P : State → Step → Prop} (s : State) (t₁ t₂ : Step)
    (h1 : P s t₁) (h2 : P (s.after [t₁]) t₂) : AllSteps s [t₁, t₂] P := by
  intro k st hk
  cases k with
  | zero =>
      change some t₁ = some st at hk
      cases hk
      exact h1
  | succ k =>
      cases k with
      | zero =>
          change some t₂ = some st at hk
          cases hk
          exact h2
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
  let cap : Cap := { loc := 7, gen := 0, write := true }
  let ev : Event := { ctx := 0, kind := .read, loc := 7, order := .na, value := 0, rf := none, width := 1, ty := 0 }
  let step : Step := .access 0 cap ev none 0
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [memorySafeAt] at h
  rcases h with ⟨hu, _⟩
  simp only [Usable] at hu
  rcases hu with ⟨hheld, _⟩
  change cap ∈ ([] : List Cap) at hheld
  cases hheld

theorem refRaceFreeViolated : ∃ init steps, ¬ RaceFree init steps := by
  let capA : Cap := { loc := 11, gen := 0, write := true }
  let capB : Cap := { loc := 11, gen := 0, write := false }
  let evA : Event := { ctx := 0, kind := .write, loc := 11, order := .na, value := 1, rf := none, width := 1, ty := 0 }
  let evB : Event := { ctx := 1, kind := .read, loc := 11, order := .na, value := 0, rf := none, width := 1, ty := 0 }
  let stepA : Step := .access 0 capA evA none 0
  let stepB : Step := .access 1 capB evB none 0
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
  let cap : Cap := { loc := 7, gen := 0, write := true }
  let ev : Event := { ctx := 0, kind := .read, loc := 7, order := .na, value := 0, rf := none, width := 1, ty := 0 }
  let step : Step := .access 0 cap ev (some msgOld) 0
  let init : State := { State.empty (fun _ => 0) with answered := [msgOld, msgNew] }
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [toctouFreeAt, NewestAnswer] at h
  replace h := h.1
  change some msgNew = some msgOld at h
  have hne : msgNew ≠ msgOld := by
    intro heq
    have hp := congrArg Msg.payload heq
    change 11 = 10 at hp
    cases hp
  injection h with heq
  exact hne heq

theorem refLeakFreeViolated : ∃ init steps, ¬ LeakFree init steps := by
  let allocStep : Step := .alloc 0 7 1 0 .data 0 0 (fun off => if off < 1 then some (0, 1) else none) false
  let endStep : Step := .endCtx 0
  let cap : Cap := { loc := 7, gen := 0, write := true }
  let cell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live,
      layout := fun off => if off < 1 then some (0, 1) else none, exec := false }
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [allocStep, endStep], ?_⟩
  intro h
  have h1 := h 1 endStep rfl
  simp only [leakFreeAt] at h1
  have hcap : cap ∈ (init.after [allocStep]).held 0 := by
    change cap ∈ [cap]
    simp only [List.mem_cons]
    left
    trivial
  have hne := h1 cap hcap cell rfl (by rfl)
  exact hne rfl

theorem refNoDownFlowViolated : ∃ init steps, ¬ NoDownFlow init steps := by
  let step : Step := .send 0 { qid := 0, label := 1, payload := 5 } 0 false none
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [noDownFlowAt] at h
  rcases h with h | h <;> cases h

theorem refCryptoHygienicViolated : ∃ init steps, ¬ CryptoHygienic init steps := by
  let allocStep : Step := .alloc 0 7 1 1 .key 0 0 (fun off => if off < 1 then some (0, 1) else none) false
  let cap : Cap := { loc := 7, gen := 0, write := true }
  let ev : Event := { ctx := 0, kind := .read, loc := 7, order := .na, value := 0, rf := none, width := 1, ty := 0 }
  let accessStep : Step := .access 0 cap ev none 0
  let init : State := State.empty (fun _ => 0)
  let cellVal : Cell :=
    { size := 1, owner := 0, gen := 0, label := 1, kind := .key, purpose := 0, state := .live,
      layout := fun off => if off < 1 then some (0, 1) else none, exec := false }
  refine ⟨init, [allocStep, accessStep], ?_⟩
  intro h
  have h1 := h 1 accessStep rfl
  simp only [cryptoHygienicAt] at h1
  have hc := h1 cellVal rfl
  exact hc rfl

theorem refErasureViolated : ∃ init steps, ¬ Erasure init steps := by
  let secretCell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 1, kind := .data, purpose := 0, state := .live,
      layout := fun _ => none, exec := false }
  let init : State :=
    { State.empty (fun _ => 0) with
      cells := fun l => if l = 7 then some secretCell else none,
      written := [7] }
  let step : Step := .switchDomain 0 1
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [erasureAt, SecretsErased] at h
  exact h 7 secretCell rfl rfl (by decide) 7 (Nat.le_refl 7) (by decide) (List.mem_singleton_self 7)

theorem refConfinementViolated : ∃ init steps, ¬ Confinement init steps := by
  let cap : Cap := { loc := 7, gen := 0, write := true }
  let step : Step := .grant 0 1 cap none
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [confinementAt, Usable] at h
  rcases h with ⟨hheld, _⟩
  change cap ∈ ([] : List Cap) at hheld
  cases hheld

theorem refTimeIsolationViolated : ∃ iso runs, ¬ TimeIsolation iso runs := by
  let iso : Domain → Prop := fun _ => True
  let ra : Run := [.clockRead 0 5]
  let rb : Run := [.clockRead 0 7]
  let runs : State × Run → Prop := fun p => p.2 = ra ∨ p.2 = rb
  let init : State := State.empty (fun _ => 0)
  refine ⟨iso, runs, ?_⟩
  intro hTI
  have hdur : durOf 0 init ra = durOf 0 init rb := by rfl
  have hobs := hTI (init, ra) (init, rb) (Or.inl rfl) (Or.inr rfl) 0 trivial hdur
  change [5] = [7] at hobs
  injection hobs with hhead
  cases hhead

theorem refBudgetsMetViolated : ∃ budget init steps, ¬ BudgetsMet budget init steps := by
  let budget : Domain → Option Nat := fun _ => some 0
  let step : Step := .alloc 0 7 1 0 .data 0 1 (fun off => if off < 1 then some (0, 1) else none) false
  let init : State := State.empty (fun _ => 0)
  refine ⟨budget, init, [step], ?_⟩
  intro hB
  have hb := hB 0 0 rfl 0 1 (Nat.zero_le 1) (fun m _ h2 hm => by
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [step, List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at hm)
  change 1 - 0 ≤ 0 at hb
  omega

theorem refNIViolated : ∃ runs, ¬ NI runs := by
  let msg1 : Msg := { qid := 0, label := 0, payload := 1 }
  let msg2 : Msg := { qid := 0, label := 0, payload := 2 }
  let r₁ : Run := [.send 0 msg1 0 false none]
  let r₂ : Run := [.send 0 msg2 0 false none]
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

/-- Declarations that ask for nothing: no budget, no memory limit, every clause and the recovery invariant
    true, no outside party. -/
def trivialDecl : Decl :=
  { constDuration := some 7, budget := fun _ => none, memLimit := fun _ => none, holdLimit := fun _ => none,
    recover := fun _ => true, outside := fun _ => false, clearance := fun _ => 0,
    release := fun _ _ => false,
    level := fun _ => 0, deterministic := false,
    random := fun _ => [], ends := [], terminates := fun _ => false, expected := fun _ => none,
    privacy := fun _ => none, guess := fun _ => none, protocol := fun _ => none, share := fun _ => none, session := fun _ => none, reach := fun _ => none, faults := none }

theorem boundsMet_trivial {init : State} {run : Run} : BoundsMet trivialDecl init run := by
  intro k st _
  refine ⟨fun d lim hlim => ?_, fun l lim c rank hlim => ?_⟩
  · cases hlim
  · cases hlim

/-- A read of the acting context that names no write and returns the current word is faithful. -/
theorem faithfulAt_access_read {s : State} {c : Ctx} {cap : Cap} {ev : Event} {a : Option Msg} {d : Nat}
    (hc : ev.ctx = c) (hrf : ev.rf = none) (hv : ev.value = s.word ev.loc) :
    faithfulAt s (.access c cap ev a d) := by
  simp only [faithfulAt]
  refine ⟨hc, fun i h => ?_, fun _ _ => hv⟩
  rw [hrf] at h
  cases h

/-- A write of the acting context that names no write is faithful. -/
theorem faithfulAt_access_write {s : State} {c : Ctx} {cap : Cap} {ev : Event} {a : Option Msg} {d : Nat}
    (hc : ev.ctx = c) (hrf : ev.rf = none) (hk : ev.kind = .write) :
    faithfulAt s (.access c cap ev a d) := by
  simp only [faithfulAt]
  refine ⟨hc, fun i h => ?_, fun _ h => ?_⟩
  · rw [hrf] at h
    cases h
  · rw [hk] at h
    cases h

/-- An access that stores data of label zero lets no data flow down. -/
theorem noDownFlowAt_access {s : State} {c : Ctx} {cap : Cap} {ev : Event} {a : Option Msg} {d : Nat}
    (h : ev.label = 0) : noDownFlowAt s (.access c cap ev a d) := by
  intro _
  rw [h]
  exact Nat.zero_and _

theorem refClausesHoldViolated : ∃ init steps, ¬ ClausesHold init steps := by
  let step : Step := .clause 0 false
  refine ⟨State.empty (fun _ => 0), [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  cases h

theorem refBoundsMetViolated : ∃ decl init steps, ¬ BoundsMet decl init steps := by
  let decl : Decl := { trivialDecl with memLimit := fun _ => some 0 }
  let step : Step := .alloc 0 1 1 0 .data 0 0 (fun _ => none) false
  refine ⟨decl, State.empty (fun _ => 0), [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  have hw := h.1 0 0 rfl [1] (List.pairwise_singleton _ 1) (by
    intro b hb
    rw [List.mem_singleton] at hb
    subst hb
    exact ⟨List.mem_cons_self .., _, rfl, rfl, rfl⟩)
  have h1 : ((Step.apply (State.empty fun _ => 0) step).cells 1).elim 0 Cell.size = 1 := rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1] at hw
  omega

theorem refFaithfulViolated : ∃ init steps, ¬ Faithful init steps := by
  let ev : Event := { ctx := 1, kind := .read, loc := 7, order := .na, value := 0, rf := none, width := 1, ty := 0 }
  let step : Step := .access 0 { loc := 7, gen := 0, write := true } ev none 0
  refine ⟨State.empty (fun _ => 0), [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  have h1 : (1 : Nat) = 0 := h.1
  cases h1

theorem refSatisfyingRunNonTrivial :
    ∃ decl init steps, steps ≠ [] ∧
      MemorySafe init steps ∧ RaceFree init steps ∧ ToctouFree init steps ∧
      LeakFree init steps ∧ NoDownFlow init steps ∧ CryptoHygienic init steps ∧
      Erasure init steps ∧ Confinement init steps ∧ ClausesHold init steps ∧ BoundsMet decl init steps ∧
      Faithful init steps := by
  let cap : Cap := { loc := 1, gen := 0, write := true }
  let ev : Event := { ctx := 0, kind := .write, loc := 1, order := .na, value := 5, rf := none, width := 1, ty := 0 }
  let allocStep : Step := .alloc 0 1 1 0 .data 0 0 (fun off => if off < 1 then some (0, 1) else none) false
  let accessStep : Step := .access 0 cap ev none 0
  let init : State := State.empty (fun _ => 0)
  let steps : Run := [allocStep, accessStep]
  let dataCell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live,
      layout := fun off => if off < 1 then some (0, 1) else none, exec := false }
  refine ⟨trivialDecl, init, steps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    change [allocStep, accessStep] = [] at h
    cases h
  · apply allSteps_double_of
    · refine ⟨?_, ?_, ?_⟩
      · intro b cell hmem hlive
        change none = some cell at hmem
        cases hmem
      · intro cell hmem
        change none = some cell at hmem
        cases hmem
      · intro off ty w hl
        simp only at hl
        by_cases hoff : off < 1
        · simp only [hoff, ite_true] at hl
          injection hl with hp
          cases hp
          omega
        · simp only [hoff, Nat.lt_irrefl, ite_false] at hl
          cases hl
    · constructor
      · constructor
        · change cap ∈ [cap]
          simp only [List.mem_cons]
          left
          trivial
        · exact ⟨dataCell, rfl, rfl, rfl⟩
      · refine ⟨dataCell, rfl, by decide, by decide, ?_, ?_, ?_⟩
        · intro hwrite
          rfl
        · rfl
        · intro hwrite
          rfl
  · have hes : (init.after steps).events = [ev] := by rfl
    intro i j hRace
    rcases hRace with ⟨a, b, ha, hb, hconf, hatom, hnot1, hnot2⟩
    rw [hes] at ha hb
    cases i with
    | zero =>
        cases j with
        | zero =>
            change some ev = some a at ha
            change some ev = some b at hb
            cases ha
            cases hb
            simp only [Conflict] at hconf
            rcases hconf with ⟨_, hctx, _⟩
            exact hctx rfl
        | succ j =>
            change none = some b at hb
            cases hb
    | succ i =>
        change none = some a at ha
        cases ha
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · apply allSteps_double_of
    · trivial
    · intro cell hc
      change some dataCell = some cell at hc
      cases hc
      decide
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial trivial
  · exact boundsMet_trivial
  · refine allSteps_double_of init allocStep accessStep trivial ⟨rfl, ?_, ?_⟩
    · intro i hi
      cases hi
    · intro _ hk
      cases hk

theorem refNonEmpty : RefNonEmptyStatement := by
  refine ⟨refMemorySafeViolated, refRaceFreeViolated, refToctouFreeViolated,
    refLeakFreeViolated, refNoDownFlowViolated, refCryptoHygienicViolated,
    refErasureViolated, refConfinementViolated, refTimeIsolationViolated,
    refBudgetsMetViolated, refNIViolated, refClausesHoldViolated, refBoundsMetViolated,
    refFaithfulViolated, refSatisfyingRunNonTrivial⟩

/-- A list of at most one event has no race: a race needs two events of different contexts. -/
theorem noRace_of_length_le_one (es : List Event) (h : es.length ≤ 1) (i j : Nat) : ¬ Race es i j := by
  rintro ⟨a, b, ha, hb, ⟨_, hctx, _⟩, _, _, _⟩
  match es, h, i, j, ha, hb with
  | [], _, _, _, ha, _ =>
      simp only [List.getElem?_nil] at ha
      cases ha
  | [_], _, 0, 0, ha, hb =>
      simp only [List.getElem?_cons_zero] at ha hb
      injection ha with ha
      injection hb with hb
      subst ha
      subst hb
      exact hctx rfl
  | [_], _, i + 1, _, ha, _ =>
      simp only [List.getElem?_cons_succ, List.getElem?_nil] at ha
      cases ha
  | [_], _, 0, j + 1, _, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_nil] at hb
      cases hb
  | _ :: _ :: _, h, _, _, _, _ =>
      simp only [List.length_cons] at h
      omega

/-- A run whose final event list holds at most one event is race-free. -/
theorem raceFree_of_length {init : State} {run : Run} (h : (init.after run).events.length ≤ 1) :
    RaceFree init run :=
  fun i j => noRace_of_length_le_one _ h i j

/-- Without a declared budget every run meets its budgets. -/
theorem budgetsMet_none {init : State} {run : Run} : BudgetsMet (fun _ => none) init run := by
  intro _ _ hb
  cases hb

end Gabbro.Core.Ref
