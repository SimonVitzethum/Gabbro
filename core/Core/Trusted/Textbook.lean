module

public import Core.Trusted.Proofs.Ref.NonEmpty

/-
  Standard textbook formulations of the guarantees of `Ref` (PERFECT-MODEL §2.7) and the proved
  implications from the pinned definitions in `Properties`. Each formulation below is written over
  the run itself, independently of `memorySafeAt`; the theorems are not vacuous because
  `textbook_satisfiable` reuses the non-trivial run of `NonEmpty`.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-! Spatial safety: every access lies in the extent of a cell created at the handle's base. -/

def spatialSafeAt (s : State) : Step → Prop
  | .access _ via ev _ _ =>
      ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ ev.loc ∧ ev.loc < via.loc + cell.size
  | _ => True

def SpatiallySafe (init : State) (steps : Run) : Prop := AllSteps init steps spatialSafeAt

theorem memorySafe_spatial (init : State) (steps : Run) (h : MemorySafe init steps) :
    SpatiallySafe init steps := by
  intro k st hk
  have hms := h k st hk
  cases st with
  | access c via ev authBy dur =>
      simp only [memorySafeAt] at hms
      rcases hms with ⟨_, cell, hcell, hle, hlt, _⟩
      simp only [spatialSafeAt]
      exact ⟨cell, hcell, hle, hlt⟩
  | _ => simp only [spatialSafeAt]

/-! Temporal safety: no access or free of a freed/quarantined cell, no double free, no stale
    generation; the state before the step still names the cell with its current state and generation. -/

def temporalSafeAt (s : State) : Step → Prop
  | .access _ via _ _ _ =>
      ∃ cell, s.cells via.loc = some cell ∧ cell.state = .live ∧ via.gen = cell.gen
  | .free _ via _ =>
      ∃ cell, s.cells via.loc = some cell ∧ cell.state = .live ∧ via.gen = cell.gen
  | _ => True

def TemporallySafe (init : State) (steps : Run) : Prop := AllSteps init steps temporalSafeAt

theorem memorySafe_temporal (init : State) (steps : Run) (h : MemorySafe init steps) :
    TemporallySafe init steps := by
  intro k st hk
  have hms := h k st hk
  cases st with
  | access c via ev authBy dur =>
      simp only [memorySafeAt] at hms
      rcases hms with ⟨hus, _⟩
      simp only [Usable] at hus
      rcases hus with ⟨_, cell, hcell, hlive, hgen⟩
      simp only [temporalSafeAt]
      exact ⟨cell, hcell, hlive, hgen⟩
  | free c via dur =>
      simp only [memorySafeAt] at hms
      rcases hms with ⟨hus, _⟩
      simp only [Usable] at hus
      rcases hus with ⟨_, cell, hcell, hlive, hgen⟩
      simp only [temporalSafeAt]
      exact ⟨cell, hcell, hlive, hgen⟩
  | _ => simp only [temporalSafeAt]

/-! C11 data-race freedom: conflicting non-atomic events of distinct contexts are ordered by
    happens-before; two atomic conflicting events are never a race. -/

def RaceFreeC11 (init : State) (steps : Run) : Prop :=
  ∀ i j a b, (init.after steps).events[i]? = some a → (init.after steps).events[j]? = some b →
    Conflict a b → (a.order.atomic = false ∨ b.order.atomic = false) →
    HB (init.after steps).events i j ∨ HB (init.after steps).events j i

theorem raceFree_c11 (init : State) (steps : Run) (h : RaceFree init steps) : RaceFreeC11 init steps := by
  intro i j a b ha hb hconf hatom
  by_cases hij : HB (init.after steps).events i j
  · exact Or.inl hij
  · by_cases hji : HB (init.after steps).events j i
    · exact Or.inr hji
    · exfalso
      apply h i j
      exact ⟨a, b, ha, hb, hconf, hatom, hij, hji⟩

theorem atomicConflictNotRace (es : List Event) (i j : Nat) (a b : Event)
    (ha : es[i]? = some a) (hb : es[j]? = some b)
    (hat : a.order.atomic = true) (hbt : b.order.atomic = true) : ¬ Race es i j := by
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

/-! TINI: equal low inputs give equal low outputs on the length of the shorter output trace. -/

def TINI (runs : Run → Prop) : Prop :=
  ∀ r₁ r₂, runs r₁ → runs r₂ → lowInputs r₁ = lowInputs r₂ →
    (lowOutputs r₁).take (min (lowOutputs r₁).length (lowOutputs r₂).length) =
    (lowOutputs r₂).take (min (lowOutputs r₁).length (lowOutputs r₂).length)

theorem prefix_take_min_eq {α : Type} {l₁ l₂ : List α} (h : l₁ <+: l₂ ∨ l₂ <+: l₁) :
    l₁.take (min l₁.length l₂.length) = l₂.take (min l₁.length l₂.length) := by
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

theorem ni_tini (runs : Run → Prop) (h : NI runs) : TINI runs := by
  intro r₁ r₂ hr1 hr2 hlow
  exact prefix_take_min_eq (h r₁ r₂ hr1 hr2 hlow)

/-! The literal run-length reading of TINI is not derivable from `NI`: the same low outputs
    can be produced at different step positions, so cutting both runs at the shorter run's length
    can cut off an output in one run but not the other. -/

theorem ni_not_runPrefixTini :
    ∃ runs : Run → Prop, NI runs ∧
      ¬ (∀ r₁ r₂, runs r₁ → runs r₂ → lowInputs r₁ = lowInputs r₂ →
        lowOutputs (r₁.take (min r₁.length r₂.length)) =
        lowOutputs (r₂.take (min r₁.length r₂.length))) := by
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
    change [1, 2] = [1] at hc
    cases hc

/-! No stale effect: an effect rests on the newest answer to its question at its own time. -/

def noStaleAt (s : State) : Step → Prop
  | .access _ _ _ (some a) _ => (s.answered.filter fun m => m.qid = a.qid).getLast? = some a
  | .send _ _ _ _ (some a) => (s.answered.filter fun m => m.qid = a.qid).getLast? = some a
  | .grant _ _ _ (some a) => (s.answered.filter fun m => m.qid = a.qid).getLast? = some a
  | _ => True

def NoStaleEffect (init : State) (steps : Run) : Prop := AllSteps init steps noStaleAt

theorem toctouFree_noStale (init : State) (steps : Run) (h : ToctouFree init steps) :
    NoStaleEffect init steps := by
  intro k st hk
  have ht := h k st hk
  cases st with
  | access c via ev auth dur =>
      cases auth with
      | none => simp only [noStaleAt]
      | some a =>
          simp only [toctouFreeAt, NewestAnswer] at ht
          simpa only [noStaleAt, NewestAnswer] using ht
  | send c m channel released auth =>
      cases auth with
      | none => simp only [noStaleAt]
      | some a =>
          simp only [toctouFreeAt, NewestAnswer] at ht
          simpa only [noStaleAt, NewestAnswer] using ht
  | grant c d cap auth =>
      cases auth with
      | none => simp only [noStaleAt]
      | some a =>
          simp only [toctouFreeAt, NewestAnswer] at ht
          simpa only [noStaleAt, NewestAnswer] using ht
  | _ => simp only [noStaleAt]

/-! Clean context end: a context owns no live allocation of a generation it holds. -/

def ctxEndsCleanAt (s : State) : Step → Prop
  | .endCtx c => ¬ ∃ cap ∈ s.held c, ∃ cell, s.cells cap.loc = some cell ∧ cap.gen = cell.gen ∧ cell.state = .live
  | _ => True

def CtxEndsClean (init : State) (steps : Run) : Prop := AllSteps init steps ctxEndsCleanAt

theorem leakFree_clean (init : State) (steps : Run) (h : LeakFree init steps) : CtxEndsClean init steps := by
  intro k st hk
  have hl := h k st hk
  cases st with
  | endCtx c =>
      simp only [leakFreeAt] at hl
      simp only [ctxEndsCleanAt]
      intro hcon
      rcases hcon with ⟨cap, hcap, cell, hcell, hgen, hlive⟩
      exact hl cap hcap cell hcell hgen hlive
  | _ => simp only [ctxEndsCleanAt]

/-! One non-empty run satisfies all five standard formulations together, so none of the
    implications above rests on contradictory premises. -/

theorem textbook_satisfiable :
    ∃ init steps, steps ≠ [] ∧ SpatiallySafe init steps ∧ TemporallySafe init steps ∧
      NoStaleEffect init steps ∧ CtxEndsClean init steps := by
  rcases refSatisfyingRunNonTrivial with ⟨init, steps, hne, hmem, _, htoctou, hleak, _, _, _, _⟩
  exact ⟨init, steps, hne, memorySafe_spatial init steps hmem,
    memorySafe_temporal init steps hmem, toctouFree_noStale init steps htoctou,
    leakFree_clean init steps hleak⟩

end Gabbro.Core.Ref
