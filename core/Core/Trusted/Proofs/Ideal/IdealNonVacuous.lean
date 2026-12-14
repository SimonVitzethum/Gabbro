module

public import Core.Trusted.Proofs.Ideal.IdealSound

/-
  The ideal run is not degenerate. A machine with one visible step refines it. The race machine shows why
  units are split where needed (`IRun.split`): context 0 shows `a` and then sets `x` silently, context 1
  shows the value of `x`; the run showing `a` followed by the old value is an ideal run only by splitting
  context 0's unit around context 1's unit (`race_split`).
-/

@[expose] public section

namespace Gabbro.Core.IdealRun

/-- One context, one visible step from `0` to `1`. -/
abbrev oneStep : Impl where
  State := Nat
  Label := Unit
  step s l t := s = 0 ∧ l = some () ∧ t = 1
  actor _ _ := some 0
  visible l := l.isSome
  error _ := false

/-- The one-step machine is lawful: its equivalence is equality and it never forces or ends. -/
theorem oneStep_lawful : oneStep.Lawful := by
  refine ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c h hd l u hs ha; cases h; exact hd l u hs ha
  · intro a b l h u hs; cases h; exact ⟨l, u, rfl, hs, rfl, rfl⟩
  · intro l c h; cases h
  · intro l h; cases h
  · intro s l c h; cases h

theorem oneStep_unit : IsUnit oneStep 0 (0 : Nat) [some ()] (1 : Nat) := by
  refine ⟨List.cons_ne_nil _ _, ⟨1, .cons ⟨rfl, rfl, rfl⟩ (Or.inl ⟨rfl, rfl⟩) (.nil _),
    Nat.le_refl _⟩, ?_⟩
  intro l u hs _
  obtain ⟨h10, _, _⟩ := hs
  cases h10

theorem oneStep_run (E : Nat → Prop) : IRun oneStep E [] (0 : Nat) [some ()] (1 : Nat) := by
  have hr := IRun.cons (.unit oneStep_unit) (fun _ _ => List.not_mem_nil)
    (.nil (M := oneStep) (E := E) (1 : Nat) (fun _ h => absurd h List.not_mem_nil))
  rw [List.append_nil] at hr
  exact hr

theorem oneStep_refines : RefinesIdeal oneStep (0 : Nat) := by
  refine ⟨oneStep_lawful, ?_⟩
  intro ls t hp
  rcases Path.inv hp with ⟨rfl, rfl⟩ | ⟨l, u, ms, rfl, hs, _, rest⟩
  · exact ⟨_, [], .nil _ (fun _ h => absurd h List.not_mem_nil), rfl, .refl _⟩
  · obtain ⟨_, rfl, rfl⟩ := hs
    rcases Path.inv rest with ⟨rfl, rfl⟩ | ⟨l2, u2, ms2, rfl, hs2, _, _⟩
    · exact ⟨_, _, oneStep_run _, rfl, .refl _⟩
    · obtain ⟨h10, _, _⟩ := hs2
      cases h10

/-- The labels of the race machine: `a` by context 0, `b v` by context 1 showing the value `v`. -/
inductive RaceLabel where
  | a
  | b (v : Nat)

/-- Context 0 shows `a` (pc 0 to 1), then silently sets `x := 1` (pc 1 to 2); context 1 shows `x` once. The
    state is `(x, pc0, pc1)`. -/
def raceStep (s : Nat × Nat × Nat) (l : Option RaceLabel) (t : Nat × Nat × Nat) : Prop :=
  (s.2.1 = 0 ∧ l = some .a ∧ t = (s.1, 1, s.2.2)) ∨
  (s.2.1 = 1 ∧ l = none ∧ t = (1, 2, s.2.2)) ∨
  (s.2.2 = 0 ∧ l = some (.b s.1) ∧ t = (s.1, s.2.1, 1))

/-- The context of a step of the race machine. -/
def raceActor : Option RaceLabel → Option Nat
  | some (.b _) => some 1
  | _ => some 0

/-- The race machine. -/
abbrev race : Impl where
  State := Nat × Nat × Nat
  Label := RaceLabel
  step := raceStep
  actor _ l := raceActor l
  visible l := l.isSome
  error _ := false

/-- The race machine is lawful: its equivalence is equality and it never forces or ends. -/
theorem race_lawful : race.Lawful := by
  refine ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c h hd l u hs ha; cases h; exact hd l u hs ha
  · intro a b l h u hs; cases h; exact ⟨l, u, rfl, hs, rfl, rfl⟩
  · intro l c h; cases h
  · intro l h; cases h
  · intro s l c h; cases h

/-- The context of a step of the race machine is 0 or 1; no step belongs to the environment. -/
theorem race_actor (l : Option RaceLabel) : raceActor l = some 0 ∨ raceActor l = some 1 := by
  cases l with
  | none => exact Or.inl rfl
  | some l =>
      cases l with
      | a => exact Or.inl rfl
      | b v => exact Or.inr rfl

/-- A step of a unit of the race machine is a step of its context (the race machine makes no error step). -/
theorem race_pred {s l c}
    (h : race.actor s l = some c ∧ race.error l = false ∨
      race.actor s l = none ∧ (race.error l = true ∨ race.probe l = some c ∨ race.peek l = true ∨
        race.midCan s l c = true)) :
    raceActor l = some c :=
  h.elim (·.1) (fun h => h.2.elim (fun e => Bool.noConfusion e)
    (fun e => e.elim (fun e => by cases e) (fun e => e.elim (fun e => by cases e) (fun e => by cases e))))

/-- A unit of context 0 from its first pc is the step showing `a`, then the silent step. -/
theorem race_unit0 {s : Nat × Nat × Nat} {ls t} (hs : s.2.1 = 0) (h : IsUnit race 0 s ls t) :
    ls = [some .a, none] ∧ t = (1, 2, s.2.2) := by
  obtain ⟨hne, ⟨n, hp0, _⟩, hdone⟩ := h
  have hp := hp0.path
  rcases Path.inv hp with ⟨rfl, _⟩ | ⟨l1, u1, ms1, rfl, h1, hp1, rest⟩
  · exact absurd rfl hne
  · rcases h1 with ⟨_, rfl, rfl⟩ | ⟨h1, _, _⟩ | ⟨_, rfl, _⟩
    · rcases Path.inv rest with ⟨rfl, rfl⟩ | ⟨l2, u2, ms2, rfl, h2, hp2, rest2⟩
      · have hv := hdone none (1, 2, s.2.2) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) rfl
        cases hv
      · rcases h2 with ⟨h2, _, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, _⟩
        · cases h2
        · rcases Path.inv rest2 with ⟨rfl, rfl⟩ | ⟨l3, u3, ms3, rfl, h3, hp3, _⟩
          · exact ⟨rfl, rfl⟩
          · rcases h3 with ⟨h3, _, _⟩ | ⟨h3, _, _⟩ | ⟨_, rfl, _⟩
            · cases h3
            · cases h3
            · cases race_pred hp3
        · cases race_pred hp2
    · rw [hs] at h1
      cases h1
    · cases race_pred hp1

/-- A unit of context 1 is the single step showing `x`. -/
theorem race_unit1 {s : Nat × Nat × Nat} {ls t} (h : IsUnit race 1 s ls t) :
    ls = [some (.b s.1)] ∧ t = (s.1, s.2.1, 1) := by
  obtain ⟨hne, ⟨n, hp0, _⟩, _⟩ := h
  have hp := hp0.path
  rcases Path.inv hp with ⟨rfl, _⟩ | ⟨l1, u1, ms1, rfl, h1, hp1, rest⟩
  · exact absurd rfl hne
  · rcases h1 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, rfl⟩
    · cases race_pred hp1
    · cases race_pred hp1
    · rcases Path.inv rest with ⟨rfl, rfl⟩ | ⟨l2, u2, ms2, rfl, h2, hp2, _⟩
      · exact ⟨rfl, rfl⟩
      · rcases h2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨h2, _, _⟩
        · cases race_pred hp2
        · cases race_pred hp2
        · cases h2

/-- The context of a unit of the race machine is 0 or 1. -/
theorem race_unit_ctx {c s ls t} (h : IsUnit race c s ls t) : c = 0 ∨ c = 1 := by
  obtain ⟨hne, ⟨n, hp0, _⟩, _⟩ := h
  have hp := hp0.path
  rcases Path.inv hp with ⟨rfl, _⟩ | ⟨l1, u1, ms1, rfl, _, hp1, _⟩
  · exact absurd rfl hne
  · have ha : raceActor l1 = some c := race_pred hp1
    rcases race_actor l1 with h | h
    · exact Or.inl (Option.some.inj (ha.symm.trans h))
    · exact Or.inr (Option.some.inj (ha.symm.trans h))

/-- The race machine has no step of the environment. -/
theorem race_no_env {s l} (ha : race.actor s l = none) : False := by
  have ha' : raceActor l = none := ha
  rcases race_actor l with h | h <;> rw [h] at ha' <;> cases ha'

/-- An ideal step of the race machine from a state where context 0 is at its first pc shows `a` and sets
    `x`, or shows `x`. -/
theorem race_istep {s : Nat × Nat × Nat} {k o u} (hs : s.2.1 = 0) (h : IStep race k s o u) :
    (o = [some .a] ∧ u = (1, 2, s.2.2)) ∨ (o = [some (.b s.1)] ∧ u = (s.1, s.2.1, 1)) := by
  rcases IStep.inv h with ⟨c, ls, _, rfl, hu⟩ | ⟨l, _, _, _, ha⟩
  · rcases race_unit_ctx hu with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := race_unit0 hs hu
      exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := race_unit1 hu
      exact Or.inr ⟨rfl, rfl⟩
  · exact (race_no_env ha).elim

/-- An ideal step of the race machine once context 0 is done shows `x`, now 1. -/
theorem race_istep_done {k o u} (h : IStep race k ((1, 2, 0) : Nat × Nat × Nat) o u) : o = [some (.b 1)] := by
  rcases IStep.inv h with ⟨c, ls, _, rfl, hu⟩ | ⟨l, _, _, _, ha⟩
  · rcases race_unit_ctx hu with rfl | rfl
    · obtain ⟨hne, ⟨n, hp0, _⟩, _⟩ := hu
      have hp := hp0.path
      rcases Path.inv hp with ⟨rfl, _⟩ | ⟨l1, u1, ms1, rfl, h1, hp1, _⟩
      · exact absurd rfl hne
      · rcases h1 with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, rfl, _⟩
        · cases h1
        · cases h1
        · cases race_pred hp1
    · obtain ⟨rfl, _⟩ := race_unit1 hu
      rfl
  · exact (race_no_env ha).elim

/-- No step of the race machine forces a context out or ends every context. -/
theorem race_noRelease : ∀ a l b, race.step a l b → race.forces l = none ∧ race.endsAll l = false :=
  fun _ _ _ _ => ⟨rfl, rfl⟩

/-- The stale run of the race machine is an ideal run by splitting context `0`'s unit `[a, silent]` around
    context `1`'s unit showing the old value: the beginning segment is `[a]`, the middle is context `1`'s
    unit while context `0` is suspended, the completing segment is the silent step. -/
theorem race_split : IRun race (fun c => ¬ Done race c ((1, 2, 1) : Nat × Nat × Nat)) []
    ((0, 0, 0) : Nat × Nat × Nat) [some .a, some (.b 0)] ((1, 2, 1) : Nat × Nat × Nat) := by
  have hunit1 : IsUnit race 1 ((0, 1, 0) : Nat × Nat × Nat) [some (.b 0)] ((0, 1, 1) : Nat × Nat × Nat) := by
    refine ⟨List.cons_ne_nil _ _, ⟨1, ?_, Nat.le_refl _⟩, ?_⟩
    · exact .cons (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩) (.nil _)
    · intro l u hs hactor
      rcases hs with ⟨h1, _, _⟩ | ⟨h1, rfl, _⟩ | ⟨h1, _, _⟩
      · cases h1
      · change (some 0 : Option Nat) = some 1 at hactor
        cases hactor
      · cases h1
  have hseg1 : UnitPath race 0 (fun s l => race.actor s l = some 0 ∧ race.error l = false ∨
      race.actor s l = none ∧ (race.error l = true ∨ race.probe l = some 0 ∨ race.peek l = true ∨
        race.midCan s l 0 = true)) ((0, 0, 0) : Nat × Nat × Nat) [some .a] ((0, 1, 0) : Nat × Nat × Nat) 1 :=
    .cons (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (.nil _)
  have hseg2 : UnitPath race 0 (fun s l => race.actor s l = some 0 ∧ race.error l = false ∨
      race.actor s l = none ∧ (race.error l = true ∨ race.probe l = some 0 ∨ race.peek l = true ∨
        race.midCan s l 0 = true)) ((0, 1, 1) : Nat × Nat × Nat) [none] ((1, 2, 1) : Nat × Nat × Nat) 0 :=
    .cons (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩) (.nil _)
  have hmid : IRun race (fun _ => True) [0] ((0, 1, 0) : Nat × Nat × Nat) [some (.b 0)]
      ((0, 1, 1) : Nat × Nat × Nat) :=
    IRun.cons (.unit hunit1) (fun c hc hmem => by
      simp only [List.mem_singleton] at hmem
      subst hmem
      change (some 1 : Option Nat) = some 0 at hc
      cases hc) (.nil _ fun _ _ => True.intro)
  have hdone0 : Done race 0 ((1, 2, 1) : Nat × Nat × Nat) := by
    intro l u hs _
    rcases hs with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> cases h1
  exact IRun.split hseg1 (List.cons_ne_nil _ _) List.not_mem_nil hmid rfl hseg2
    (List.cons_ne_nil _ _) (Nat.le_refl 1) hdone0
    (.nil _ fun c hc => absurd hc List.not_mem_nil)


end Gabbro.Core.IdealRun
