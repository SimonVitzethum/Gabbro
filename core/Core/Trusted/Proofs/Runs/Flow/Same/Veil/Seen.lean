module

public import Core.Trusted.Proofs.Runs.Flow.Same.Veil.Orders
public import Core.Trusted.Proofs.Runs.Flow.Same.SecretFree

/-
  Executions that differ in payloads above an observer alone show the observer the same: observations, inputs, times,
  shared timing cells, noise and the requests to the provider.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A list read off a range by a function that agrees on it. -/
theorem filterMap_range {β : Type} {f g : Nat → Option β} (n : Nat) (h : ∀ i, f i = g i) :
    (List.range n).filterMap f = (List.range n).filterMap g := by
  rw [show f = g from funext h]

/-- What does not look at a message is the same of both events. -/
theorem BesideAt.map {β : Type} {chan : Nat → Nat} {ℓ : Nat} {E E' : Nat → Option Ev} (h : BesideAt chan ℓ E E')
    (f : Option Ev → β) (hs : ∀ c m m' ch rel a, f (some (.send c m' ch rel a)) = f (some (.send c m ch rel a)))
    (hr : ∀ c m m', f (some (.recv c m')) = f (some (.recv c m))) (i : Nat) : f (E' i) = f (E i) := by
  rcases h.cases i with h1 | ⟨_, _, _, _, _, _, h1, h2, -⟩ | ⟨_, _, _, h1, h2, -⟩
  · rw [h1]
  · rw [h1, h2]; exact hs ..
  · rw [h1, h2]; exact hr ..

namespace Execution.Beside

variable {chan : Nat → Nat} {ℓ : Nat} {x y : Execution} (h : x.Beside chan ℓ y)
include h

theorem tickOf (i : Nat) : (y.event i).bind Ev.tickOf = (x.event i).bind Ev.tickOf :=
  h.event.map (·.bind Ev.tickOf) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) i

theorem setsCell (i : Nat) : (y.event i).bind Ev.setsCell = (x.event i).bind Ev.setsCell :=
  h.event.map (·.bind Ev.setsCell) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) i

theorem timelineBefore (j : Nat) : y.timelineBefore j = x.timelineBefore j :=
  filterMap_range j fun i => h.event.map (fun o => match o with
    | some (.clockJump c d) => some (c, d)
    | ev => ev.bind Ev.tickOf) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) i

theorem uarchAt (j cell : Nat) : y.uarchAt j cell = x.uarchAt j cell := by
  unfold Execution.uarchAt
  simp only [h.setsCell, h.ua0]

theorem hasTick (i : Nat) : (y.event i).map Ev.hasTick = (x.event i).map Ev.hasTick :=
  h.event.map (·.map Ev.hasTick) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) i

theorem ctx (i : Nat) : (y.event i).map Ev.ctx = (x.event i).map Ev.ctx :=
  h.event.map (·.map Ev.ctx) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) i

theorem durAt (i : Nat) : y.durAt i = x.durAt i :=
  h.event.map (·.elim 0 Ev.duration) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) i

open Classical in
theorem domainAtDet (c i : Nat) : y.domainAtDet c i = x.domainAtDet c i := by
  unfold Execution.domainAtDet
  have h1 : ∀ s, (match y.event s with
      | some (.switchDomain c' d shp) =>
        if c' == c && decide (y.po s i) && decide (¬ y.CrashBetween s i) then some (s, d) else none
      | _ => none) = match x.event s with
      | some (.switchDomain c' d shp) =>
        if c' == c && decide (x.po s i) && decide (¬ x.CrashBetween s i) then some (s, d) else none
      | _ => none := by
    intro s
    rw [h.po, show y.CrashBetween = x.CrashBetween from funext₂ fun a b => propext (h.crashBetween a b)]
    exact h.event.map (fun o => match o with
      | some (.switchDomain c' d shp) =>
        if c' == c && decide (x.po s i) && decide (¬ x.CrashBetween s i) then some (s, d) else none
      | _ => none) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) s
  have h2 : ∀ s, (match y.event s with
      | some (.spawn c0 c' d) => if c' == c && decide (Hb y s i) then some (s, d) else none
      | _ => none) = match x.event s with
      | some (.spawn c0 c' d) => if c' == c && decide (Hb x s i) then some (s, d) else none
      | _ => none := by
    intro s
    rw [show Hb y = Hb x from funext₂ fun a b => propext (h.hb a b)]
    exact h.event.map (fun o => match o with
      | some (.spawn c0 c' d) => if c' == c && decide (Hb x s i) then some (s, d) else none
      | _ => none) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) s
  rw [h.domain0]
  exact congrArg₂ (fun (a b : List (Nat × Nat)) => match a.getLast? with
    | some (_, d) => d
    | none => match b.getLast? with
      | some (_, d) => d
      | none => x.domain0 c) (filterMap_range i h1) (filterMap_range i h2)

theorem readableCell (outside conf : Ctx → Bool) (cl : Ctx → Nat) (m b g : Nat) :
    y.ReadableCell outside conf cl m b g ↔ x.ReadableCell outside conf cl m b g := by
  unfold Execution.ReadableCell
  simp only [h.holds]

theorem readableLoc (hw : Hw) (outside conf : Ctx → Bool) (cl : Ctx → Nat) (m l : Nat) :
    y.ReadableLoc hw outside conf cl m l ↔ x.ReadableLoc hw outside conf cl m l := by
  unfold Execution.ReadableLoc
  simp only [h.holds, h.created]

theorem readableLocLaterAt (hw : Hw) (outside conf : Ctx → Bool) (cl : Ctx → Nat) (m i l : Nat) :
    y.ReadableLocLaterAt hw outside conf cl m i l ↔ x.ReadableLocLaterAt hw outside conf cl m i l := by
  unfold Execution.ReadableLocLaterAt Execution.ReadableLocAt
  simp only [h.holds, h.created, h.updates]

theorem locLabel (i l lb : Nat) : y.LocLabel i l lb ↔ x.LocLabel i l lb := by
  unfold Execution.LocLabel
  simp only [h.created, h.crashBetween, h.ends]

theorem locAbove (i l m : Nat) : y.LocAbove i l m ↔ x.LocAbove i l m := by
  unfold Execution.LocAbove
  simp only [h.locLabel]

/-- The two events and what else tells the times of an event. -/
theorem either (i : Nat) : (x.event i = none ∧ y.event i = none) ∨
    ∃ e e', x.event i = some e ∧ y.event i = some e' ∧ e'.ctx = e.ctx ∧ e'.hasTick = e.hasTick := by
  have h1 := h.ctx i
  have h2 := h.hasTick i
  cases hx : x.event i <;> cases hy : y.event i <;> rw [hx, hy] at h1 h2
  · exact .inl ⟨rfl, rfl⟩
  · cases h1
  · cases h1
  · exact .inr ⟨_, _, rfl, rfl, Option.some.inj h1, Option.some.inj h2⟩

theorem wallAt (wall : List (Ctx × Nat) → Nat) (i : Nat) : y.wallAt wall i = x.wallAt wall i := by
  unfold Execution.wallAt
  have h1 : (y.event i).any Ev.hasTick = (x.event i).any Ev.hasTick :=
    h.event.map (·.any Ev.hasTick) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) i
  have h2 : (y.event i).elim 0 Ev.ctx = (x.event i).elim 0 Ev.ctx :=
    h.event.map (·.elim 0 Ev.ctx) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) i
  simp only [h1, h2, h.size, h.tickOf, h.timelineBefore]

theorem timeAt (wall : List (Ctx × Nat) → Nat) (iso : Nat → Bool) (i : Nat) :
    y.timeAt wall iso i = x.timeAt wall iso i := by
  unfold Execution.timeAt
  have h1 : ∀ c' d' j, (∃ f, y.event j = some f ∧ x.domainAtDet f.ctx j = x.domainAtDet c' d') ↔
      ∃ f, x.event j = some f ∧ x.domainAtDet f.ctx j = x.domainAtDet c' d' := by
    intro c' d' j
    rcases h.either j with ⟨h2, h3⟩ | ⟨e, e', h2, h3, h4, -⟩
    · rw [h2, h3]
    · rw [h2, h3]
      constructor <;> rintro ⟨f, h5, h6⟩ <;> cases h5
      · exact ⟨_, rfl, h4 ▸ h6⟩
      · exact ⟨_, rfl, h4.symm ▸ h6⟩
  rcases h.either i with ⟨h2, h3⟩ | ⟨e, e', h2, h3, h4, h5⟩
  · rw [h2, h3]
  · simp only [h2, h3, h4, h5, h.domainAtDet, h.size, h.tickOf, h.timelineBefore, show y.durAt = x.durAt from
      funext h.durAt, h1]

theorem inputOf (outside : Ctx → Bool) (cl : Ctx → Nat) (i : Nat) :
    y.inputOf outside cl ℓ i (y.event i) = x.inputOf outside cl ℓ i (x.event i) := by
  have h0 : ∀ o, y.inputOf outside cl ℓ i o = x.inputOf outside cl ℓ i o := by
    intro o
    unfold Execution.inputOf
    rw [show y.LocAbove = x.LocAbove from funext₃ fun a b c => propext (h.locAbove a b c)]
  rw [h0]
  rcases h.event.cases i with h1 | ⟨_, _, _, _, _, _, h1, h2, -⟩ | ⟨c, m, m', h1, h2, h3, h4, h5⟩
  · rw [h1]
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    show (if Flows m'.label ℓ then _ else _) = if Flows m.label ℓ then _ else _
    by_cases hf : Flows m.label ℓ
    · rw [h5 hf]
    · rw [if_neg hf, if_neg (h4 ▸ hf)]

open Classical in
theorem viewOf (outside : Ctx → Bool) (level : Nat → Nat) (m i : Nat) :
    y.viewOf outside level m i = x.viewOf outside level m i := by
  unfold Execution.viewOf
  rw [show y.DomainAt = x.DomainAt from funext₃ fun a b c => propext (h.domainAt a b c)]
  exact h.event.map (fun o => match o with
    | some (.access _ e _ _) =>
      if outside e.ctx = false ∧ e.kind ≠ AccessKind.write ∧ ∃ d, x.DomainAt e.ctx i d ∧ Flows (level d) m then
        some (Obs.read e.ctx e.loc e.value)
      else none
    | some (.clockRead c v) =>
      if outside c = false ∧ ∃ d, x.DomainAt c i d ∧ Flows (level d) m then some (.clock c v) else none
    | _ => none) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) i

theorem obsOf (hw : Hw) (outside conf : Ctx → Bool) (cl : Ctx → Nat) (release : Ctx → Nat → Bool) (i : Nat) :
    y.obsOf hw outside conf cl release chan ℓ i (y.event i) =
      x.obsOf hw outside conf cl release chan ℓ i (x.event i) := by
  have h0 : ∀ o, y.obsOf hw outside conf cl release chan ℓ i o = x.obsOf hw outside conf cl release chan ℓ i o := by
    intro o
    unfold Execution.obsOf
    rw [show y.ReadableCell outside conf cl ℓ = x.ReadableCell outside conf cl ℓ from
        funext₂ fun a b => propext (h.readableCell outside conf cl ℓ a b),
      show y.ReadableLoc hw outside conf cl ℓ = x.ReadableLoc hw outside conf cl ℓ from
        funext fun a => propext (h.readableLoc hw outside conf cl ℓ a),
      show y.ReadableLocLaterAt hw outside conf cl ℓ = x.ReadableLocLaterAt hw outside conf cl ℓ from
        funext₂ fun a b => propext (h.readableLocLaterAt hw outside conf cl ℓ a b),
      show y.Covers = x.Covers from funext₂ fun a b => propext (h.covers a b)]
  rw [h0]
  rcases h.event.cases i with h1 | ⟨c, m, m', ch, rel, a, h1, h2, h3, h4, h5⟩ | ⟨_, _, _, h1, h2, -⟩
  · rw [h1]
  · rw [h1, h2]
    show (if outside c = false ∧ Flows (chan ch) ℓ then _ else _) = if outside c = false ∧ Flows (chan ch) ℓ then _
      else _
    by_cases hf : outside c = false ∧ Flows (chan ch) ℓ
    · rw [h5 hf.2]
    · rw [if_neg hf, if_neg hf]
  · rw [h1, h2]; rfl

theorem lowOutputs (hw : Hw) (outside conf : Ctx → Bool) (cl : Ctx → Nat) (release : Ctx → Nat → Bool)
    (level : Nat → Nat) (iso : Nat → Bool) : y.lowOutputs hw outside conf cl release chan level iso ℓ =
      x.lowOutputs hw outside conf cl release chan level iso ℓ := by
  unfold Execution.lowOutputs
  simp only [h.size, h.obsOf, h.viewOf, h.wallAt, h.timeAt]

theorem lowInputs (outside : Ctx → Bool) (cl : Ctx → Nat) (wall : List (Ctx × Nat) → Nat) (iso : Nat → Bool) :
    y.lowInputs outside cl wall iso ℓ = x.lowInputs outside cl wall iso ℓ := by
  unfold Execution.lowInputs
  simp only [h.size, h.inputOf, h.wallAt]

theorem noiseList : y.noiseList = x.noiseList := by
  unfold Execution.noiseList
  rw [h.size]
  exact filterMap_range _ fun i => h.event.map (·.bind Ev.noiseOf) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) i

theorem sharedSeen (shared : Nat → Bool) (wall : List (Ctx × Nat) → Nat) :
    y.sharedSeen shared wall = x.sharedSeen shared wall := by
  unfold Execution.sharedSeen Execution.sharedViewAt
  simp only [h.size, h.uarchAt, h.timelineBefore]

theorem toldBits : y.toldBits = x.toldBits := by
  unfold Execution.toldBits
  rw [h.size]
  exact filterMap_range _ fun i => h.event.map (fun o => match o with
    | some (.ctEq _ _ _ _ _ _ told) => told
    | _ => none) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) i

theorem allocRequests : y.allocRequests = x.allocRequests := by
  unfold Execution.allocRequests
  rw [h.size]
  refine filterMap_range _ fun i => ?_
  rcases h.event.cases i with h1 | ⟨_, _, _, _, _, _, h1, h2, -⟩ | ⟨_, _, _, h1, h2, -⟩ <;> simp only [h1]
  · simp only [h2]
  · simp only [h2]

theorem spawnRequests : y.spawnRequests = x.spawnRequests := by
  unfold Execution.spawnRequests
  rw [h.size]
  refine filterMap_range _ fun i => ?_
  rcases h.event.cases i with h1 | ⟨_, _, _, _, _, _, h1, h2, -⟩ | ⟨_, _, _, h1, h2, -⟩ <;> simp only [h1]
  · simp only [h2]
  · simp only [h2]

theorem weakExchanges : y.weakExchanges = x.weakExchanges := by
  unfold Execution.weakExchanges
  rw [h.size]
  refine filterMap_range _ fun i => ?_
  rcases h.event.cases i with h1 | ⟨_, _, _, _, _, _, h1, h2, -⟩ | ⟨_, _, _, h1, h2, -⟩ <;> simp only [h1]
  · simp only [h2]
  · simp only [h2]

end Execution.Beside

theorem Execution.Beside.sameChoices {chan : Nat → Nat} {ℓ : Nat} {x y : Execution} (h : x.Beside chan ℓ y) :
    y.SameAllocatorChoices x := by
  unfold Execution.SameAllocatorChoices
  rw [h.allocRequests, h.spawnRequests, h.weakExchanges]
  exact ⟨.refl _, .refl _, .refl _⟩

end Gabbro.Core.Axiomatic
