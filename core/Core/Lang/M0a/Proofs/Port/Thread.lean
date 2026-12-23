module

public import Core.Lang.M0a.Proofs.Port.Outside

/-
  A context of the stage follows its code at another time too. The events of the second execution are given by a recipe:
  from an event of the first one and the timing states the second has had by then (`cut`), the event the second has.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.Port

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

/-- A history of timing states up to `k`. -/
def cut (k : Nat) (U : Nat → Nat → Nat) (j : Nat) : Nat → Nat := if j ≤ k then U j else fun _ => 0

theorem cut_of {j k : Nat} (h : j ≤ k) (U : Nat → Nat → Nat) : cut k U j = U j := if_pos h

/-- How the second execution makes an event: from its place in the first, a history of timing states and the event. -/
abbrev Recipe := Nat → (Nat → Nat → Nat) → Ev → Ev

/-- The context `c` follows its code from `T y` in every execution `y` at another time made by some recipe. -/
def Carried (x : Execution) (f : Nat → Nat) (code : Code) (hw' : Hw) (c : Ctx) (T : Execution → TCtl)
    (evs : List (Nat × Ev)) : Prop :=
  ∃ ρ : Recipe, (∀ p ∈ evs, ∀ U, Told f p.2 (ρ p.1 U p.2)) ∧ ∀ y g, Ported x y f g →
    (∀ p ∈ evs, y.event (f p.1) = some (ρ p.1 (cut (f p.1) y.uarchAt) p.2)) →
      Thread y code hw' c (T y) (evs.map (put y f))

/-- What the second execution owes where the first owes `t.owed`: the instruction ran at its place `j`, in domain
    `dm`. -/
def owe (hw' : Hw) (y : Execution) (j dm : Nat) (t : TCtl) : Option Pending :=
  t.owed.map fun p => ⟨p.ins, p.view, p.touch, hw'.timingCell dm, y.uarchAt j (hw'.timingCell dm), p.ticked⟩

/-- The control of the second execution where the first is at `t`. -/
def ctlAt (f : Nat → Nat) (hw' : Hw) (j dm : Nat) (t : TCtl) (y : Execution) : TCtl := moved f (owe hw' y j dm t) t

theorem ctlAt_none {f : Nat → Nat} {hw' : Hw} {j dm : Nat} {t : TCtl} {y : Execution} (h : t.owed = none) :
    ctlAt f hw' j dm t y = moved f none t := by rw [ctlAt, owe, h]; rfl

theorem restart_owed {code : Code} {c : Ctx} {t : TCtl} (h : RestartTCtlOk code c t) : t.owed = none := by
  rcases h with ⟨-, -, -, h⟩ | rfl
  · exact h
  · rfl

section
variable {x : Execution} {f : Nat → Nat} {code : Code} {hw' : Hw} {c : Ctx}

/-- One event more. -/
theorem Carried.cons {T T' : Execution → TCtl} {i : Nat} {e : Ev} {evs : List (Nat × Ev)} (A : (Nat → Nat → Nat) → Ev)
    (hlt : ∀ p ∈ evs, i < p.1) (hA : ∀ U, Told f e (A U)) (ih : Carried x f code hw' c T evs)
    (step : ∀ y g, Ported x y f g → Thread y code hw' c (T y) (evs.map (put y f)) →
      Thread y code hw' c (T' y) ((f i, A (cut (f i) y.uarchAt)) :: evs.map (put y f))) :
    Carried x f code hw' c T' ((i, e) :: evs) := by
  obtain ⟨ρ, h1, h2⟩ := ih
  have away : ∀ p ∈ evs, p.1 ≠ i := fun p hp h => Nat.lt_irrefl _ (h ▸ hlt p hp)
  refine ⟨fun k U e => if k = i then A U else ρ k U e, fun p hp U => ?_, fun y g P H => ?_⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · dsimp only
      rw [if_pos rfl]
      exact hA U
    · dsimp only
      rw [if_neg (away p hp)]
      exact h1 p hp U
  · have h3 := H (i, e) List.mem_cons_self
    dsimp only at h3
    rw [if_pos rfl] at h3
    have h4 : put y f (i, e) = (f i, A (cut (f i) y.uarchAt)) := by rw [put]; dsimp only; rw [h3]; rfl
    rw [List.map_cons, h4]
    refine step y g P (h2 y g P fun p hp => ?_)
    have h5 := H p (List.mem_cons_of_mem _ hp)
    dsimp only at h5
    rwa [if_neg (away p hp)] at h5

/-- What a list of events of the first execution is: they are its events, of the stage, in order. -/
structure Listed (x : Execution) (evs : List (Nat × Ev)) : Prop where
  ev : ∀ p ∈ evs, x.event p.1 = some p.2
  simple : ∀ p ∈ evs, Simple p.2
  stays : ∀ p ∈ evs, gone p.2 = false
  sorted : evs.Pairwise fun p q => p.1 < q.1

theorem Listed.tail {p : Nat × Ev} {evs : List (Nat × Ev)} (L : Listed x (p :: evs)) : Listed x evs :=
  ⟨fun q hq => L.ev q (List.mem_cons_of_mem _ hq), fun q hq => L.simple q (List.mem_cons_of_mem _ hq),
    fun q hq => L.stays q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.mp L.sorted).2⟩

theorem Listed.lt {p : Nat × Ev} {evs : List (Nat × Ev)} (L : Listed x (p :: evs)) : ∀ q ∈ evs, p.1 < q.1 :=
  (List.pairwise_cons.mp L.sorted).1

theorem Listed.back {evs : List (Nat × Ev)} (L : Listed x evs) {y : Execution} {g : Nat → Nat} (P : Ported x y f g)
    {p : Nat × Ev} (hp : p ∈ evs) : g (f p.1) = p.1 := P.back (L.ev p hp) (L.stays p hp)

/-- The next event of the context stands at its new place. -/
theorem Listed.next {evs : List (Nat × Ev)} (L : Listed x evs) {y : Execution} {g : Nat → Nat} (P : Ported x y f g) :
    nextIndex y (evs.map (put y f)) = f (nextIndex x evs) ∧ g (f (nextIndex x evs)) = nextIndex x evs := by
  cases evs with
  | nil => exact ⟨P.size, P.at_end⟩
  | cons p evs => exact ⟨rfl, L.back P List.mem_cons_self⟩

/-! ### After the stop -/

/-- The recipe of what follows the end of a context: the tick and the touch of its stop, which ran at `j`. -/
def stopRecipe (f : Nat → Nat) (hw' : Hw) (c : Ctx) (cell j : Nat) (v : View) (tk : Touch) : Recipe := fun q U e =>
  match e with
  | .tick .. => .tick c (hw'.dur .stop (U j cell) v) false
  | .touch .. => .touch c cell (hw'.touch (U (f q) cell) .stop tk)
  | e => e

/-- What follows the end of a context in the first execution follows it in the second. -/
theorem ended_port {hw : Hw} {i dm : Nat} {t : TCtl} {evs : List (Nat × Ev)} (ho : t.owed = none)
    (hle : ∀ p ∈ evs, f i ≤ f p.1) (E : Ended x hw c dm i t evs) :
    (∀ p ∈ evs, ∀ U, Told f p.2 (stopRecipe f hw' c (hw'.timingCell dm) (f i) (t.view x i .stop)
      (t.touchOf x i t.cleared .stop) p.1 U p.2)) ∧
    ∀ y g, Ported x y f g → g (f i) = i →
      (∀ p ∈ evs, y.event (f p.1) = some (stopRecipe f hw' c (hw'.timingCell dm) (f i) (t.view x i .stop)
        (t.touchOf x i t.cleared .stop) p.1 (cut (f p.1) y.uarchAt) p.2)) →
      Ended y hw' c dm (f i) (moved f none t) (evs.map (put y f)) := by
  obtain ⟨h1, h2, h3⟩ := E
  have told : ∀ p ∈ evs, ∀ U, Told f p.2 (stopRecipe f hw' c (hw'.timingCell dm) (f i) (t.view x i .stop)
      (t.touchOf x i t.cleared .stop) p.1 U p.2) := by
    intro p hp U
    rcases h1 p hp with ⟨m, h⟩ | h | h <;> rw [h]
    · exact .recv ..
    · exact .tick ..
    · exact .touch ..
  refine ⟨told, fun y g P hg H => ?_⟩
  have hput : ∀ p ∈ evs, put y f p = (f p.1, stopRecipe f hw' c (hw'.timingCell dm) (f i) (t.view x i .stop)
      (t.touchOf x i t.cleared .stop) p.1 (cut (f p.1) y.uarchAt) p.2) := fun p hp => by rw [put, H p hp]; rfl
  have hv : (moved f none t).view y (f i) .stop = t.view x i .stop := by
    rw [P.view (ins := .stop) trivial, hg]
  have hc : (moved f none t).cleared = moved f none t.cleared := by
    show (⟨_, _, _, _, _, _, _, _, _, _⟩ : TCtl) = _
    rfl
  have ht : (moved f none t).touchOf y (f i) (moved f none t).cleared .stop = t.touchOf x i t.cleared .stop := by
    rw [hc, P.touchOf (ins := .stop) trivial, hg]
  refine ⟨fun p' hp' => ?_, fun p' hp' q' hq' a b => ?_, fun p' hp' q' hq' a b => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    rw [hput p hp, hv, ht]
    rcases h1 p hp with ⟨m, h⟩ | h | h
    · exact .inl ⟨m, by dsimp only; rw [h]; rfl⟩
    · refine .inr (.inl ?_)
      dsimp only
      rw [h]
      show Ev.tick c (hw'.dur .stop (cut (f p.1) y.uarchAt (f i) (hw'.timingCell dm)) _) false = _
      rw [cut_of (hle p hp)]
    · refine .inr (.inr ?_)
      dsimp only
      rw [h]
      show Ev.touch c _ (hw'.touch (cut (f p.1) y.uarchAt (f p.1) (hw'.timingCell dm)) .stop _) = _
      rw [cut_of (Nat.le_refl _)]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
    rw [hput p hp] at a
    rw [hput q hq] at b
    exact congrArg f (h2 p hp q hq ((told p hp _).tick_of a) ((told q hq _).tick_of b))
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
    rw [hput p hp] at a
    rw [hput q hq] at b
    exact congrArg f (h3 p hp q hq ((told p hp _).touch_of a) ((told q hq _).touch_of b))

end

end Gabbro.Core.Lang.M0a.Port
