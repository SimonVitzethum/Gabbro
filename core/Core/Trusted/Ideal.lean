module

/-
  The ideal run `I`, built generically from an implementation machine. The implementation supplies its
  steps, the context that makes each step (none for a step of the environment: an interrupt, an answer
  arriving, a crash, a hardware delay), which steps are visible to other contexts or to the outside, and
  which are error steps. The units are not chosen by the machine: a unit of a context is a stretch of its
  steps with at most one visible step that runs until the next step of the context would be visible (or the
  context cannot step); error steps are steps of the environment (a fault of the hardware), which may strike
  inside a unit. An ideal step is either one whole unit, taken indivisibly, one step of the environment,
  unchanged, or the beginning of a unit that another context's step cuts short by forcing the context out,
  with that step. The ideal run therefore never lets another context see the inside of a unit; only a probe
  of the environment does (a co-resident party sampling a context's private state), and the ideal run shows
  it inside the unit it read, and a peek of state all contexts share, which the ideal run takes inside a unit
  where it fell inside one; that the implementation refines it at every cut where no
  context is inside a unit is a theorem the model proves, stated here as `RefinesIdeal`. Nothing here is
  specific to a machine.
-/

@[expose] public section

namespace Gabbro.Core.IdealRun

/-- An implementation machine as the ideal construction reads it. -/
structure Impl where
  /-- The states of the machine. -/
  State : Type
  /-- The labels of its steps; `none` is a silent step. -/
  Label : Type
  /-- One step of the machine. -/
  step : State → Option Label → State → Prop
  /-- The context that makes a step, or `none` for a step of the environment. -/
  actor : State → Option Label → Option Nat
  /-- The step is visible to other contexts or to the outside. -/
  visible : Option Label → Bool
  /-- The step is an error step (a fault of the hardware, made by the environment). -/
  error : Option Label → Bool
  /-- The context a step forces out, if it forces one out (a forced guest exit): that context stops between two
      of its steps, inside a unit. -/
  forces : State → Option Label → Option Nat := fun _ _ => none
  /-- The context whose state a step of the environment reads without changing anything, if it is such a probe
      (a co-resident party sampling a register of a thread): the probe shows what it read, so the ideal run
      takes it where the implementation did, inside a unit of that context where the context stood inside
      one. -/
  probe : Option Label → Option Nat := fun _ => none
  /-- The step is a peek: a step of the environment that reads state every context shares (memory) without
      changing anything; it shows what it read, and the ideal run takes it where the implementation did, inside a
      unit where it fell inside one (shared state changes inside a unit only through its one visible step and
      error steps, so a peek shows nothing private of the unit). -/
  peek : Option Label → Bool := fun _ => false

/-- What a step shows in an ideal run: a visible step, an error step, which the ideal run must take as the
    implementation took it, and a probe or a peek, which shows what it read. -/
def Impl.shown (M : Impl) (l : Option M.Label) : Bool :=
  M.visible l || M.error l || (M.probe l).isSome || M.peek l

/-- A path of steps of `M` from `s` to `t` with labels `ls`, every step satisfying `P` in the state before
    it. -/
inductive Path (M : Impl) (P : M.State → Option M.Label → Prop) : M.State → List (Option M.Label) → M.State → Prop
  /-- The empty path. -/
  | nil (s : M.State) : Path M P s [] s
  /-- One step, then a path. -/
  | cons {s u t : M.State} {l : Option M.Label} {ls : List (Option M.Label)} :
      M.step s l u → P s l → Path M P u ls t → Path M P s (l :: ls) t

/-- Context `c` is at the end of a unit in `t`: every step it can take there is visible. -/
def Done (M : Impl) (c : Nat) (t : M.State) : Prop :=
  ∀ l u, M.step t l u → M.actor t l = some c → M.visible l = true

/-- A unit of context `c`: one or more steps, each a step of `c` that is no error step, an error step of the
    environment striking inside the unit, a probe of `c` or a peek taken inside it, at most one of them visible,
    ending where the next step of `c` would be visible. -/
def IsUnit (M : Impl) (c : Nat) (s : M.State) (ls : List (Option M.Label)) (t : M.State) : Prop :=
  Path M (fun s l => M.actor s l = some c ∧ M.error l = false ∨
    M.actor s l = none ∧ (M.error l = true ∨ M.probe l = some c ∨ M.peek l = true)) s ls t ∧
    ls ≠ [] ∧
    (ls.filter M.visible).length ≤ 1 ∧ Done M c t

/-- One step of the ideal run with the visible labels it shows: a whole unit of one context, or one step of
    the environment. -/
inductive IStep (M : Impl) : M.State → List (Option M.Label) → M.State → Prop
  /-- A whole unit of one context, taken indivisibly. -/
  | unit {c : Nat} {s t : M.State} {ls : List (Option M.Label)} :
      IsUnit M c s ls t → IStep M s (ls.filter M.shown) t
  /-- One step of the environment, unchanged. -/
  | env {s t : M.State} {l : Option M.Label} :
      M.step s l t → M.actor s l = none → IStep M s ([l].filter M.shown) t
  /-- The beginning of a unit of context `c`, cut short by a step of another context that forces `c` out, with
      that step: a forced exit lands between two steps of `c`, so the ideal run takes exactly the cut the
      implementation makes, and nothing of `c` after it. -/
  | cut {c : Nat} {s u t : M.State} {ls : List (Option M.Label)} {l : Option M.Label} :
      Path M (fun s l => M.actor s l = some c ∧ M.error l = false ∨
    M.actor s l = none ∧ (M.error l = true ∨ M.probe l = some c ∨ M.peek l = true)) s ls u →
      (ls.filter M.visible).length ≤ 1 → M.step u l t → M.actor u l ≠ some c → M.forces u l = some c →
      IStep M s ((ls ++ [l]).filter M.shown) t

/-- An ideal run from `s` to `t` showing the labels `obs` (visible steps, error steps, probes and peeks). -/
inductive IRun (M : Impl) : M.State → List (Option M.Label) → M.State → Prop
  /-- The empty run. -/
  | nil (s : M.State) : IRun M s [] s
  /-- One ideal step, then an ideal run. -/
  | cons {s u t : M.State} {o os : List (Option M.Label)} :
      IStep M s o u → IRun M u os t → IRun M s (o ++ os) t

/-- `a` is `b` with invisible error steps moved earlier, one neighbour at a time: the ideal run may take a
    fault before steps it struck after (with the unit it struck in), never after a step it came before; and
    with invisible probes moved past steps of other contexts, either way (the ideal run takes a probe in the
    unit of the context it reads, which it orders by that unit's visible step), never past a step of the
    context they read or one that forces it out. -/
inductive Hoist (M : Impl) : List (Option M.Label) → List (Option M.Label) → Prop
  | refl (l : List (Option M.Label)) : Hoist M l l
  | swap {a b : List (Option M.Label)} {e x : Option M.Label} : M.error e = true → M.visible e = false →
      Hoist M (a ++ e :: x :: b) (a ++ x :: e :: b)
  | probe {a b : List (Option M.Label)} {e x : Option M.Label} {c : Nat} : M.probe e = some c →
      M.visible e = false → (∀ s, M.actor s x ≠ some c) → (∀ s, M.forces s x ≠ some c) →
      Hoist M (a ++ e :: x :: b) (a ++ x :: e :: b)
  | probe' {a b : List (Option M.Label)} {e x : Option M.Label} {c : Nat} : M.probe e = some c →
      M.visible e = false → (∀ s, M.actor s x ≠ some c) → (∀ s, M.forces s x ≠ some c) →
      Hoist M (a ++ x :: e :: b) (a ++ e :: x :: b)
  | trans {a b c : List (Option M.Label)} : Hoist M a b → Hoist M b c → Hoist M a c

/-- A run of `M` from `s` that ends where no context is inside a unit and takes a unit of at least two steps: a
    step of a context that is neither visible nor an error and after which the context is inside a unit (not
    `Done`), right before a visible step of the same context. -/
def RunWithUnit (M : Impl) (s : M.State) : Prop :=
  ∃ ls₁ s₁ l₁ s₂ l₂ s₃ ls₂ t c, Path M (fun _ _ => True) s ls₁ s₁ ∧ M.step s₁ l₁ s₂ ∧ M.actor s₁ l₁ = some c ∧
    M.visible l₁ = false ∧ M.error l₁ = false ∧ ¬ Done M c s₂ ∧ M.step s₂ l₂ s₃ ∧ M.actor s₂ l₂ = some c ∧ M.visible l₂ = true ∧
    Path M (fun _ _ => True) s₃ ls₂ t ∧ ∀ c, Done M c t

/-- The implementation refines the ideal run from `s`: every run of the implementation that ends where no
    context is inside a unit shows the visible labels of some ideal run from `s`, which takes exactly the
    error steps the run took, each no later than the run took it, and exactly the probes it took, each in a
    unit of the context it read where that context stood inside one (`Hoist`). -/
def RefinesIdeal (M : Impl) (s : M.State) : Prop :=
  ∀ ls t, Path M (fun _ _ => True) s ls t → (∀ c, Done M c t) →
    ∃ t' obs, IRun M s obs t' ∧ Hoist M obs (ls.filter M.shown)

/-- The ideal run is not degenerate: some machine refines it with a visible step, and some machine does
    not refine it. -/
def IdealNonVacuous : Prop :=
  (∃ (M : Impl) (s t : M.State) (obs : List (Option M.Label)), RefinesIdeal M s ∧ IRun M s obs t ∧ obs ≠ []) ∧
  ∃ (M : Impl) (s : M.State), ¬ RefinesIdeal M s

end Gabbro.Core.IdealRun
