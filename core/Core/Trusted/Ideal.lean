module

/-
  The ideal run `I`, built generically from an implementation machine (its steps, actors, visibility and
  error marks). A unit of a context is a stretch of its steps with at most one visible step, running until
  its next step would be visible; error steps of the environment may strike inside a unit. An ideal step is
  one whole unit, indivisibly, or one environment step; besides, the ideal run may take the beginning of a
  unit and suspend the context there until a step forces it out or ends every context, which the run must
  reach before it ends unless the implementation run itself ends inside that unit. So no other context sees
  inside a unit, but the context that forces one out, a probe of the environment (shown in the unit it read)
  and a peek of shared state (taken at the same cut, since shared state changes only through visible steps
  and error steps). That every finite run refines it, ending in an equivalent state and leaving suspended
  only contexts the run leaves inside a unit, is stated here as `RefinesIdeal`.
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
  forces : Option Label → Option Nat := fun _ => none
  /-- The context an error step strikes, if it strikes one (a fault of its register), rather than shared state. -/
  strikes : Option Label → Option Nat := fun _ => none
  /-- The step ends every context (a crash): each stops wherever it stood, inside a unit too, and starts anew. -/
  endsAll : Option Label → Bool := fun _ => false
  /-- The context a probe reads (a co-resident sampling a register, or a transient run): it shows what it
      read, changes nothing later read architecturally, and is taken inside a unit of that context. -/
  probe : Option Label → Option Nat := fun _ => none
  /-- A peek reads shared state (memory) without changing anything and shows what it read; shared state
      changes only through visible steps and error steps, so the value at the cut is the value where it
      fell; a peek does not move past other steps. -/
  peek : Option Label → Bool := fun _ => false
  /-- States an ideal run may end in instead of the run's end: equal up to components no later shown step
      depends on (timeline order on A, event order on B). -/
  equiv : State → State → Prop := fun a b => a = b
  /-- `equiv` holds of every state with itself. -/
  equiv_refl : ∀ s, equiv s s
  /-- The word an error step faults, if it faults one. -/
  faultLoc : Option Label → Option Nat := fun _ => none
  /-- A step creates, ends or accesses the word or cell at the given address. -/
  touches : Option Label → Nat → Bool := fun _ _ => false
  /-- A step that forces a context out is visible, so the labels an ideal run shows release it. -/
  forces_visible : ∀ (l : Option Label) (c : Nat), forces l = some c → visible l = true
  /-- A step that ends every context is visible, so the labels an ideal run shows release every context. -/
  endsAll_visible : ∀ l, endsAll l = true → visible l = true

/-- What a step shows: a visible step, an error step, a probe or a peek. -/
def Impl.shown (M : Impl) (l : Option M.Label) : Bool :=
  M.visible l || M.error l || (M.probe l).isSome || M.peek l

/-- A path of `M` from `s` to `t` with labels `ls`, each step satisfying `P` before it. -/
inductive Path (M : Impl) (P : M.State → Option M.Label → Prop) : M.State → List (Option M.Label) → M.State → Prop
  /-- The empty path. -/
  | nil (s : M.State) : Path M P s [] s
  /-- One step, then a path. -/
  | cons {s u t : M.State} {l : Option M.Label} {ls : List (Option M.Label)} :
      M.step s l u → P s l → Path M P u ls t → Path M P s (l :: ls) t

/-- Context `c` is at the end of a unit in `t`: every step it can take there is visible. -/
def Done (M : Impl) (c : Nat) (t : M.State) : Prop :=
  ∀ l u, M.step t l u → M.actor t l = some c → M.visible l = true

/-- A unit of `c`: steps of `c`, error steps striking inside, probes of `c` and peeks, at most one visible,
    ending where `c`'s next step would be visible. -/
def IsUnit (M : Impl) (c : Nat) (s : M.State) (ls : List (Option M.Label)) (t : M.State) : Prop :=
  Path M (fun s l => M.actor s l = some c ∧ M.error l = false ∨
    M.actor s l = none ∧ (M.error l = true ∨ M.probe l = some c ∨ M.peek l = true)) s ls t ∧
    ls ≠ [] ∧
    (ls.filter M.visible).length ≤ 1 ∧ Done M c t

/-- One step of the ideal run with the labels it shows, and the context whose unit it is: a whole unit of one
    context, or one step of the environment. -/
inductive IStep (M : Impl) : Option Nat → M.State → List (Option M.Label) → M.State → Prop
  /-- A whole unit of one context, taken indivisibly. -/
  | unit {c : Nat} {s t : M.State} {ls : List (Option M.Label)} :
      IsUnit M c s ls t → IStep M (some c) s (ls.filter M.shown) t
  /-- One step of the environment, unchanged. -/
  | env {s t : M.State} {l : Option M.Label} :
      M.step s l t → M.actor s l = none → IStep M none s ([l].filter M.shown) t

/-- The labels `o` force context `c` out or end every context. -/
def Releases (M : Impl) (c : Nat) (o : List (Option M.Label)) : Bool :=
  o.any fun l => M.forces l == some c || M.endsAll l

/-- An ideal run from `s` to `t` showing `obs`, with contexts `susp` suspended inside a unit (no step
    until forced out or every context ends); it ends with only contexts suspended that `E` admits. -/
inductive IRun (M : Impl) (E : Nat → Prop) : List Nat → M.State → List (Option M.Label) → M.State → Prop
  /-- The empty run, with only contexts suspended that `E` admits. -/
  | nil (s : M.State) {susp : List Nat} : (∀ c ∈ susp, E c) → IRun M E susp s [] s
  /-- One ideal step of a context not suspended, or of the environment, then an ideal run; the contexts the
      step forces out, or all where it ends every context, are no longer suspended. -/
  | cons {k : Option Nat} {susp : List Nat} {s u t : M.State} {o os : List (Option M.Label)} :
      IStep M k s o u → (∀ c, k = some c → c ∉ susp) →
      IRun M E (susp.filter fun d => !Releases M d o) u os t → IRun M E susp s (o ++ os) t
  /-- The beginning of a unit of a context not suspended, with at most one visible step, after which the
      context is suspended, then an ideal run. -/
  | part {c : Nat} {susp : List Nat} {s u t : M.State} {ls os : List (Option M.Label)} :
      Path M (fun s l => M.actor s l = some c ∧ M.error l = false ∨
        M.actor s l = none ∧ (M.error l = true ∨ M.probe l = some c ∨ M.peek l = true)) s ls u →
      (ls.filter M.visible).length ≤ 1 → ls ≠ [] → c ∉ susp →
      IRun M E (c :: susp.filter fun d => !Releases M d (ls.filter M.shown)) u os t →
      IRun M E susp s (ls.filter M.shown ++ os) t

/-- `a` is `b` with invisible error steps or probes moved past one neighbour at a time: a fault (taken in
    the unit it struck) never past a step of the context it strikes, one forcing it out, touching the word
    it faults or ending every context; a probe (taken in the unit it read) never past a step of the context
    it reads, one forcing it out or ending every context. -/
inductive Hoist (M : Impl) : List (Option M.Label) → List (Option M.Label) → Prop
  | refl (l : List (Option M.Label)) : Hoist M l l
  | swap {a b : List (Option M.Label)} {e x : Option M.Label} : M.error e = true → M.visible e = false →
      M.endsAll x = false → (∀ c, M.strikes e = some c → (∀ s, M.actor s x ≠ some c) ∧ M.forces x ≠ some c) →
      (∀ a, M.faultLoc e = some a → M.touches x a = false) → Hoist M (a ++ e :: x :: b) (a ++ x :: e :: b)
  | late {a b : List (Option M.Label)} {e x : Option M.Label} : M.error e = true → M.visible e = false →
      M.endsAll x = false → (∀ c, M.strikes e = some c → (∀ s, M.actor s x ≠ some c) ∧ M.forces x ≠ some c) →
      (∀ a, M.faultLoc e = some a → M.touches x a = false) → Hoist M (a ++ x :: e :: b) (a ++ e :: x :: b)
  | probe {a b : List (Option M.Label)} {e x : Option M.Label} {c : Nat} : M.probe e = some c →
      M.visible e = false → (∀ s, M.actor s x ≠ some c) → M.forces x ≠ some c → M.endsAll x = false →
      Hoist M (a ++ e :: x :: b) (a ++ x :: e :: b)
  | probe' {a b : List (Option M.Label)} {e x : Option M.Label} {c : Nat} : M.probe e = some c →
      M.visible e = false → (∀ s, M.actor s x ≠ some c) → M.forces x ≠ some c → M.endsAll x = false →
      Hoist M (a ++ x :: e :: b) (a ++ e :: x :: b)
  | trans {a b c : List (Option M.Label)} : Hoist M a b → Hoist M b c → Hoist M a c

/-- A run from `s` ending with no context inside a unit, taking a unit of at least two steps (an invisible
    step after which its context is not `Done`, right before a visible step of the same context). -/
def RunWithUnit (M : Impl) (s : M.State) : Prop :=
  ∃ ls₁ s₁ l₁ s₂ l₂ s₃ ls₂ t c, Path M (fun _ _ => True) s ls₁ s₁ ∧ M.step s₁ l₁ s₂ ∧ M.actor s₁ l₁ = some c ∧
    M.visible l₁ = false ∧ M.error l₁ = false ∧ ¬ Done M c s₂ ∧ M.step s₂ l₂ s₃ ∧ M.actor s₂ l₂ = some c ∧ M.visible l₂ = true ∧
    Path M (fun _ _ => True) s₃ ls₂ t ∧ ∀ c, Done M c t

/-- The implementation refines the ideal run from `s`: every run shows the shown labels of some ideal run
    from `s` ending in an equivalent (`M.equiv`) state, leaving suspended only contexts the run leaves
    inside a unit at that state, taking exactly the errors (each in its unit, never across a step of the
    struck context, a step touching the faulted word or a crash) and probes (`Hoist`). -/
def RefinesIdeal (M : Impl) (s : M.State) : Prop :=
  ∀ ls t, Path M (fun _ _ => True) s ls t →
    ∃ t' obs, IRun M (fun c => ¬ Done M c t') [] s obs t' ∧ M.equiv t' t ∧ Hoist M obs (ls.filter M.shown)

/-- The ideal run is not degenerate: some machine refines it with a visible step, and some machine does
    not refine it. -/
def IdealNonVacuous : Prop :=
  (∃ (M : Impl) (s t : M.State) (obs : List (Option M.Label)), RefinesIdeal M s ∧ IRun M (fun _ => False) [] s obs t ∧ (obs.filter M.visible) ≠ []) ∧
  ∃ (M : Impl) (s : M.State), ¬ RefinesIdeal M s

end Gabbro.Core.IdealRun
