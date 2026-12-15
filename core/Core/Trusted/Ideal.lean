module
/- The ideal run `I`, built generically from an implementation machine. -/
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
  /-- The context a step forces out, if any: it stops inside a unit. -/
  forces : Option Label → Option Nat := fun _ => none
  /-- The context an error step strikes, if it strikes one (a fault of its register), rather than shared state. -/
  strikes : Option Label → Option Nat := fun _ => none
  /-- The step ends every context (a crash): each stops wherever it stood, inside a unit too, and starts anew. -/
  endsAll : Option Label → Bool := fun _ => false
  /-- The context a probe reads; shown, may stand as an environment step. -/
  probe : Option Label → Option Nat := fun _ => none
  /-- A peek reads shared state unchanged and shows what it read. -/
  peek : Option Label → Bool := fun _ => false
  /-- An environment step that may stand inside a unit of context `c` while its instruction is open. -/
  midCan : State → Option Label → Nat → Bool := fun _ _ _ => false
  /-- States an ideal run may end in instead of the run's end: equal up to unshown components. -/
  equiv : State → State → Prop := fun a b => a = b
  /-- Two labels from equivalent states name the same step up to renumbering of state indices. -/
  labelEq : State → State → Option Label → Option Label → Prop := fun _ _ a b => a = b
  /-- The word an error step faults, if it faults one. -/
  faultLoc : Option Label → Option Nat := fun _ => none
  /-- A step touches the word at the given address. Default: every step may. -/
  touches : Option Label → Nat → Bool := fun _ _ => true
  /-- A step `x` changes the state a probe reads. Default: every step may. -/
  probeTouches : Option Label → Option Label → Bool := fun _ _ => true
/-- The laws of an `Impl`: `equiv` an equivalence preserving the next step; forcing/ending steps are
    visible and a mid step is no step of a context. Statements only; proofs in `Core.Trusted.Proofs`. -/
def Impl.Lawful (M : Impl) : Prop :=
  (∀ s, M.equiv s s) ∧ (∀ {a b : M.State}, M.equiv a b → M.equiv b a) ∧
  (∀ {a b c : M.State}, M.equiv a b → M.equiv b c → M.equiv a c) ∧
  (∀ {a b : M.State} (c : Nat), M.equiv a b →
    (∀ l u, M.step a l u → M.actor a l = some c → M.visible l = true) →
    ∀ l u, M.step b l u → M.actor b l = some c → M.visible l = true) ∧
  (∀ {a b : M.State} (l : Option M.Label), M.equiv a b → ∀ u, M.step a l u →
    ∃ l' v, M.labelEq a b l l' ∧ M.step b l' v ∧ M.equiv v u ∧ M.actor b l' = M.actor a l) ∧
  (∀ (l : Option M.Label) (c : Nat), M.forces l = some c → M.visible l = true) ∧
  (∀ l, M.endsAll l = true → M.visible l = true) ∧ (∀ s l c, M.midCan s l c = true → M.actor s l = none)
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
/-- One counted path: steps satisfying `P`; a mid step of `c` counts 0. -/
inductive UnitPath (M : Impl) (c : Nat) (P : M.State → Option M.Label → Prop) :
    M.State → List (Option M.Label) → M.State → Nat → Prop where
  | nil (s : M.State) : UnitPath M c P s [] s 0
  | cons {s u t : M.State} {l : Option M.Label} {ls : List (Option M.Label)} {n : Nat} :
      M.step s l u → P s l → UnitPath M c P u ls t n →
      UnitPath M c P s (l :: ls) t (n + (if M.visible l && !M.midCan s l c then 1 else 0))
/-- A unit of `c`: a counted path of its steps and errors/probes/peeks/mid steps, at most one counted step. -/
def IsUnit (M : Impl) (c : Nat) (s : M.State) (ls : List (Option M.Label)) (t : M.State) : Prop :=
  ls ≠ [] ∧ (∃ n, UnitPath M c (fun s l => M.actor s l = some c ∧ M.error l = false ∨
    M.actor s l = none ∧ (M.error l = true ∨ M.probe l = some c ∨ M.peek l = true ∨
      M.midCan s l c = true)) s ls t n ∧ n ≤ 1) ∧ Done M c t
/-- One ideal step: a whole unit of one context, or one environment step. -/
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
/-- An ideal run from `s` to `t` showing `obs` at index `E`; `susp` contexts are inside a unit. -/
inductive IRun (M : Impl) : (Nat → Prop) → List Nat → M.State → List (Option M.Label) → M.State → Prop
  /-- The empty run, with only contexts suspended that `E` admits. -/
  | nil {E : Nat → Prop} (s : M.State) {susp : List Nat} : (∀ c ∈ susp, E c) → IRun M E susp s [] s
  /-- One ideal step, then a run; contexts the step forces out are no longer suspended. -/
  | cons {E : Nat → Prop} {k : Option Nat} {susp : List Nat} {s u t : M.State} {o os : List (Option M.Label)} :
      IStep M k s o u → (∀ c, k = some c → c ∉ susp) →
      IRun M E (susp.filter fun d => !Releases M d o) u os t → IRun M E susp s (o ++ os) t
  /-- A unit beginning of `c` (not suspended), at most one visible step; then `c` suspended, an ideal run. -/
  | part {E : Nat → Prop} {c : Nat} {susp : List Nat} {s u t : M.State} {ls os : List (Option M.Label)} :
      (∃ n, UnitPath M c (fun s l => M.actor s l = some c ∧ M.error l = false ∨
        M.actor s l = none ∧ (M.error l = true ∨ M.probe l = some c ∨ M.peek l = true ∨
          M.midCan s l c = true)) s ls u n ∧ n ≤ 1) → ls ≠ [] → c ∉ susp →
      IRun M E (c :: susp.filter fun d => !Releases M d (ls.filter M.shown)) u os t →
      IRun M E susp s (ls.filter M.shown ++ os) t
  /-- A unit of `c` split at a foreign run (§3.4): beginning segment, others while `c` is suspended, then the
      completing segment ending `Done`; together at most one counted step. Nothing is reordered. -/
  | split {E : Nat → Prop} {c : Nat} {susp : List Nat} {s u u' t tfin : M.State}
      {ls₁ ls₂ om os : List (Option M.Label)}
      {n₁ n₂ : Nat} :
      UnitPath M c (fun s l => M.actor s l = some c ∧ M.error l = false ∨
        M.actor s l = none ∧ (M.error l = true ∨ M.probe l = some c ∨ M.peek l = true ∨
          M.midCan s l c = true)) s ls₁ u n₁ → ls₁ ≠ [] → c ∉ susp →
      IRun M (fun _ => True) (c :: susp.filter fun d => !Releases M d (ls₁.filter M.shown)) u om u' →
      Releases M c om = false →
      (∀ l ∈ ls₁ ++ ls₂, M.visible l = false → ∀ x ∈ om, ∀ a, M.touches l a = true → M.touches x a = false) →
      UnitPath M c (fun s l => M.actor s l = some c ∧ M.error l = false ∨
        M.actor s l = none ∧ (M.error l = true ∨ M.probe l = some c ∨ M.peek l = true ∨
          M.midCan s l c = true)) u' ls₂ t n₂ → ls₂ ≠ [] → n₁ + n₂ ≤ 1 → Done M c t →
      IRun M E (susp.filter fun d => !Releases M d (ls₁.filter M.shown ++ om ++ ls₂.filter M.shown)) t os
        tfin →
      IRun M E susp s (ls₁.filter M.shown ++ om ++ ls₂.filter M.shown ++ os) tfin
/-- `a` is `b` with invisible errors or probes moved past one neighbour, under the stated guards. -/
inductive Hoist (M : Impl) : List (Option M.Label) → List (Option M.Label) → Prop
  | refl (l : List (Option M.Label)) : Hoist M l l
  | swap {a b : List (Option M.Label)} {e x : Option M.Label} : M.error e = true → M.visible e = false →
      M.endsAll x = false → (∀ c, M.strikes e = some c → (∀ s, M.actor s x ≠ some c) ∧ M.forces x ≠ some c) →
      (∀ a, M.faultLoc e = some a → M.touches x a = false) → (∀ c, M.strikes e = some c → M.probe x ≠ some c) → Hoist M
        (a ++ e :: x :: b) (a ++ x :: e :: b)
  | late {a b : List (Option M.Label)} {e x : Option M.Label} : M.error e = true → M.visible e = false →
      M.endsAll x = false → (∀ c, M.strikes e = some c → (∀ s, M.actor s x ≠ some c) ∧ M.forces x ≠ some c) →
      (∀ a, M.faultLoc e = some a → M.touches x a = false) → (∀ c, M.strikes e = some c → M.probe x ≠ some c) → Hoist M
        (a ++ x :: e :: b) (a ++ e :: x :: b)
  | probe {a b : List (Option M.Label)} {e x : Option M.Label} {c : Nat} : M.probe e = some c →
      M.visible e = false → M.error x = false → M.peek x = false → M.probeTouches e x = false →
      (∀ s, M.actor s x ≠ some c) → M.forces x ≠ some c → M.endsAll x = false →
      Hoist M (a ++ e :: x :: b) (a ++ x :: e :: b)
  | probe' {a b : List (Option M.Label)} {e x : Option M.Label} {c : Nat} : M.probe e = some c →
      M.visible e = false → M.error x = false → M.peek x = false → M.probeTouches e x = false →
      (∀ s, M.actor s x ≠ some c) → M.forces x ≠ some c → M.endsAll x = false →
      Hoist M (a ++ x :: e :: b) (a ++ e :: x :: b)
  | trans {a b c : List (Option M.Label)} : Hoist M a b → Hoist M b c → Hoist M a c
/-- A run ending Done everywhere, with a two-step unit: an invisible step of `c`, then a visible step of `c`. -/
def RunWithUnit (M : Impl) (s : M.State) : Prop :=
  ∃ ls₁ s₁ l₁ s₂ l₂ s₃ ls₂ t c, Path M (fun _ _ => True) s ls₁ s₁ ∧ M.step s₁ l₁ s₂ ∧ M.actor s₁ l₁ = some c ∧
    M.visible l₁ = false ∧ M.error l₁ = false ∧ ¬ Done M c s₂ ∧ M.step s₂ l₂ s₃ ∧ M.actor s₂ l₂ = some c ∧ M.visible l₂
      = true ∧
    Path M (fun _ _ => True) s₃ ls₂ t ∧ ∀ c, Done M c t
/-- Every run from `s` is shown by an ideal run from `s` to an equivalent end, up to `Hoist`. -/
def RefinesIdeal (M : Impl) (s : M.State) : Prop :=
  M.Lawful ∧ ∀ ls t, Path M (fun _ _ => True) s ls t →
    ∃ t' obs, IRun M (fun c => ¬ Done M c t') [] s obs t' ∧ M.equiv t' t ∧ Hoist M obs (ls.filter M.shown)
end Gabbro.Core.IdealRun
