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
  /-- The context a step forces out, if it forces one out (a forced guest exit): that context stops between two
      of its steps, inside a unit. -/
  forces : Option Label → Option Nat := fun _ => none
  /-- The context an error step strikes, if it strikes one (a fault of its register), rather than shared state. -/
  strikes : Option Label → Option Nat := fun _ => none
  /-- The step ends every context (a crash): each stops wherever it stood, inside a unit too, and starts anew. -/
  endsAll : Option Label → Bool := fun _ => false
  /-- The context a probe reads; it shows what it read and may be taken as an environment step at the
      same cut or inside a unit of that context. -/
  probe : Option Label → Option Nat := fun _ => none
  /-- A peek reads shared state (memory) without changing anything and shows what it read; shared state
      changes inside a unit only through its visible step and error steps, so a peek shows nothing private. -/
  peek : Option Label → Bool := fun _ => false
  /-- An environment step that may stand inside a unit of the context it names: it arrives while that
      context has an instruction open and does not touch the running instruction. -/
  mid : State → Option Label → Option Nat := fun _ _ => none
  /-- States an ideal run may end in instead of the run's end: equal up to unshown components. -/
  equiv : State → State → Prop := fun a b => a = b
  /-- Two labels from equivalent states name the same step up to renumbering of state indices. -/
  labelEq : State → State → Option Label → Option Label → Prop := fun _ _ a b => a = b
  /-- The word an error step faults, if it faults one. -/
  faultLoc : Option Label → Option Nat := fun _ => none
  /-- A step creates, ends or accesses the word or cell at the given address. Default: every step may
      touch every word, the safe direction for the fault hoist. -/
  touches : Option Label → Nat → Bool := fun _ _ => true
  /-- A step `x` changes the state a probe reads; a probe never crosses such a step. Default: every step may. -/
  probeTouches : Option Label → Option Label → Bool := fun _ _ => true
/-- The laws the data of an `Impl` must meet: `equiv` is reflexive, symmetric and transitive, it
    preserves being at the end of a unit and the next step (to an equivalent successor, by the same
    context, under a label related by `labelEq`), and a step that forces a context out or ends every
    context is visible. These are statements only; their proofs for the three instances live in
    `Core.Trusted.Proofs`. This bundle does not by itself bind `faultLoc`, `touches`, `probeTouches`
    or `strikes` to the step relation: the mover obligations for the hoist fields are the named
    per-instance theorems beside it, and the defaults are the safe direction (`touches` and
    `probeTouches` both default to the step may touch). -/
def Impl.Lawful (M : Impl) : Prop :=
  (∀ s, M.equiv s s) ∧ (∀ {a b : M.State}, M.equiv a b → M.equiv b a) ∧
  (∀ {a b c : M.State}, M.equiv a b → M.equiv b c → M.equiv a c) ∧
  (∀ {a b : M.State} (c : Nat), M.equiv a b →
    (∀ l u, M.step a l u → M.actor a l = some c → M.visible l = true) →
    ∀ l u, M.step b l u → M.actor b l = some c → M.visible l = true) ∧
  (∀ {a b : M.State} (l : Option M.Label), M.equiv a b → ∀ u, M.step a l u →
    ∃ l' v, M.labelEq a b l l' ∧ M.step b l' v ∧ M.equiv v u ∧ M.actor b l' = M.actor a l) ∧
  (∀ (l : Option M.Label) (c : Nat), M.forces l = some c → M.visible l = true) ∧
  (∀ l, M.endsAll l = true → M.visible l = true)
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
/-- The visible steps along a path, mid steps of `c` not counted: an environment step inside a unit is
shown, but it is no visible step of the context whose unit it stands in. -/
inductive VisCount (M : Impl) (c : Nat) : M.State → List (Option M.Label) → Nat → Prop where
  | nil (s : M.State) : VisCount M c s [] 0
  | cons {s u : M.State} {l : Option M.Label} {ls : List (Option M.Label)} {n : Nat} :
      M.step s l u → VisCount M c u ls n →
      VisCount M c s (l :: ls) (n + (if M.visible l && !(M.mid s l == some c) then 1 else 0))
/-- A unit of `c`: its steps, errors striking inside, probes and peeks of `c` and mid steps of `c`, at most one
visible step of its own, ending at a unit end. -/
def IsUnit (M : Impl) (c : Nat) (s : M.State) (ls : List (Option M.Label)) (t : M.State) : Prop :=
  Path M (fun s l => M.actor s l = some c ∧ M.error l = false ∨
    M.actor s l = none ∧ (M.error l = true ∨ M.probe l = some c ∨ M.peek l = true ∨
      M.mid s l = some c)) s ls t ∧
    ls ≠ [] ∧
    (∃ n, VisCount M c s ls n ∧ n ≤ 1) ∧ Done M c t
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
        M.actor s l = none ∧ (M.error l = true ∨ M.probe l = some c ∨ M.peek l = true ∨
          M.mid s l = some c)) s ls u →
      (∃ n, VisCount M c s ls n ∧ n ≤ 1) → ls ≠ [] → c ∉ susp →
      IRun M E (c :: susp.filter fun d => !Releases M d (ls.filter M.shown)) u os t →
      IRun M E susp s (ls.filter M.shown ++ os) t
/-- `a` is `b` with invisible errors or probes moved past one neighbour, never past a step of the context
struck or read, one forcing it out or ending every context, a touching step or a state-changing step. -/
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
/-- A run from `s` ending with no context inside a unit, taking a unit of at least two steps (an invisible
    step after which its context is not `Done`, right before a visible step of the same context). -/
def RunWithUnit (M : Impl) (s : M.State) : Prop :=
  ∃ ls₁ s₁ l₁ s₂ l₂ s₃ ls₂ t c, Path M (fun _ _ => True) s ls₁ s₁ ∧ M.step s₁ l₁ s₂ ∧ M.actor s₁ l₁ = some c ∧
    M.visible l₁ = false ∧ M.error l₁ = false ∧ ¬ Done M c s₂ ∧ M.step s₂ l₂ s₃ ∧ M.actor s₂ l₂ = some c ∧ M.visible l₂
      = true ∧
    Path M (fun _ _ => True) s₃ ls₂ t ∧ ∀ c, Done M c t
/-- Every run from `s` shows the shown labels of some ideal run from `s` ending in an equivalent state,
    leaving suspended only contexts the run leaves inside a unit (`Hoist` for errors and probes). -/
def RefinesIdeal (M : Impl) (s : M.State) : Prop :=
  M.Lawful ∧ ∀ ls t, Path M (fun _ _ => True) s ls t →
    ∃ t' obs, IRun M (fun c => ¬ Done M c t') [] s obs t' ∧ M.equiv t' t ∧ Hoist M obs (ls.filter M.shown)
end Gabbro.Core.IdealRun
