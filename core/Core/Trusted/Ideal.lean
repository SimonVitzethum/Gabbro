module
/- Whole units: what the refinement of the ideal run says, directly over the runs of a machine. -/
@[expose] public section
namespace Gabbro.Core.IdealRun
/-- A machine as the refinement reads it. -/
structure Impl where
  /-- The states of the machine. -/
  State : Type
  /-- The labels of its steps; `none` is a silent step. -/
  Label : Type
  /-- One step of the machine. -/
  step : State → Option Label → State → Prop
  /-- The context that makes a step, or `none` for a step of the environment. -/
  actor : Option Label → Option Nat
  /-- The step is visible to other contexts or to the outside. -/
  visible : Option Label → Bool
  /-- The step ends context `c` wherever it stands, inside a unit too: a crash, or a forced exit. -/
  ends : Option Label → Nat → Bool
  /-- The step, made in the state, creates, ends, reads or writes the word at the address. -/
  touches : State → Option Label → Nat → Bool
  /-- The context whose earlier step a step of the environment completes (a store leaving its buffer). -/
  completes : Option Label → Option Nat := fun _ => none
/-- A run of `M` from `s` to `t`: its labels, each with the state it is taken in. -/
inductive Path (M : Impl) : M.State → List (M.State × Option M.Label) → M.State → Prop
  /-- The empty run. -/
  | nil (s : M.State) : Path M s [] s
  /-- One step, then a run. -/
  | cons {s u t : M.State} {l : Option M.Label} {tr : List (M.State × Option M.Label)} :
      M.step s l u → Path M u tr t → Path M s ((s, l) :: tr) t
/-- Context `c` is at the end of a unit in `t`: every step it can take there is visible. -/
def Done (M : Impl) (c : Nat) (t : M.State) : Prop :=
  ∀ l u, M.step t l u → M.actor l = some c → M.visible l = true
/-- The units of a run are whole. A unit of `c` is a visible step of `c` with the hidden steps of `c` up to its next
    visible one. If a hidden step of `c` and a step of somebody else, before or after it, touch one word, then between
    the two lies a visible step of `c` or the end of `c`: a word passes to or from a unit only across a visible step,
    so nobody touches the words of a unit's hidden steps inside it, however many contexts alternate with it. -/
def WholeUnits (M : Impl) (tr : List (M.State × Option M.Label)) : Prop :=
  ∀ (c i j a : Nat) (x y : M.State × Option M.Label), tr[i]? = some x → tr[j]? = some y →
    M.actor x.2 = some c → M.visible x.2 = false → M.actor y.2 ≠ some c → M.completes y.2 ≠ some c →
    M.touches x.1 x.2 a = true → M.touches y.1 y.2 a = true →
    ∃ k z, tr[k]? = some z ∧ (i < k ∧ k < j ∨ j < k ∧ k < i) ∧
      (M.actor z.2 = some c ∧ M.visible z.2 = true ∨ M.ends z.2 c = true)
/-- A run ending Done everywhere, with a two-step unit: an invisible step of `c`, then a visible step of `c`. -/
def RunWithUnit (M : Impl) (s : M.State) : Prop :=
  ∃ pre x y post t c, Path M s (pre ++ x :: y :: post) t ∧ M.actor x.2 = some c ∧ M.visible x.2 = false ∧
    ¬ Done M c y.1 ∧ M.actor y.2 = some c ∧ M.visible y.2 = true ∧ ∀ c, Done M c t
/-- `M` refines the ideal run from `s`: every run, wherever it stops, has whole units. Its hidden steps can then be
    taken together with the visible step before them, since no step in between touches their words
    (`whole_contiguous` in `Proofs/Ideal/Whole`). -/
def RefinesIdeal (M : Impl) (s : M.State) : Prop := ∀ tr t, Path M s tr t → WholeUnits M tr
end Gabbro.Core.IdealRun
