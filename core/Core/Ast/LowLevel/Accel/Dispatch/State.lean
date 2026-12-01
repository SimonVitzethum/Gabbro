module

public import Core.Ast.LowLevel.Accel.Dispatch.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelDispatch

open Gabbro.Core.Text

/-- A compiled kernel code value and a typed argument record. Both carry the
    kernel identity and the dispatch layout; neither carries an address. -/
structure AccelTypedValue where
  kernel : Nat
  layout : Nat
  deriving DecidableEq, Repr

/-- One queue entry: the device, the paired code and arguments, and the fence
    value that signals completion. -/
structure DispatchEntry where
  device : Nat
  code : AccelTypedValue
  args : AccelTypedValue
  fence : Nat
  deriving DecidableEq, Repr

/-- The neutral accelerator queue frame. `layout` is the dispatch layout of the
    selected catalogue row; `completionAnswer` and `budget` are supplied by the
    arrival contract, never written by the program. `residentGroups` is the row's
    residency answer for cooperative launches: how many groups of the grid are
    resident at once; `cooperative` records that the dispatched kernel was
    launched cooperatively. -/
structure AccelDispatchState where
  pc : Nat := 0
  devices : List Nat := []
  layout : Nat := 2
  codes : List AccelTypedValue := []
  argumentRecords : List AccelTypedValue := []
  submitted : List DispatchEntry := []
  completed : List DispatchEntry := []
  fenceValue : Nat := 0
  completionAnswer : Bool := false
  budget : Nat := 0
  residentGroups : Nat := 0
  cooperative : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Resolve the code and argument slots of one submission. -/
def typedPair (s : AccelDispatchState) (code args : Nat) :
    Option (AccelTypedValue × AccelTypedValue) :=
  match s.codes[code]?, s.argumentRecords[args]? with
  | some c, some a => some (c, a)
  | _, _ => none

/-- A packet is typed when code and arguments name the same kernel and both
    carry the row's dispatch layout. -/
def typedEntry (layout : Nat) (entry : DispatchEntry) : Prop :=
  entry.code.kernel = entry.args.kernel ∧
  entry.code.layout = layout ∧ entry.args.layout = layout

/-- The checker's decision: the device is held, both values exist, and their
    kernel identities and layouts agree with the row. -/
def dispatchAdmissible (s : AccelDispatchState) (device code args : Nat) : Bool :=
  match typedPair s code args with
  | none => false
  | some (c, a) =>
      decide (s.devices.contains device = true ∧ c.kernel = a.kernel ∧
        c.layout = s.layout ∧ a.layout = s.layout)

theorem typedPair_getD {s : AccelDispatchState} {code args : Nat} {c a : AccelTypedValue}
    (h : typedPair s code args = some (c, a)) :
    s.codes[code]?.getD ⟨0, 0⟩ = c ∧ s.argumentRecords[args]?.getD ⟨0, 0⟩ = a := by
  unfold typedPair at h
  cases hc : s.codes[code]? with
  | none =>
      simp only [hc] at h
      cases h
  | some c' =>
      cases ha : s.argumentRecords[args]? with
      | none =>
          simp only [hc, ha] at h
          cases h
      | some a' =>
          simp only [hc, ha] at h
          cases h
          exact ⟨rfl, rfl⟩

theorem dispatchAdmissible_iff (s : AccelDispatchState) (device code args : Nat) :
    dispatchAdmissible s device code args = true ↔
      ∃ c a, typedPair s code args = some (c, a) ∧
        s.devices.contains device = true ∧ c.kernel = a.kernel ∧
        c.layout = s.layout ∧ a.layout = s.layout := by
  unfold dispatchAdmissible
  cases hpair : typedPair s code args with
  | none =>
      constructor
      · intro h
        cases h
      · rintro ⟨_, _, h, _⟩
        cases h
  | some pair =>
      rcases pair with ⟨c, a⟩
      simp only [hpair, decide_eq_true_eq]
      constructor
      · rintro ⟨hdev, hkernel, hcode, hargs⟩
        exact ⟨c, a, rfl, hdev, hkernel, hcode, hargs⟩
      · rintro ⟨c', a', hp, hdev, hkernel, hcode, hargs⟩
        cases hp
        exact ⟨hdev, hkernel, hcode, hargs⟩

end Gabbro.Core.Ast.LowLevel.AccelDispatch
