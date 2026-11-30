module

public import Core.Ast.LowLevel.Exec.CodeIn.Proofs
public import Core.Ast.LowLevel.Exec.Image.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.CodeIn

open Gabbro.Core.Text Gabbro.Core.Ast.LowLevel.ModuleLoad

/-- The executability fragment of machine G for a placement. Published code authorities are the
    vocabulary of Exec/Image's `make executable`: an authority with `executable = true` lets the
    machine run the item's code from its entry. Open writable aliases are recorded separately, so
    W^X can be stated as a condition of the machine state. -/
structure CodeExecMachine where
  held : List Nat := []
  states : List Nat := []
  writable : List Nat := []
  authorities : List CodeAuthority := []
  deriving DecidableEq

/-- An item is executable in the machine exactly when a published executable authority covers it. -/
def CodeExecMachine.executable (m : CodeExecMachine) (code : Nat) : Prop :=
  ∃ a ∈ m.authorities, a.region.base = code ∧ a.executable = true

/-- An item is writable in the machine exactly when an open writable alias covers it. -/
def CodeExecMachine.writableCode (m : CodeExecMachine) (code : Nat) : Prop :=
  code ∈ m.writable

/-- W^X: no item is both writable and executable. -/
def CodeExecMachine.wx (m : CodeExecMachine) : Prop :=
  ∀ code, CodeExecMachine.writableCode m code → CodeExecMachine.executable m code → False

/-- The machine effect of placing `code` in state `state`: publish a read-only executable authority
    and revoke every writable alias of the item. This is the machine-level counterpart of a
    successful `make executable`; it is defined without reference to the placement step. -/
def CodeExecMachine.place (m : CodeExecMachine) (code state : Nat) : CodeExecMachine :=
  { m with
    writable := m.writable.filter (fun item => item != code)
    authorities := ⟨⟨code, 0⟩, true, true⟩ :: m.authorities }

/-- The machine view of a placement frame. Placed items are the published authorities. The writable
    list comes from the machine's alias table, not from this frame. -/
def CodeExecMachine.of (s : CodeInState) (writable : List Nat) : CodeExecMachine :=
  { held := s.codeItems
    states := s.states
    writable := writable
    authorities := s.placed.map (fun p => ⟨⟨p.1, 0⟩, true, true⟩) }

/-- Connection of the old rfl placement statement to the machine view: after an admitted placement
    the machine's published authorities are the new authority in front of the old ones. -/
theorem codeExecMachine_placed_authorities (s : CodeInState) (code state handler : Nat)
    (hadm : codeInAdmissible s code state = true) (writable : List Nat) :
    (CodeExecMachine.of (evaluateCodeIn s code state handler).1 writable).authorities =
      (⟨⟨code, 0⟩, true, true⟩ : CodeAuthority) ::
        (CodeExecMachine.of s writable).authorities := by
  unfold evaluateCodeIn
  simp only [hadm, Bool.true_eq_false, if_false, CodeExecMachine.of]

/-- Before an admitted placement the item is not executable: the precondition of admissibility is
    that the item is absent from the placed list, hence no published authority covers it. -/
def CodeBeforeNotExecutableAussage : Prop :=
  ∀ (s : CodeInState) (code state : Nat),
    placedIn s code = none →
      ∀ writable, ¬ CodeExecMachine.executable (CodeExecMachine.of s writable) code

theorem codeBeforeNotExecutable : CodeBeforeNotExecutableAussage := by
  intro s code state hnone writable hex
  unfold placedIn at hnone
  cases hfind : s.placed.find? (fun p => p.1 == code) with
  | none =>
      rcases hex with ⟨a, ha, hbase, _⟩
      rcases List.mem_map.mp ha with ⟨p, hp, hfp⟩
      rw [← hfp] at hbase
      have hnp := (List.find?_eq_none.mp hfind) p hp
      rw [hbase, beq_self_eq_true] at hnp
      cases hnp
  | some p =>
      simp only [hfind] at hnone
      cases hnone

/-- After a machine placement the item is executable, because the placement publishes an executable
    authority for it. -/
def CodeAfterExecutableAussage : Prop :=
  ∀ (m : CodeExecMachine) (code state : Nat),
    CodeExecMachine.executable (m.place code state) code

theorem codeAfterExecutable : CodeAfterExecutableAussage := by
  intro m code state
  refine ⟨⟨⟨code, 0⟩, true, true⟩, ?_, rfl, rfl⟩
  simp only [CodeExecMachine.place, List.mem_cons]
  exact Or.inl rfl

/-- A machine placement changes only the placed item: every other item keeps its executable and
    writable status. -/
def CodePlaceFrameAussage : Prop :=
  ∀ (m : CodeExecMachine) (code state other : Nat), other ≠ code →
    (CodeExecMachine.executable (m.place code state) other ↔
        CodeExecMachine.executable m other) ∧
    (CodeExecMachine.writableCode (m.place code state) other ↔
        CodeExecMachine.writableCode m other)

theorem codePlaceFrame : CodePlaceFrameAussage := by
  intro m code state other hne
  constructor
  · constructor
    · intro hex
      rcases hex with ⟨a, ha, habase, haexec⟩
      simp only [CodeExecMachine.place, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact (hne habase.symm).elim
      · exact ⟨a, ha, habase, haexec⟩
    · intro hex
      rcases hex with ⟨a, ha, habase, haexec⟩
      refine ⟨a, ?_, habase, haexec⟩
      simp only [CodeExecMachine.place, List.mem_cons]
      exact Or.inr ha
  · constructor
    · intro hw
      simp only [CodeExecMachine.writableCode, CodeExecMachine.place, List.mem_filter] at hw
      exact hw.1
    · intro hw
      simp only [CodeExecMachine.writableCode, CodeExecMachine.place, List.mem_filter]
      have hneq : (other == code) = false := beq_eq_false_iff_ne.mpr hne
      exact ⟨hw, by simpa only [hneq]⟩

/-- Placement preserves W^X: from a machine with no writable-and-executable item and no writable
    alias for the placed item, the placed machine still has W^X. -/
def CodeWXPreservedAussage : Prop :=
  ∀ (m : CodeExecMachine) (code state : Nat),
    CodeExecMachine.wx m → ¬ CodeExecMachine.writableCode m code →
      CodeExecMachine.wx (m.place code state)

theorem codeWXPreserved : CodeWXPreservedAussage := by
  intro m code state hwx hnowrite other hwrit hexec
  by_cases h : other = code
  · subst other
    have hw : CodeExecMachine.writableCode m code := by
      simp only [CodeExecMachine.writableCode, CodeExecMachine.place, List.mem_filter] at hwrit
      exact hwrit.1
    exact (hnowrite hw).elim
  · have hw := (codePlaceFrame m code state other h).2.mp hwrit
    have he := (codePlaceFrame m code state other h).1.mp hexec
    exact hwx other hw he

/-- A non-degenerate instance of the placement premises: an item held by the frame, not yet placed,
    with a writable alias on a different item, so W^X holds and the placed item has no alias. -/
theorem codeExecMachine_erfuellbar :
    ∃ (s : CodeInState) (code state : Nat) (writable : List Nat),
      placedIn s code = none ∧
      codeInAdmissible s code state = true ∧
      CodeExecMachine.wx (CodeExecMachine.of s writable) ∧
      ¬ CodeExecMachine.writableCode (CodeExecMachine.of s writable) code := by
  refine ⟨{ codeItems := [0], states := [0] }, 0, 0, [1], ?_, ?_, ?_, ?_⟩
  · simp only [placedIn, List.find?_nil]
  · simpa only using codeIn_test_admissible
  · intro k hwk hek
    rcases hek with ⟨a, ha, hbase, _⟩
    simp only [CodeExecMachine.of, List.map_nil, List.not_mem_nil] at ha
    cases ha
  · simp only [CodeExecMachine.writableCode, CodeExecMachine.of, List.mem_singleton]
    decide

/-- The machine-level placement effect: before not executable, after executable, other items
    unchanged and W^X preserved. Every clause is a proposition over machine states. -/
def CodePlacementEffectAussage : Prop :=
  CodeBeforeNotExecutableAussage ∧ CodeAfterExecutableAussage ∧
    CodePlaceFrameAussage ∧ CodeWXPreservedAussage

theorem codePlacementEffect : CodePlacementEffectAussage :=
  ⟨codeBeforeNotExecutable, codeAfterExecutable, codePlaceFrame, codeWXPreserved⟩

end Gabbro.Core.Ast.LowLevel.CodeIn
