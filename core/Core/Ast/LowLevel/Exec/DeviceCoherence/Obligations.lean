module

public import Core.Ast.LowLevel.Exec.DeviceCoherence.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Exec.DeviceCoherence

open Gabbro.Core.Text

/-- Every coherence declaration prints to exactly its canonical token production. -/
def CoherencePrintAussage : Prop :=
  ∀ (form : DeviceCoherenceForm) (tree : DeviceCoherenceTree form),
    tree.production (tree.printPieces.map PrintedToken.value)

/-- Scope resolution never invents a device or handler: every elaborated
    declaration is exactly the names looked up in the arrival scope, with the
    closed mode and retention read from the tree. -/
def CoherenceElaborateAussage : Prop :=
  ∀ (form : DeviceCoherenceForm) (tree : DeviceCoherenceTree form) (scope : CoherenceScope)
    (op : CoherenceInstruction),
    elaborateCoherence scope tree = some op → CoherenceElaborationResult tree scope op

/-- The checker decision is sound and complete for its written conditions. -/
def CoherenceAdmissibleAussage : Prop :=
  (∀ s device, coherenceAdmissible s device = true →
      s.devices.contains device = true ∧ declaredCoherence s device = none) ∧
  (∀ s device, s.devices.contains device = true ∧ declaredCoherence s device = none →
      coherenceAdmissible s device = true)

/-- A refused declaration takes the else channel with an unchanged frame. It is
    neither a warning nor a halt. -/
def CoherenceElseAussage : Prop :=
  ∀ s device mode retention handler,
    coherenceAdmissible s device = false →
      evaluateCoherence s device mode retention handler = some (s, .elseDecl handler)

/-- An admitted declaration records its mode and retention, generates maintenance
    exactly for a coherent device, and advances the program point. -/
def CoherenceDeclaredAussage : Prop :=
  ∀ s device mode retention handler,
    coherenceAdmissible s device = true →
      evaluateCoherence s device mode retention handler =
        some ({ s with
          pc := s.pc + 1,
          declarations := (device, mode, retention) :: s.declarations,
          maintained := match mode with
            | .coherent => device :: s.maintained
            | .nonCoherent => s.maintained }, .declared mode retention)

/-- The held devices are authority bound to the frame: a declaration cannot
    change them in either channel. -/
def CoherenceFrameAussage : Prop :=
  ∀ s device mode retention handler outcome,
    evaluateCoherence s device mode retention handler = some outcome →
      outcome.1.devices = s.devices

/-- A non-degenerate instance: an admissible declaration of a coherent device
    with retained suspend state reaches the else-free declared channel. No
    compiler run and no witness program is involved. -/
def CoherenceSatisfiableAussage : Prop :=
  ∃ op s outcome,
    op = .declare 0 .coherent .retained 0 ∧
    CoherenceInstruction.evaluate op s = some outcome ∧
    outcome.2 = .declared .coherent .retained

/-- The complete proved statement of the single L2.7 form. -/
def CoherenceDeclAussage : Prop :=
  CoherencePrintAussage ∧ CoherenceElaborateAussage ∧ CoherenceSatisfiableAussage

/-- The complete proved packet of the L2.7 family. -/
def DeviceCoherenceAussage : Prop :=
  CoherenceDeclAussage ∧ CoherenceAdmissibleAussage ∧ CoherenceElseAussage ∧
    CoherenceDeclaredAussage ∧ CoherenceFrameAussage

end Gabbro.Core.Ast.LowLevel.Exec.DeviceCoherence
