module

public import Core.Ast.LowLevel.Mem.Enter.Facts
public import Core.Ast.Variant.Values
public import Core.Ast.Semantik.Runtime.Befehl
import Core.Ast.Semantik.Runtime.ValueCoercion

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Semantik Text

/-- The tags are ordinary variants. The two control tags retain the class-only
    outcomes of the unit, including mandatory exits on host control resources. -/
inductive VmExitPattern where
  | memoryFault
  | portIo
  | systemRegister
  | hypercall
  | externalInterrupt
  | halt
  | shutdown
  | interruptWindow
  | mandatoryControl
  | intercepted
  deriving DecidableEq

def VmExitPattern.all : List VmExitPattern :=
  [.memoryFault, .portIo, .systemRegister, .hypercall, .externalInterrupt, .halt,
    .shutdown, .interruptWindow, .mandatoryControl, .intercepted]

def VmExitPattern.index : VmExitPattern → Fin VmExitPattern.all.length
  | .memoryFault => ⟨0, by change 0 < 10; omega⟩
  | .portIo => ⟨1, by change 1 < 10; omega⟩
  | .systemRegister => ⟨2, by change 2 < 10; omega⟩
  | .hypercall => ⟨3, by change 3 < 10; omega⟩
  | .externalInterrupt => ⟨4, by change 4 < 10; omega⟩
  | .halt => ⟨5, by change 5 < 10; omega⟩
  | .shutdown => ⟨6, by change 6 < 10; omega⟩
  | .interruptWindow => ⟨7, by change 7 < 10; omega⟩
  | .mandatoryControl => ⟨8, by change 8 < 10; omega⟩
  | .intercepted => ⟨9, by change 9 < 10; omega⟩

def VmExitPattern.spelling : VmExitPattern → Char × String
  | .memoryFault => ('m', "emory_fault")
  | .portIo => ('i', "o")
  | .systemRegister => ('s', "ystem_register")
  | .hypercall => ('h', "ypercall")
  | .externalInterrupt => ('e', "xternal_interrupt")
  | .halt => ('h', "alt")
  | .shutdown => ('s', "hutdown")
  | .interruptWindow => ('i', "nterrupt_window")
  | .mandatoryControl => ('m', "andatory_control")
  | .intercepted => ('i', "ntercepted")

def exitIdentifier (first : Char) (tail : List Char) (initial : 'a' ≤ first ∧ first ≤ 'z')
    (rest : tail.all (fun c => decide ('a' ≤ c ∧ c ≤ 'z') || c == '_') = true) : Identifier :=
  ⟨first :: tail, first, tail, rfl, .inl (.inl initial), fun c member => by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp rest c member) with letter | underline
    · exact .inl (.inl (.inl (decide_eq_true_eq.mp letter)))
    · exact .inl (.inr (beq_iff_eq.mp underline))⟩

def VmExitPattern.identifier (tag : VmExitPattern) : Identifier :=
  exitIdentifier tag.spelling.1 tag.spelling.2.toList
    (by cases tag <;> decide) (by
      cases tag <;>
        simp only [VmExitPattern.spelling, String.reduceToList, List.all_cons, List.all_nil] <;> rfl)

def vmExitName : Identifier :=
  exitIdentifier 'v' "m_exit".toList (by decide) (by
    simp only [String.reduceToList, List.all_cons, List.all_nil] <;> rfl)

def exitWordType (bound : Nat) : Ty .value := .int 0 ((bound : Int) - 1)

def exitWord (word : Fin bound) : Wert (exitWordType bound) := by
  have below : (word.val : Int) < (bound : Int) := by exact_mod_cast word.isLt
  exact ⟨word.val, Int.ofNat_nonneg _, by omega⟩

def VmExitPattern.payloadType : VmExitPattern → Option (Ty .value)
  | .memoryFault => some (tupleType [exitWordType (2 ^ 64), exitWordType 3, exitWordType 3])
  | .portIo => some (tupleType [exitWordType (2 ^ 64), exitWordType (2 ^ 8), .bool])
  | .systemRegister => some (tupleType [exitWordType (2 ^ 64), .bool])
  | .hypercall => some (tupleType [exitWordType 33, .array (exitWordType (2 ^ 64)) 32])
  | .mandatoryControl => some (tupleType [exitWordType 5, exitWordType (2 ^ 64)])
  | .intercepted => some (tupleType [exitWordType 4, exitWordType (2 ^ 64)])
  | .externalInterrupt | .halt | .shutdown | .interruptWindow => none

def vmExitLabels : List Identifier := VmExitPattern.all.map VmExitPattern.identifier

def vmExitPayloads : List (Option (Ty .value)) := VmExitPattern.all.map VmExitPattern.payloadType

def vmExitType : Ty .value := variantValueType vmExitName.val vmExitLabels vmExitPayloads

def vmExitDeclaration : Binding :=
  ⟨vmExitName, variantSchemaType vmExitName.val vmExitLabels vmExitPayloads, false, true, false⟩

theorem VmExitPattern.payload_at (tag : VmExitPattern) :
    vmExitPayloads[tag.index.val]? = some tag.payloadType := by cases tag <;> rfl

def VmExitPattern.payloadIndex (tag : VmExitPattern) : Fin vmExitPayloads.length :=
  ⟨tag.index.val, by simpa only [vmExitPayloads, List.length_map] using tag.index.isLt⟩

theorem VmExitPattern.payload_get (tag : VmExitPattern) :
    vmExitPayloads.get tag.payloadIndex = tag.payloadType := by cases tag <;> rfl

def exitDirectionValue : VirtDirection → Bool
  | .read => false
  | .write => true

def exitMemoryRight : Speicherdienst → Fin 3
  | .read => 0
  | .write => 1
  | .execute => 2

def exitMemoryReason : MmuFehler → Fin 3
  | .address => 0
  | .absent => 1
  | .rights => 2

def mandatoryExitCode : VirtHostAccess → Fin 5
  | .translationControl => 0
  | .virtualizationControl => 1
  | .interruptController => 2
  | .ungrantedPort _ => 3
  | .ungrantedRegister _ => 4

def interceptedExitCode : VirtIntercept → Fin 4
  | .port _ => 0
  | .systemRegister _ => 1
  | .halt => 2
  | .hypercall => 3

def exitArguments (source : VirtHypercallArguments) :
    Wert (tupleType [exitWordType 33, .array (exitWordType (2 ^ 64)) 32]) :=
  ⟨exitWord source.count, Vector.ofFn (fun index =>
    exitWord (if within : index.val < source.count.val then source.word ⟨index.val, within⟩ else 0).toFin), ()⟩

/-- The payload retains the exact reported words, with a count for the architecturally
    supplied part of the hypercall register block. -/
structure VmExitArm where
  pattern : VmExitPattern
  value : Wert (pattern.payloadType.getD .productEnd)

def VirtExit.arm : (exit : VirtExit) → exit.WordSized → VmExitArm
  | .memoryFault address right reason, sized =>
    ⟨.memoryFault, exitWord ⟨address, sized⟩, exitWord (exitMemoryRight right),
      exitWord (exitMemoryReason reason), ()⟩
  | .portIo port width direction, _ =>
    ⟨.portIo, exitWord port.toFin, exitWord width.toFin, exitDirectionValue direction, ()⟩
  | .systemRegister register direction, _ =>
    ⟨.systemRegister, exitWord register.toFin, exitDirectionValue direction, ()⟩
  | .hypercall arguments, _ => ⟨.hypercall, exitArguments arguments⟩
  | .externalInterrupt, _ => ⟨.externalInterrupt, ()⟩
  | .requested .halt, _ => ⟨.halt, ()⟩
  | .shutdown, _ => ⟨.shutdown, ()⟩
  | .interruptWindow, _ => ⟨.interruptWindow, ()⟩
  | .mandatory access, sized =>
    ⟨.mandatoryControl, exitWord (mandatoryExitCode access),
      exitWord ⟨(VirtExit.mandatory access).logicalWord, sized⟩, ()⟩
  | .requested operation, sized =>
    ⟨.intercepted, exitWord (interceptedExitCode operation),
      exitWord ⟨(VirtExit.requested operation).logicalWord, sized⟩, ()⟩

def VmExitArm.pack (arm : VmExitArm) : Wert vmExitType :=
  variantInject vmExitPayloads arm.pattern.payloadIndex
    (cast (congrArg (fun ty : Option (Ty .value) => Wert (ty.getD .productEnd))
      arm.pattern.payload_get.symm) arm.value)

def vmExitValue (exit : VirtExit) (sized : exit.WordSized) : Wert vmExitType :=
  (VirtExit.arm exit sized).pack

def VmExitDispatchAussage : Prop :=
  ∀ (exit : VirtExit) (sized : exit.WordSized),
    let arm := VirtExit.arm exit sized
    variantCase vmExitPayloads (vmExitValue exit sized) =
      (arm.pattern.index.val, variantPayload arm.pattern.payloadType arm.value)

theorem vmExitDispatch : VmExitDispatchAussage := by
  intro exit sized
  have dispatch (arm : VmExitArm) :
      variantCase vmExitPayloads arm.pack =
        (arm.pattern.index.val, variantPayload arm.pattern.payloadType arm.value) := by
    rcases arm with ⟨tag, payload⟩
    cases tag <;> unfold VmExitArm.pack <;> rw [variantCase_inject] <;> rfl
  exact dispatch (VirtExit.arm exit sized)

instance (exit : VirtExit) : Decidable exit.WordSized :=
  inferInstanceAs (Decidable (exit.logicalWord < 2 ^ 64))

/-- The typed exit value is handed to the ordinary source frame as one temporary.
    Source matching keeps its normal tags, payload binding and branch offsets. -/
def bindVmExit (slot : Nat) (guest : MemFrame) (frame : Rahmen) : Option Rahmen := do
  let .vmExit exit ← guest.result | none
  if sized : exit.WordSized then
    let value : Dynamisch := ⟨vmExitType, vmExitValue exit sized⟩
    some { frame with temp := Function.update frame.temp slot (some value) }
  else none

def VmExitGenericMatchAussage : Prop :=
  ∀ slot (guest : MemFrame) (frame : Rahmen) (exit : VirtExit) (sized : exit.WordSized)
    (branches : List (Nat × Bool)) offset bind,
    let arm := VirtExit.arm exit sized
    guest.result = some (.vmExit exit) →
    branches[arm.pattern.index.val]? = some (offset, bind) →
    ∃ bound, bindVmExit slot guest frame = some bound ∧
      bound.temp slot = some ⟨vmExitType, vmExitValue exit sized⟩ ∧
      (Befehl.waehleVariante slot vmExitName.val vmExitLabels vmExitPayloads branches).auswerten bound =
        { bound with
          pc := frame.pc + offset
          lokale := if bind then variantPayload arm.pattern.payloadType arm.value :: frame.lokale
            else frame.lokale }

theorem vmExitGenericMatch : VmExitGenericMatchAussage := by
  intro slot guest frame exit sized branches offset bind arm result branch
  let value : Dynamisch := ⟨vmExitType, vmExitValue exit sized⟩
  let bound : Rahmen := { frame with temp := Function.update frame.temp slot (some value) }
  have temp : bound.temp slot = some ⟨vmExitType, vmExitValue exit sized⟩ := by
    simp only [bound, Function.update_self, value]
  have typed : (bound.temp slot).bind (wertAls (variantValueType vmExitName.val vmExitLabels vmExitPayloads)) =
      some (vmExitValue exit sized) := by
    change (bound.temp slot).bind (wertAls vmExitType) = _
    rw [temp, Option.bind_some]
    exact wertAls_selbst (type := vmExitType) (vmExitValue exit sized)
  refine ⟨bound, ?_, temp, ?_⟩
  · simp only [bindVmExit, result, Option.bind_eq_bind, Option.bind_some, dif_pos sized, bound, value]
  · have dispatch := vmExitDispatch exit sized
    change branches[(VirtExit.arm exit sized).pattern.index.val]? = some (offset, bind) at branch
    simp only [Befehl.auswerten, typed, dispatch, branch, bound]
    rfl

end Gabbro.Core.Ast.LowLevel
