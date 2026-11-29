module

public import Core.Ast.LowLevel.Mem.Enter.Program
public import Core.Ast.LowLevel.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Text

/-- The names denote a VM and a vCPU value previously bound by a declaration. -/
inductive GuestTree where
  | enterVm (vm vcpu : Identifier)
  | injectInterrupt (vector : UInt32) (vm vcpu : Identifier)
  | copyVm (direction : GuestCopyDirection) (vm : Identifier) (guestAddress count : Nat)
      (buffer fault : Identifier)

/-- A vCPU name resolves to an identity in the VM that declared it. -/
structure GuestScope where
  memory : MemScope
  vcpuNames : List (Identifier × Nat × Nat)
  faultTargets : List (Identifier × Nat) := []

def GuestCopyDirection.printDirection : GuestCopyDirection → PrintedToken
  | .fromGuest => lowWord 'f' "rom"
  | .toGuest => lowWord 't' "o"

def GuestCopyDirection.printBufferMarker : GuestCopyDirection → PrintedToken
  | .fromGuest => lowWord 'i' "nto"
  | .toGuest => lowWord 'f' "rom"

def GuestTree.printPieces : GuestTree → List PrintedToken
  | .enterVm vm vcpu =>
    [lowWord 'e' "nter", lowWord 'v' "m", vm.print, lowWord 'v' "cpu", vcpu.print]
  | .injectInterrupt vector vm vcpu =>
    [lowWord 'i' "nject", lowWord 'i' "nterrupt", printInteger vector.toNat,
      lowWord 'i' "nto", lowWord 'v' "m", vm.print, lowWord 'v' "cpu", vcpu.print]
  | .copyVm direction vm guestAddress count buffer fault =>
    [lowWord 'c' "opy", direction.printDirection, lowWord 'v' "m", vm.print,
      printOpen, printInteger guestAddress, printComma, printInteger count, printClose,
      direction.printBufferMarker, buffer.print, lowWord 'e' "lse", fault.print]

def GuestTree.production : GuestTree → List Token → Prop
  | .enterVm vm vcpu => fun tokens =>
    tokens = [keyword "enter", keyword "vm", .word vm.val, keyword "vcpu", .word vcpu.val]
  | .injectInterrupt vector vm vcpu => fun tokens =>
    tokens = [keyword "inject", keyword "interrupt", .natural vector.toNat,
      keyword "into", keyword "vm", .word vm.val, keyword "vcpu", .word vcpu.val]
  | .copyVm direction vm guestAddress count buffer fault => fun tokens =>
    tokens = [keyword "copy", direction.printDirection.value, keyword "vm", .word vm.val,
      openParen, .natural guestAddress, comma, .natural count, closeParen,
      direction.printBufferMarker.value, .word buffer.val, keyword "else", .word fault.val]

def GuestTree.print (tree : GuestTree) : RawText := PrintedToken.render tree.printPieces

def guestSyntax : Text.Syntax GuestTree where
  reads := fun tokens tree => tree.production tokens
  unique := by
    intro tokens first second left right
    cases first with
    | enterVm firstVm firstCpu =>
      cases second with
      | enterVm secondVm secondCpu =>
        have equal := left.symm.trans right
        simp only [List.cons.injEq, Token.word.injEq, true_and, and_true] at equal
        exact congrArg₂ GuestTree.enterVm (Subtype.ext equal.1) (Subtype.ext equal.2)
      | injectInterrupt _ _ _ | copyVm _ _ _ _ _ _ =>
        cases Token.word.inj (List.cons.inj (left.symm.trans right)).1
    | injectInterrupt firstVector firstVm firstCpu =>
      cases second with
      | enterVm _ _ | copyVm _ _ _ _ _ _ =>
        cases Token.word.inj (List.cons.inj (left.symm.trans right)).1
      | injectInterrupt secondVector secondVm secondCpu =>
        have equal := left.symm.trans right
        simp only [List.cons.injEq, Token.word.injEq, Token.natural.injEq, true_and, and_true] at equal
        obtain ⟨vector, vm, cpu⟩ := equal
        cases UInt32.toNat_inj.mp vector
        cases Subtype.ext vm
        cases Subtype.ext cpu
        rfl
    | copyVm firstDirection firstVm firstAddress firstCount firstBuffer firstFault =>
      cases second with
      | enterVm _ _ | injectInterrupt _ _ _ =>
        cases Token.word.inj (List.cons.inj (left.symm.trans right)).1
      | copyVm secondDirection secondVm secondAddress secondCount secondBuffer secondFault =>
        have equal := left.symm.trans right
        have tag : firstDirection.printDirection.value = secondDirection.printDirection.value :=
          (List.cons.inj (List.cons.inj equal).2).1
        have direction : firstDirection = secondDirection := by
          cases firstDirection <;> cases secondDirection <;> first | rfl | cases Token.word.inj tag
        subst secondDirection
        simp only [List.cons.injEq, Token.word.injEq, Token.natural.injEq, true_and, and_true] at equal
        obtain ⟨vm, address, count, buffer, fault⟩ := equal
        cases Subtype.ext vm
        cases address
        cases count
        cases Subtype.ext buffer
        cases Subtype.ext fault
        rfl
  printPieces := GuestTree.printPieces
  reads_print := by
    intro tree
    cases tree <;> rfl

def GuestParse (text : RawText) (tree : GuestTree) : Prop :=
  Text.Parse guestSyntax.grammar text tree

def elaborateGuest (scope : GuestScope) : GuestTree → Option GuestInstruction
  | .enterVm vm vcpu => do
    let vmId ← scope.memory.slotVm vm
    let (_, _, id) ← scope.vcpuNames.find? (fun row => row.1.val == vcpu.val && row.2.1 == vmId)
    some (.enterVm vmId id)
  | .injectInterrupt vector vm vcpu => do
    let vmId ← scope.memory.slotVm vm
    let (_, _, id) ← scope.vcpuNames.find? (fun row => row.1.val == vcpu.val && row.2.1 == vmId)
    some (.injectInterrupt vmId id vector)
  | .copyVm direction vm guestAddress count buffer fault => do
    let vmId ← scope.memory.slotVm vm
    let bufferId ← scope.memory.slotRegion buffer
    let (_, faultPc) ← scope.faultTargets.find? (fun row => row.1.val == fault.val)
    some (.copyVm ⟨direction, vmId, guestAddress, count, bufferId, 0, faultPc⟩)

def GuestParseAussage : Prop :=
  ∀ (tree : GuestTree) (text : RawText), GuestParse text tree ↔
    ∃ pieces, Lexed text pieces ∧ tree.production (canonicalTokens pieces)

def GuestPrintAussage : Prop :=
  ∀ (tree : GuestTree), GuestParse tree.print tree

theorem guestParse : GuestParseAussage := by
  intro tree text
  exact guestSyntax.parse_iff

theorem guestPrint : GuestPrintAussage := guestSyntax.parse_print

end Gabbro.Core.Ast.LowLevel
