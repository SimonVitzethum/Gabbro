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

/-- A vCPU name resolves to an identity in the VM that declared it. -/
structure GuestScope where
  memory : MemScope
  vcpuNames : List (Identifier × Nat × Nat)

def GuestTree.printPieces : GuestTree → List PrintedToken
  | .enterVm vm vcpu =>
    [lowWord 'e' "nter", lowWord 'v' "m", vm.print, lowWord 'v' "cpu", vcpu.print]
  | .injectInterrupt vector vm vcpu =>
    [lowWord 'i' "nject", lowWord 'i' "nterrupt", printInteger vector.toNat,
      lowWord 'i' "nto", lowWord 'v' "m", vm.print, lowWord 'v' "cpu", vcpu.print]

def GuestTree.production : GuestTree → List Token → Prop
  | .enterVm vm vcpu => fun tokens =>
    tokens = [keyword "enter", keyword "vm", .word vm.val, keyword "vcpu", .word vcpu.val]
  | .injectInterrupt vector vm vcpu => fun tokens =>
    tokens = [keyword "inject", keyword "interrupt", .natural vector.toNat,
      keyword "into", keyword "vm", .word vm.val, keyword "vcpu", .word vcpu.val]

def GuestTree.print (tree : GuestTree) : RawText := PrintedToken.render tree.printPieces

def guestSyntax : Text.Syntax GuestTree where
  reads := fun tokens tree => tree.production tokens
  unique := by
    intro tokens first second left right
    cases first <;> cases second
    · have equal := left.symm.trans right
      simp only [List.cons.injEq, Token.word.injEq, true_and, and_true] at equal
      exact congrArg₂ GuestTree.enterVm (Subtype.ext equal.1) (Subtype.ext equal.2)
    · have different := (List.cons.inj (left.symm.trans right)).1
      cases Token.word.inj different
    · have different := (List.cons.inj (left.symm.trans right)).1
      cases Token.word.inj different
    · have equal := left.symm.trans right
      simp only [List.cons.injEq, Token.word.injEq, Token.natural.injEq, true_and, and_true] at equal
      obtain ⟨vector, vm, cpu⟩ := equal
      cases UInt32.toNat_inj.mp vector
      cases Subtype.ext vm
      cases Subtype.ext cpu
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
