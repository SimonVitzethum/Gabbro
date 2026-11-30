module

public import Core.Ast.LowLevel.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Exec.DeviceCoherence

open Gabbro.Core.Text

/-- The declared cache-coherence behaviour of a device (LOW-LEVEL-SYNTAX-PLAN
    §4.6 and §4.13). Generated cache maintenance follows this declaration; a
    program never writes a maintenance instruction itself. -/
inductive CoherenceMode where
  | coherent
  | nonCoherent
  deriving DecidableEq

/-- What a device holds across system suspend (LOW-LEVEL-SYNTAX-PLAN §4.13):
    retained, lost or unknown. A lost or unknown value enters the `reset`
    typestate before the device can be used again. -/
inductive SuspendRetention where
  | retained
  | lost
  | unknown
  deriving DecidableEq

/-- Inventory L2.7: a device coherence and suspend-state declaration. -/
inductive DeviceCoherenceForm where
  | coherenceDecl
  deriving DecidableEq

/-- The device, its declared coherence, its suspend retention and the refusal
    handler are named by the arrival scope. -/
inductive DeviceCoherenceTree : DeviceCoherenceForm → Type where
  | coherenceDecl (device : Identifier) (mode : CoherenceMode)
      (retention : SuspendRetention) (elseHandler : Identifier) :
      DeviceCoherenceTree .coherenceDecl

def coherenceModeKeyword : CoherenceMode → Token
  | .coherent => keyword "coherent"
  | .nonCoherent => keyword "non_coherent"

def retentionKeyword : SuspendRetention → Token
  | .retained => keyword "retained"
  | .lost => keyword "lost"
  | .unknown => keyword "unknown"

def coherenceModePrint : CoherenceMode → PrintedToken
  | .coherent => lowWord 'c' "oherent"
  | .nonCoherent => lowWord 'n' "on_coherent"

def retentionPrint : SuspendRetention → PrintedToken
  | .retained => lowWord 'r' "etained"
  | .lost => lowWord 'l' "ost"
  | .unknown => lowWord 'u' "nknown"

def DeviceCoherenceTree.printPieces : DeviceCoherenceTree form → List PrintedToken
  | .coherenceDecl device mode retention elseHandler =>
      [lowWord 'd' "evice", device.print, lowWord 'c' "oherence", coherenceModePrint mode,
        lowWord 's' "uspend", retentionPrint retention, lowWord 'e' "lse", elseHandler.print,
        printSemicolon]

def DeviceCoherenceTree.production : DeviceCoherenceTree form → List Token → Prop
  | .coherenceDecl device mode retention elseHandler => fun tokens =>
      tokens = [keyword "device", .word device.val, keyword "coherence", coherenceModeKeyword mode,
        keyword "suspend", retentionKeyword retention, keyword "else", .word elseHandler.val,
        semicolon]

def CoherenceParse (text : RawText) (tree : DeviceCoherenceTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : DeviceCoherenceTree form) => tree.production tokens))
    text tree

def DeviceCoherenceTree.print (tree : DeviceCoherenceTree form) : RawText :=
  PrintedToken.render tree.printPieces

theorem coherenceLowWord_value {head : Char} {tail : String}
    (first : isNameStart head) (others : ∀ c ∈ tail.toList, isNamePart c) :
    (lowWord head tail first others).value = .word (head :: tail.toList) := rfl

theorem coherenceIdentifier_print_value (name : Identifier) : name.print.value = .word name.val := rfl

theorem coherenceSemicolon_value : printSemicolon.value = semicolon := by rfl

theorem coherence_production_print (tree : DeviceCoherenceTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | coherenceDecl device mode retention elseHandler =>
      cases mode <;> cases retention <;>
        simp only [DeviceCoherenceTree.production, DeviceCoherenceTree.printPieces,
          coherenceModeKeyword, coherenceModePrint, retentionKeyword, retentionPrint,
          coherenceLowWord_value, coherenceIdentifier_print_value, coherenceSemicolon_value,
          keyword, String.reduceToList, List.map_cons, List.map_nil]

end Gabbro.Core.Ast.LowLevel.Exec.DeviceCoherence
