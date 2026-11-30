module

public import Core.Ast.LowLevel.Syntax
public import Core.Katalog.Rows.Form

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog

/-- The two arrival worlds of the monitor model (§4.17). Realm is reserved for a later extension and
    never written here. `secure` and `normal` are the TrustZone / M-mode partition of the hart. -/
inductive WorldKind where
  | secure
  | normal
  deriving DecidableEq, Repr

def worldKindToken : WorldKind → Token
  | .secure => keyword "secure"
  | .normal => keyword "normal"

def worldKindPrint : WorldKind → PrintedToken
  | .secure => lowWord 's' "ecure"
  | .normal => lowWord 'n' "ormal"

theorem worldKindPrint_value (w : WorldKind) : (worldKindPrint w).value = worldKindToken w := by
  cases w <;> rfl

/-- Secure-world and monitor forms (§4.17): the monitor execution state and its call entry, the two
    controlled transfers out of the monitor, the physical-memory partition of a world, and a
    firmware environment provided from inside the verified image. Each form carries a mandatory
    `else` handler: no form ever halts on a missing declaration or a refused answer. -/
inductive WorldForm where
  | monitorState
  | monitorCall
  | returnToWorld
  | resumeWorld
  | protectPhysical
  | provideEnvironment
  deriving DecidableEq

inductive WorldTree : WorldForm → Type where
  /-- `state monitor { world secure, width 64 }`: the machine-privilege execution state that owns
      the monitor entry. -/
  | monitorState (name : Identifier) (world : WorldKind) (width : Nat) : WorldTree .monitorState
  /-- `entry monitor_call(call) in secure else refused`: the single declared entry through which
      another world reaches the monitor. -/
  | monitorCall (entry parameter : Identifier) (world : WorldKind)
      (otherwise : Identifier) : WorldTree .monitorCall
  /-- `return to world normal at f(args) else refused`: the generated FIRST entry into a world, not a
      transfer to an arbitrary code item. -/
  | returnToWorld (world : WorldKind) (target : Identifier) (arguments : List Identifier)
      (otherwise : Identifier) : WorldTree .returnToWorld
  /-- `resume world normal with saved else refused`: return from a monitor call into the caller's
      checked saved context. -/
  | resumeWorld (world : WorldKind) (saved : Identifier) (otherwise : Identifier) :
      WorldTree .resumeWorld
  /-- `protect physical r for world secure else refused`: bind a held physical region to one world;
      the checker refuses a binding that overlaps another world's span. -/
  | protectPhysical (region : Identifier) (world : WorldKind) (otherwise : Identifier) :
      WorldTree .protectPhysical
  /-- `provide environment psci abi smc64 contract proved else refused`: firmware written in Gabbro
      implements a named environment whose service contracts are proved inside the image. -/
  | provideEnvironment (name abi contract : Identifier) (otherwise : Identifier) :
      WorldTree .provideEnvironment

def idsPrint : List Identifier → List PrintedToken
  | [] => []
  | [id] => [id.print]
  | id :: next :: rest => id.print :: printComma :: idsPrint (next :: rest)

def idsTokens : List Identifier → List Token
  | [] => []
  | [id] => [.word id.val]
  | id :: next :: rest => .word id.val :: comma :: idsTokens (next :: rest)

def idsPrintTokens (ids : List Identifier) : (idsPrint ids).map PrintedToken.value = idsTokens ids := by
  induction ids with
  | nil => rfl
  | cons id ids ih =>
      cases ids with
      | nil => rfl
      | cons next rest =>
          simp only [idsPrint, idsTokens, List.map_cons, List.map_nil, Identifier.print,
            PrintedToken.unquoted, printPunctuation, printComma, comma, ih]

def WorldTree.printPieces : WorldTree form → List PrintedToken
  | .monitorState name world width =>
      [lowWord 's' "tate", name.print, printOpenBrace, lowWord 'w' "orld", worldKindPrint world,
        printComma, lowWord 'w' "idth", printInteger width, printCloseBrace]
  | .monitorCall entry parameter world otherwise =>
      [lowWord 'e' "ntry", entry.print, lowWord 'm' "onitor_call", printOpen,
        parameter.print, printClose, lowWord 'i' "n", worldKindPrint world,
        lowWord 'e' "lse", otherwise.print]
  | .returnToWorld world target arguments otherwise =>
      [lowWord 'r' "eturn", lowWord 't' "o", lowWord 'w' "orld", worldKindPrint world,
        lowWord 'a' "t", target.print, printOpen] ++ idsPrint arguments ++
      [printClose, lowWord 'e' "lse", otherwise.print]
  | .resumeWorld world saved otherwise =>
      [lowWord 'r' "esume", lowWord 'w' "orld", worldKindPrint world, lowWord 'w' "ith",
        saved.print, lowWord 'e' "lse", otherwise.print]
  | .protectPhysical region world otherwise =>
      [lowWord 'p' "rotect", lowWord 'p' "hysical", region.print, lowWord 'f' "or",
        lowWord 'w' "orld", worldKindPrint world, lowWord 'e' "lse", otherwise.print]
  | .provideEnvironment name abi contract otherwise =>
      [lowWord 'p' "rovide", lowWord 'e' "nvironment", name.print, lowWord 'a' "bi", abi.print,
        lowWord 'c' "ontract", contract.print, lowWord 'e' "lse", otherwise.print]

/-- Exact productions are the value of the printed pieces. Parsing, printing and inversion therefore
    share one definition and need no separate token function. -/
def WorldTree.production : WorldTree form → List Token → Prop
  | tree => fun tokens => tokens = (tree.printPieces.map PrintedToken.value)

def WorldParse (text : RawText) (tree : WorldTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : WorldTree form) => tree.production tokens)) text tree

def WorldTree.print (tree : WorldTree form) : RawText := PrintedToken.render tree.printPieces

def worldOtherwise : WorldTree form → Identifier
  | .monitorState name _ _ => name
  | .monitorCall _ _ _ otherwise => otherwise
  | .returnToWorld _ _ _ otherwise => otherwise
  | .resumeWorld _ _ otherwise => otherwise
  | .protectPhysical _ _ otherwise => otherwise
  | .provideEnvironment _ _ _ otherwise => otherwise

end Gabbro.Core.Ast.LowLevel
