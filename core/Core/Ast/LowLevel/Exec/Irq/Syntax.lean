module

public import Core.Ast.LowLevel.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog

/-- Timer programming of §4.4: an absolute deadline or a relative delay. -/
inductive TimerKind where
  | at
  | after
  deriving DecidableEq

/-- Watchpoint trigger of §4.14. -/
inductive WatchMode where
  | onRead
  | onWrite
  | onReadWrite
  deriving DecidableEq

/-- The two debug trap entries of §4.14. -/
inductive DebugEntryKind where
  | watchpoint
  | breakpoint
  deriving DecidableEq

/-- The execution unit a single-step applies to (§4.14). -/
inductive StepTarget where
  | thread
  | guest
  | virtualCore
  deriving DecidableEq

/-- Neutral performance events of §4.14. Raw events are platform rows. -/
inductive CounterEvent where
  | cycles
  | instructions
  | cacheMisses
  | branchMisses
  deriving DecidableEq

/-- Interrupt, exception, debug and performance forms of §4.4 and §4.14.
    They are machine-level forms of the low-level Exec layer, not source-level
    `Befehl` classes: elaboration of source fragments deliberately emits no
    interrupt-control command, so these never enter `Fragment.QuellklassenRein`. -/
inductive IrqForm where
  | interruptsOff
  | priorityAtLeast
  | sendInterrupt
  | routeLine
  | timerSet
  | watch
  | debugEntry
  | step
  | counterStart
  | perfOverflowEntry
  deriving DecidableEq

/-- Leaves of the interrupt/debug sub-tree. Names resolve through the arrival
    scope; vector, line, core and priority are neutral machine numbers. Every
    form that consults an outside answer carries a mandatory else handler. -/
inductive IrqTree : IrqForm → Type where
  /-- `interrupts off;`: scoped per-core mask, restored by the generated exit frame. -/
  | interruptsOff : IrqTree .interruptsOff
  /-- `priority at least n;`: per-core delivery threshold. -/
  | priorityAtLeast (floor : Nat) : IrqTree .priorityAtLeast
  /-- `send interrupt v to core k;`. -/
  | sendInterrupt (vector core : Nat) : IrqTree .sendInterrupt
  /-- `route line l to core k priority p;`. -/
  | routeLine (line core priority : Nat) : IrqTree .routeLine
  /-- `timer.at(t);` or `timer.after(d);`. -/
  | timerSet (kind : TimerKind) (value : Nat) : IrqTree .timerSet
  /-- `watch(a, n, on write) else h;`. -/
  | watch (address : Identifier) (length : Nat) (mode : WatchMode) (failure : Identifier) :
      IrqTree .watch
  /-- `entry watchpoint name;` or `entry breakpoint name;`. -/
  | debugEntry (name : Identifier) (kind : DebugEntryKind) : IrqTree .debugEntry
  /-- `step thread t;`, `step guest g;` or `step virtual_core v;`. -/
  | step (target : StepTarget) (name : Identifier) : IrqTree .step
  /-- `let d = counter.start(event e) else h;`. -/
  | counterStart (destination : Identifier) (event : CounterEvent) (failure : Identifier) :
      IrqTree .counterStart
  /-- `entry perf_overflow name;`. -/
  | perfOverflowEntry (name : Identifier) : IrqTree .perfOverflowEntry

def timerKindWord : TimerKind → PrintedToken
  | .at => lowWord 'a' "t"
  | .after => lowWord 'a' "fter"

def watchModeWord : WatchMode → PrintedToken
  | .onRead => lowWord 'r' "ead"
  | .onWrite => lowWord 'w' "rite"
  | .onReadWrite => lowWord 'r' "ead_write"

def debugEntryWord : DebugEntryKind → PrintedToken
  | .watchpoint => lowWord 'w' "atchpoint"
  | .breakpoint => lowWord 'b' "reakpoint"

def stepTargetWord : StepTarget → PrintedToken
  | .thread => lowWord 't' "hread"
  | .guest => lowWord 'g' "uest"
  | .virtualCore => lowWord 'v' "irtual_core"

def counterEventWord : CounterEvent → PrintedToken
  | .cycles => lowWord 'c' "ycles"
  | .instructions => lowWord 'i' "nstructions"
  | .cacheMisses => lowWord 'c' "ache_misses"
  | .branchMisses => lowWord 'b' "ranch_misses"

def IrqTree.printPieces : IrqTree form → List PrintedToken
  | .interruptsOff =>
      [lowWord 'i' "nterrupts", lowWord 'o' "ff", printSemicolon]
  | .priorityAtLeast floor =>
      [lowWord 'p' "riority", lowWord 'a' "t", lowWord 'l' "east",
        printInteger floor, printSemicolon]
  | .sendInterrupt vector core =>
      [lowWord 's' "end", lowWord 'i' "nterrupt", printInteger vector,
        lowWord 't' "o", lowWord 'c' "ore", printInteger core, printSemicolon]
  | .routeLine line core priority =>
      [lowWord 'r' "oute", lowWord 'l' "ine", printInteger line,
        lowWord 't' "o", lowWord 'c' "ore", printInteger core,
        lowWord 'p' "riority", printInteger priority, printSemicolon]
  | .timerSet kind value =>
      [lowWord 't' "imer", printDot, timerKindWord kind, printOpen,
        printInteger value, printClose, printSemicolon]
  | .watch address length mode failure =>
      [lowWord 'w' "atch", printOpen, address.print, printComma,
        printInteger length, printComma, watchModeWord mode] ++
      [printClose, lowWord 'e' "lse", failure.print, printSemicolon]
  | .debugEntry name kind =>
      [lowWord 'e' "ntry", debugEntryWord kind, name.print, printSemicolon]
  | .step target name =>
      [lowWord 's' "tep", stepTargetWord target, name.print, printSemicolon]
  | .counterStart destination event failure =>
      [letName.print, destination.print, printAssignment, lowWord 'c' "ounter",
        printDot, lowWord 's' "tart", printOpen, lowWord 'e' "vent",
        counterEventWord event, printClose, lowWord 'e' "lse", failure.print,
        printSemicolon]
  | .perfOverflowEntry name =>
      [lowWord 'e' "ntry", lowWord 'p' "erf_overflow", name.print, printSemicolon]

/-- The grammar of an interrupt form is exactly its canonical print. This is a
    closed vocabulary: no source spelling outside these productions is admitted. -/
def IrqTree.production (tree : IrqTree form) (tokens : List Token) : Prop :=
  tokens = tree.printPieces.map PrintedToken.value

def IrqParse (text : RawText) (tree : IrqTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : IrqTree form) => tree.production tokens)) text tree

def IrqTree.print (tree : IrqTree form) : RawText := PrintedToken.render tree.printPieces

end Gabbro.Core.Ast.LowLevel
