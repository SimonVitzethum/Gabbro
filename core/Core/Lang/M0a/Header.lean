module

public import Core.Lang.M0a.CheckProg
public import Core.Lang.M0a.Image.Workers
public import Core.Lang.M0a.Parse.Program
public import Core.Lang.M0a.Search

/-
  The declarations of the core text of a program, and the compiler of source texts: parser, checker and translation.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The words the entry keeps its registers in: whole pages with a word for each register, one for each level of
    nesting, one for the thread of each context it starts, and three for each lock its lines take: the number the
    next thread gets, the number it serves, and the place of what it guards. -/
def Prog.frame (p : Prog) : Nat :=
  wholePages (p.lowBody.2 + p.code.depth + p.code.starts.length + 3 * p.code.latchEnd)

/-- The memory limit: the `memory` of the domain, and the words each context keeps its registers in; each context the
    entry starts has `workerWords`. The place of each lock takes a page of the entry, one of each context that gets it,
    and a word for the lock itself. -/
def Prog.limit (p : Prog) : Nat := p.memory + p.frame + workerWords * p.crew.length +
  (wholePages 1 * (p.latches.length + (p.crew.map fun b => (p.heldBy b).length).sum) + p.latches.length)

/-- The most words a memory limit may have: 2 TiB. The host of machine S maps each allocation as whole pages in one
    piece between `2 ^ 32` and `2 ^ 47`, so far fewer words than a register can count. Up to this limit there is always
    a place: rooms of up to `2 ^ k` pages lie in slots of `2 ^ k` pages, each `k` in an area of its own; those of one
    `k` are more than half full, so 59 times the pages in use are enough for all `k` up to 29, and with the rounding to
    pages this stays below `2 ^ 35` pages. For `2 ^ 39` words it does not. -/
def hostWords : Nat := 2 ^ 38

/-- The hardware rows every text of the stage selects by number. -/
def rowsNamed : List Nat := [3, 7, 9, 13, 18, 19, 21, 22, 24, 25, 26, 27, 31, 56]

/-- The number of a party: its place among them, from 1. -/
def Prog.partyNumber (p : Prog) (x : Name) : Nat := p.parties.findIdx (· == x) + 1

/-- The numbers of the channels and questions. -/
def Prog.linkNumbers (p : Prog) : List Nat := (List.range p.links.length).map (· + 1)

/-- The numbers of the questions. -/
def Prog.questionNumbers (p : Prog) : List Nat :=
  (p.linkNumbers.zip p.links).filterMap fun x => if x.2.isQuestion then some x.1 else none

/-- The lines of a header that say what a program of one domain declares: its memory limit `limit`, the number of its
    parties, the party of each link, and the questions among the links. No line gives the entry of context `0`: its
    code begins at the line after the header. -/
def headerLines (limit parties : Nat) (links : List Nat) (questions : List Nat) : List HLine :=
  let ps := (List.range parties).map (· + 1)
  [.domain 0 0, .level 0 0, .memLimit 0 limit] ++
    rowsNamed.map (fun r => .row r) ++
    ps.flatMap (fun p => [.outside p 0, .domain p p, .confined p]) ++
    (((List.range links.length).map (· + 1)).zip links).map (fun x => .channel x.1 x.2 0) ++
    [.sends 0 ((List.range links.length).map (· + 1)), .asks 0 questions]

/-- The line of the header that says where the code of context `c` begins, if the stage has it. -/
def entryLine (c l : Nat) : List HLine := if declOn (.entry c l) = true then [.more (.entry c l) trivial] else []

/-- The lines of a header for the contexts from `c` on whose code begins at the lines `es`: each belongs to domain 0
    and uses the same channels and questions as the entry. -/
def crewLines (links questions : List Nat) : Nat → List Nat → List HLine
  | _, [] => []
  | c, l :: es => [.domain c 0, .sends c links, .asks c questions] ++ entryLine c l ++
      crewLines links questions (c + 1) es

/-- The lines of a header about the end of the entry: that it ends, and the most steps it takes. -/
def boundLines (b : Bool × Option Nat) : List HLine :=
  (if b.1 = true then [.more (.terminates 0) trivial] else []) ++ b.2.toList.map fun n => .more (.expected 0 n) trivial

/-- A header with the lines for the contexts the entry starts, whose numbers follow those of the parties, and those
    about its end. -/
def headerWith (limit parties : Nat) (links questions es : List Nat) (b : Bool × Option Nat) : List HLine :=
  headerLines limit parties links questions ++
    (crewLines ((List.range links.length).map (· + 1)) questions (parties + 1) es ++ boundLines b)

/-- The lines at which pieces of code of the lengths `ns` begin, the first at line `l`. -/
def linesFrom : Nat → List Nat → List Nat
  | _, [] => []
  | l, n :: ns => l :: linesFrom (l + n) ns

/-- The lines at which the code of the started contexts begins, if that of context `0` begins at line `l`. -/
def Prog.entries (p : Prog) (l : Nat) : List Nat :=
  linesFrom (l + p.code.lines.length) (p.crew.map fun b => (p.crewCode b).lines.length)

/-- The most steps the entry takes on a machine where it has no `while` and takes no lock: between two jumps back in the
    image stands a call, which brings its lines on, and a line stands for at most two of them. -/
def Prog.most (p : Prog) : Nat := (2 * p.code.cost + 1) * (p.code.mainLength + 3)

/-- What the header says of the end of the entry. Where its lines take no lock it ends, since every loop has a number
    that each pass makes smaller; where it has no `while` besides, the number of its steps is known. -/
def Prog.bound (p : Prog) : Bool × Option Nat :=
  if p.code.latched.isEmpty = true then
    (true, if p.main.whileless = true ∧ p.most < wordBound then some p.most else none)
  else (false, none)

/-- The header of the core text of a program, if its code begins at line `l`. -/
def Prog.headAt (p : Prog) (l : Nat) : List HLine :=
  headerWith p.limit p.parties.length (p.links.map fun l => p.partyNumber l.party) p.questionNumbers (p.entries l)
    p.bound

/-- The header of the core text of a program; its length does not depend on the lines it names. -/
def Prog.headLines (p : Prog) : List HLine := p.headAt (p.headAt 0).length

/-- The core text of a program. -/
def Prog.text (p : Prog) : String := coreText p.headLines p.whole

/-- The program is accepted: it is in order, a host can map its memory, its size is within the limit, its workers keep
    the limits of the stage and name no context, and its code starts them in their order from registers that hold
    nothing else, and waits only for them. -/
def Prog.accept (p : Prog) : Res Unit := do
  p.check
  need (p.limit ≤ hostWords) .budgetExceeded
  need (p.size ≤ sizeLimit) .textTooLong
  need (p.items.all Item.startsNone && p.crew.all fun b => (p.crewCode b).names.isEmpty) .startInWorker
  need (p.crew.all fun b => (p.crewCode b).fitsWorker) .workerTooLong
  need (p.code.starts == (List.range p.crew.length).map (p.firstStarted + ·) && p.code.fixed &&
    p.code.known) .startNotFixed

/-- The characters a core text may have: beyond it the image would not fit the machine (its code has at most `2 ^ 32`
    bytes, and the elaboration numbers a register by its place among the words of the text). -/
def textLimit : Nat := 2 ^ 24

/-- The compiler from a source text to its core text: it refuses every text without an accepted core text. -/
def compile (source : String) : Res String := do
  let p ← parse source.toList
  p.accept
  need (p.text.toList.length ≤ textLimit) .textTooLong
  return p.text

end Gabbro.Core.Lang.M0a
