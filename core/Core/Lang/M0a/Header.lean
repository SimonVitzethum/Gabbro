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

/-- The memory limit: the `memory` of the domain, and whole pages with a word for each register and one for each level
    of nesting. -/
def Prog.limit (p : Prog) : Nat := p.decls.memory + wholePages (p.lowBody.2 + p.code.depth)

/-- The most words a memory limit may have: 2 TiB. The host of machine S maps each allocation as whole pages in one
    piece between `2 ^ 32` and `2 ^ 47`, so far fewer words than a register can count. Up to this limit there is always
    a place: rooms of up to `2 ^ k` pages lie in slots of `2 ^ k` pages, each `k` in an area of its own; those of one
    `k` are more than half full, so 59 times the pages in use are enough for all `k` up to 29, and with the rounding to
    pages this stays below `2 ^ 35` pages. For `2 ^ 39` words it does not. -/
def hostWords : Nat := 2 ^ 38

/-- The hardware rows every text of the stage selects by number. -/
def rowsNamed : List Nat := [3, 7, 9, 13, 18, 19, 21, 22, 24, 25, 26, 27, 31]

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

/-- The header of the core text of a program. -/
def Prog.headLines (p : Prog) : List HLine :=
  headerLines p.limit p.parties.length (p.links.map fun l => p.partyNumber l.party) p.questionNumbers

/-- The core text of a program. -/
def Prog.text (p : Prog) : String := coreText p.headLines p.code

/-- The program is accepted: it is in order, a host can map its memory, its size is within the limit, and its workers
    keep the limits of the stage. -/
def Prog.accept (p : Prog) : Res Unit := do
  p.check
  need (p.limit ≤ hostWords) .budgetExceeded
  need (p.size ≤ sizeLimit) .textTooLong
  need (p.items.all Item.startsNone) .startInWorker
  need (p.items.all (Item.fits p.number)) .workerTooLong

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
