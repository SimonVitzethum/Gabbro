module

public import Core.Lang.M0a.Model

/-
  From a core text back to its code tree, one tree for each text: what the translation to machine S works on. A text is
  cut after its header; the tree is read from the lines after the cut alone.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The tree of the lines of a block, and the lines after it. `fuel` bounds the depth of the reading. -/
def readTree : Nat → List LineForm → Option (KCode × List LineForm)
  | 0, _ => none
  | _ + 1, [] => some (.done, [])
  | _ + 1, .elseL :: r => some (.done, .elseL :: r)
  | _ + 1, .endL :: r => some (.done, .endL :: r)
  | n + 1, .atom s :: r => do
    let a ← readAtom s
    let (k, r) ← readTree n r
    return (.atom a k, r)
  | n + 1, .assign x e :: r => do
    let x ← regOfOperand x
    let e ← readExpr e
    let (k, r) ← readTree n r
    return (.set x e k, r)
  | n + 1, .ifL x :: r => do
    let x ← regOfOperand x
    let (t, r) ← readTree n r
    match r with
    | .endL :: r => do
      let (k, r) ← readTree n r
      return (.cond x t k, r)
    | .elseL :: r => do
      let (e, r) ← readTree n r
      match r with
      | .endL :: r => do
        let (k, r) ← readTree n r
        return (.alt x t e k, r)
      | _ => none
    | _ => none
  | n + 1, .whileL x :: r => do
    let x ← regOfOperand x
    let (b, r) ← readTree n r
    match r with
    | .endL :: r => do
      let (k, r) ← readTree n r
      return (.loop x b k, r)
    | _ => none
  | _ + 1, .empty :: _ => none
  | _ + 1, .bad :: _ => none

/-- The code lines of a text: behind the last end of line there is none. -/
def codeForms (code : String) : List LineForm := match (lineForms code).getLast? with
  | some .empty => (lineForms code).dropLast
  | _ => lineForms code

/-- The tree of code lines, if they are one. -/
def readCode (code : String) : Option KCode :=
  let forms := codeForms code
  match readTree (forms.length + 1) forms with
  | some (k, []) => some k
  | _ => none

/-- The translation has a rule for the line. -/
def hasRule : LineForm → Bool
  | .atom s => (readAtom s).isSome
  | .assign x e => (regOfOperand x).isSome && (readExpr e).isSome
  | .ifL x | .whileL x => (regOfOperand x).isSome
  | .elseL | .endL => true
  | .empty | .bad => false

/-- The first code line without a rule: what a refusal names. Where there is none and `readCode` gives no tree, a block
    of the code is not closed. -/
def refusedLine (code : String) : Option LineForm := (codeForms code).find? fun f => !hasRule f

end Gabbro.Core.Lang.M0a
