module

public import Core.Beobachtung.SchrankenBeweise.Kosten.AufrufEbenen
public import Core.Beobachtung.SchrankenBeweise.Kosten.SchleifenBudget

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A cost row reserves a constant and one linear term for each enclosing loop
    that can still repeat. Loop keys are absolute test addresses in the unit. -/
structure KostenRestZeile where
  fest : Nat
  paesse : List (Nat × Nat) := []

def KostenRestZeile.zahle (row : KostenRestZeile) (n : Nat) : KostenRestZeile :=
  { row with fest := n + row.fest }

def KostenRestZeile.wert (row : KostenRestZeile) (counts : Nat → Option Nat) : Nat :=
  row.fest + (row.paesse.map fun (test, pass) => (counts test).getD 0 * pass).sum

abbrev KostenRestProfil := List KostenRestZeile

/-- Straight-line rows including the cost of resuming at the end. A forward
    branch may skip rows of this reservation. -/
def KostenRestZeile.vor (tail : KostenRestZeile) (ticks : Nat) : KostenRestProfil :=
  (List.range ticks).map fun offset => tail.zahle (ticks - offset)

/-- Layout at a loop with a separate condition and optional exit cleanup.
    The initial setup reserves the static number of passes. The test and all
    positions inside the cycle use the counter stored at the test instead. -/
def schleifenRestZeilen (tail : KostenRestZeile) (test init condition body cleanup passes : Nat) :
    KostenRestProfil × KostenRestZeile :=
  let cycle := body + 1 + condition + 1
  let atTest : KostenRestZeile := ⟨1 + cleanup + tail.fest, (test, cycle) :: tail.paesse⟩
  let setup := tail.zahle (condition + schleifenTestRest condition body cleanup passes)
  (setup.vor init ++ atTest.vor condition ++ [atTest], atTest.zahle (1 + condition))

mutual

/-- Instruction-indexed profile of a source statement. The tail belongs to
    the enclosing block and is added once on every path out of the statement. -/
def stmtRestProfil (oracle : Identifier → Nat → Option Nat)
    (pc : Nat) (tail : KostenRestZeile) : Stmt result before after → Option KostenRestProfil
  | .whileBounded condition bound _ _ _ body => do
    let init := (expr 0 bound).code.length + 1
    let check := (expr 0 condition).code.length
    let b ← schaetzeBracedBlock oracle body
    let (head, back) := schleifenRestZeilen tail (pc + init + check) init check b 0 (boundSchranke bound)
    let rows ← bracedRestProfil oracle (pc + head.length) back body
    pure (head ++ rows ++ [back])
  | .forRange _ _ lo hi _ _ body => do
    let init := (expr 0 lo).code.length + (expr 1 hi).code.length + 1
    let b ← schaetzeBracedBlock oracle body
    let (head, back) := schleifenRestZeilen tail (pc + init) init 0 b 1 (forSchranke lo hi)
    let rows ← bracedRestProfil oracle (pc + head.length) back body
    pure (head ++ rows ++ [back, tail.zahle 1])
  | .ite condition yes no => do
    let head := (expr 0 condition).code.length + 1
    let noCost ← schaetzeBracedBlock oracle no
    let yesRows ← bracedRestProfil oracle (pc + head) (tail.zahle 1) yes
    let noRows ← bracedRestProfil oracle (pc + head + yesRows.length + 1) tail no
    let yesCost ← schaetzeBracedBlock oracle yes
    pure ((tail.zahle (yesCost + 1 + noCost)).vor head ++ yesRows ++ [tail.zahle 1] ++ noRows)
  | .variantMatch value arms => do
    let head := (expr 0 value).code.length + 1
    let armsCost ← schaetzeArme oracle arms
    let rows ← armsRestProfil oracle (pc + head) tail arms
    pure ((tail.zahle armsCost).vor head ++ rows)
  | s => do
    let cost ← schaetzeStmt oracle s
    let len := (stmt s).code.length
    pure ((tail.zahle (cost - len)).vor len)

def blockRestProfil (oracle : Identifier → Nat → Option Nat)
    (pc : Nat) (tail : KostenRestZeile) : Block result before after → Option KostenRestProfil
  | .done => some []
  | .step first rest => do
    let cost ← schaetzeBlock oracle rest
    let left ← stmtRestProfil oracle pc (tail.zahle cost) first
    let right ← blockRestProfil oracle (pc + left.length) tail rest
    pure (left ++ right)

def bracedRestProfil (oracle : Identifier → Nat → Option Nat)
    (pc : Nat) (tail : KostenRestZeile) : BracedBlock result before → Option KostenRestProfil
  | .braces body => do
    let rows ← blockRestProfil oracle pc (tail.zahle 1) body
    pure (rows ++ [tail.zahle 1])

def armsRestProfil (oracle : Identifier → Nat → Option Nat)
    (pc : Nat) (tail : KostenRestZeile) :
    VariantArms result scope allowWildcard labels payloads → Option KostenRestProfil
  | .done => some []
  | .nullary _ _ body rest => do
    let left ← bracedRestProfil oracle pc (tail.zahle 1) body
    let right ← armsRestProfil oracle (pc + left.length + 1) tail rest
    pure (left ++ [tail.zahle 1] ++ right)
  | .payload _ _ _ body rest => do
    let left ← bracedRestProfil oracle pc (tail.zahle 2) body
    let right ← armsRestProfil oracle (pc + left.length + 2) tail rest
    pure (left ++ [tail.zahle 2, tail.zahle 1] ++ right)
  | .wildcard body _ _ => bracedRestProfil oracle pc tail body

end

def kostenTiefe (u : Ast.Unit) : Nat :=
  (funktionsKerne u.2).foldl (fun acc (_, kern) => acc + kern.aktivierungen) 0

def kostenEbene (u : Ast.Unit) (depth : Nat) : Option KostenTabelle :=
  if unitHasAsyncLoop u.2 then none else
    let kerne := funktionsKerne u.2
    volleAufrufEbenen kerne depth (kerne.map fun (name, kern) => (name, kern.prologKosten))

/-- At depth zero the final attempted entry can execute its measure prologue.
    The body is represented by absent rows at that depth. -/
def funktionRestProfil (inner : Option KostenTabelle) (pc : Nat)
    (measure : Option (Measure scope)) (body : BracedBlock result scope) :
    Option (List (Option KostenRestZeile)) := do
  let prolog := (measurePrologue measure).code.length
  let returnRow : KostenRestZeile := ⟨1, []⟩
  match inner with
  | none =>
    pure (((⟨0, []⟩ : KostenRestZeile).vor prolog).map some ++
      List.replicate ((bracedBlock body).code.length + 1) none)
  | some table =>
    let oracle := fun callee cost => (table.lookup callee).map (cost + ·)
    let bodyCost ← schaetzeBracedBlock oracle body
    let rows ← bracedRestProfil oracle (pc + prolog) returnRow body
    pure (((returnRow.zahle bodyCost).vor prolog ++ rows ++ [returnRow]).map some)

/-- Loader and function code share an address space. Only a function frame
    may select the rows between a function header and the next declaration. -/
structure KostenRestOrt where
  name : Option Identifier
  zeile : KostenRestZeile

def declRestProfil (inner : Option KostenTabelle) (pc : Nat) (continuation : KostenRestZeile) :
    Decl before after → Option (List (Option KostenRestOrt))
  | .function name _ _ _ _ measure body _ _ _ _ => do
    let rows ← funktionRestProfil inner (pc + 1) measure body
    pure (some ⟨none, continuation.zahle 1⟩ :: rows.map (Option.map (KostenRestOrt.mk (some name))))
  | d => some ((continuation.vor (decl d).code.length).map (fun row => some ⟨none, row⟩))

def unitBodyRestProfil (inner : Option KostenTabelle) (pc : Nat) (dispatch : Nat) :
    UnitBody before after → Option (List (Option KostenRestOrt))
  | .done => some []
  | .step first rest => do
    let continuation : KostenRestZeile := ⟨summeDeklarationen rest + dispatch, []⟩
    let left ← declRestProfil inner pc continuation first
    let right ← unitBodyRestProfil inner (pc + left.length) dispatch rest
    pure (left ++ right)

def unitRestProfil (u : Ast.Unit) (depth : Nat) : Option (List (Option KostenRestOrt)) := do
  let table ← kostenEbene u depth
  let main ← table.lookup mainName
  let inner ← match depth with
    | 0 => some none
    | n + 1 => (kostenEbene u n).map some
  let declarations ← unitBodyRestProfil inner 0 (1 + main + 1) u.2
  pure (declarations ++ [some ⟨none, ⟨1 + main + 1, []⟩⟩, some ⟨none, ⟨1, []⟩⟩])

end Gabbro.Core.Beobachtung
