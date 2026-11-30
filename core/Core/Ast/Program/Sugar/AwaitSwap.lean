module

public import Core.Ast.Program.SurfaceForms
public import Core.Ast.ProgramRegistry.AccessWitnesses
public import Core.Ast.Semantik.BatchRegistry

@[expose] public section

namespace Gabbro.Core.Ast

open Gabbro.Core.Text
open Gabbro.Core.Ast.Surface
open Gabbro.Core.Ast.Semantik
open Maschine Katalog Waechter

namespace SwapSugar

/-- The arguments of an atomic exchange that binds its old value. -/
structure SwapArgs (scope : Scope) where
  name : Identifier
  ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name
  {lo hi valueLo valueHi : Int}
  written : WrittenType
  valid : written.valid scope
  region : Local scope .ownedRegion
  visible : region.nameVisible
  receiverOrdinary : ordinaryLocal region.binding.name
  index : Expr scope (.int lo hi)
  value : Expr scope (.int valueLo valueHi)
  mode : AccessMode

/-- Inventory key `surface.SAnw.swap`. The spelling is the canonical `mem swap` statement:
    the result binding with its scope index is the one carried by `Access.swap`, so no new
    kernel constructor is needed and meaning and duties are inherited from `Stmt.access`. -/
def swap (scope : Scope) (result : Option (Ty .value)) : Rule (.statement scope result) (SwapArgs scope) where
  tree := fun a => ⟨a.written.binding a.name false false :: scope, .access
    (.swap a.name a.ordinary a.written a.valid a.region a.visible a.receiverOrdinary a.index a.value a.mode)⟩
  production := fun a tokens => StmtReads result scope tokens
    ⟨a.written.binding a.name false false :: scope, .access
      (.swap a.name a.ordinary a.written a.valid a.region a.visible a.receiverOrdinary a.index a.value a.mode)⟩ []

theorem swap_print {scope : Scope} {result : Option (Ty .value)} (a : SwapArgs scope) :
    (swap scope result).production a
      (((Category.statement scope result).printPieces ((swap scope result).tree a)).map PrintedToken.value) := by
  change (Category.statement scope result).reads _ _
  exact Category.reads_print _ _

theorem swap_reads {scope : Scope} {result : Option (Ty .value)} {a : SwapArgs scope} {tokens : List Token}
    (read : (swap scope result).production a tokens) :
    (Category.statement scope result).reads tokens ((swap scope result).tree a) := by
  exact read

theorem swap_entry (scope : Scope) (result : Option (Ty .value)) (a : SwapArgs scope) :
    (swap scope result).Entry where
  reads := fun _ _ => swap_reads
  prints := swap_print
  erfuellbar := Rule.satisfiableOfPrint a (swap_print a)

/-- Preservation statement: the swap spelling reads and prints the `Access.swap` tree and keeps
    the registered meaning and duties of the `access` constructor. -/
def SwapSugarAussage : Prop :=
  ∀ (scope : Scope) (result : Option (Ty .value)) (a : SwapArgs scope),
    (swap scope result).Entry ∧
    (swap scope result).production a
      (((Category.statement scope result).printPieces ((swap scope result).tree a)).map PrintedToken.value) ∧
    Nonempty (RegistryEntry ``Stmt.access (stmtSchema ``Stmt.access))

theorem swapSugar : SwapSugarAussage := by
  intro scope result a
  exact ⟨swap_entry scope result a, swap_print a, ⟨accessEntry⟩⟩

/-- A real executed exchange realises the swap spelling. -/
def SwapPremisesSatisfiableAussage (platform : Plattform) (start : AussenStart) : Prop :=
  ∃ (scope : Scope) (a : SwapArgs scope),
    (swap scope none).production a
      (((Category.statement scope none).printPieces ((swap scope none).tree a)).map PrintedToken.value) ∧
    (accessForm scope none).ErfuellbarAm platform start
      (⟨a.written.binding a.name false false :: scope,
        Access.swap a.name a.ordinary a.written a.valid a.region a.visible
          a.receiverOrdinary a.index a.value a.mode⟩ : AccessStatement scope)

theorem swap_premises_erfuellbar (platform : Plattform) (start : AussenStart) :
    SwapPremisesSatisfiableAussage platform start := by
  obtain ⟨scope, name, ordinary, written, valid, region, visible, receiverOrdinary, index, value, real⟩ :=
    swap_erfuellbar platform start
  let a : SwapArgs scope :=
    ⟨name, ordinary, written, valid, region, visible, receiverOrdinary, index, value, .ra⟩
  exact ⟨scope, a, swap_print a, real⟩

end SwapSugar

namespace AwaitSugar

/-- The arguments of a confirming acquire observation that binds the observed value. -/
structure AwaitArgs (scope : Scope) where
  name : Identifier
  ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name
  {lo hi : Int}
  written : WrittenType
  valid : written.valid scope
  region : Local scope .ownedRegion
  visible : region.nameVisible
  receiverOrdinary : ordinaryLocal region.binding.name
  index : Expr scope (.int lo hi)
  marker : Int
  mode : AccessMode

/-- Inventory key `surface.SAnw.await`. The spelling is the canonical `mem await` statement:
    the payload binding with its scope index is the one carried by `Access.erwarte`. -/
def await (scope : Scope) (result : Option (Ty .value)) : Rule (.statement scope result) (AwaitArgs scope) where
  tree := fun a => ⟨a.written.binding a.name false false :: scope, .access
    (.erwarte a.name a.ordinary a.written a.valid a.region a.visible a.receiverOrdinary a.index a.marker a.mode)⟩
  production := fun a tokens => StmtReads result scope tokens
    ⟨a.written.binding a.name false false :: scope, .access
      (.erwarte a.name a.ordinary a.written a.valid a.region a.visible a.receiverOrdinary a.index a.marker a.mode)⟩ []

theorem await_print {scope : Scope} {result : Option (Ty .value)} (a : AwaitArgs scope) :
    (await scope result).production a
      (((Category.statement scope result).printPieces ((await scope result).tree a)).map PrintedToken.value) := by
  change (Category.statement scope result).reads _ _
  exact Category.reads_print _ _

theorem await_reads {scope : Scope} {result : Option (Ty .value)} {a : AwaitArgs scope} {tokens : List Token}
    (read : (await scope result).production a tokens) :
    (Category.statement scope result).reads tokens ((await scope result).tree a) := by
  exact read

theorem await_entry (scope : Scope) (result : Option (Ty .value)) (a : AwaitArgs scope) :
    (await scope result).Entry where
  reads := fun _ _ => await_reads
  prints := await_print
  erfuellbar := Rule.satisfiableOfPrint a (await_print a)

/-- Preservation statement: the await spelling reads and prints the `Access.erwarte` tree and keeps
    the registered meaning and duties of the `access` constructor. -/
def AwaitSugarAussage : Prop :=
  ∀ (scope : Scope) (result : Option (Ty .value)) (a : AwaitArgs scope),
    (await scope result).Entry ∧
    (await scope result).production a
      (((Category.statement scope result).printPieces ((await scope result).tree a)).map PrintedToken.value) ∧
    Nonempty (RegistryEntry ``Stmt.access (stmtSchema ``Stmt.access))

theorem awaitSugar : AwaitSugarAussage := by
  intro scope result a
  exact ⟨await_entry scope result a, await_print a, ⟨accessEntry⟩⟩

/-- A real executed confirming observation realises the await spelling. -/
def AwaitPremisesSatisfiableAussage (platform : Plattform) (start : AussenStart) : Prop :=
  ∃ (scope : Scope) (a : AwaitArgs scope),
    (await scope none).production a
      (((Category.statement scope none).printPieces ((await scope none).tree a)).map PrintedToken.value) ∧
    (accessForm scope none).ErfuellbarAm platform start
      (⟨a.written.binding a.name false false :: scope,
        Access.erwarte a.name a.ordinary a.written a.valid a.region a.visible
          a.receiverOrdinary a.index a.marker a.mode⟩ : AccessStatement scope)

theorem await_premises_erfuellbar (platform : Plattform) (start : AussenStart) :
    AwaitPremisesSatisfiableAussage platform start := by
  obtain ⟨scope, name, ordinary, written, valid, region, visible, receiverOrdinary, index, marker, real⟩ :=
    await_erfuellbar platform start
  let a : AwaitArgs scope :=
    ⟨name, ordinary, written, valid, region, visible, receiverOrdinary, index, marker, .ra⟩
  exact ⟨scope, a, await_print a, real⟩

end AwaitSugar

end Gabbro.Core.Ast
