module

public import Core.Ast.Grammar
public import Core.Ast.Semantik.Runtime.ExpressionCode
public import Core.Ast.Aggregate.InternalState.NarrowCode
public import Core.Ast.LowLevel.Admission
public import Core.Ast.Semantik.Runtime.Praedikat
public import Core.Ast.Semantik.Runtime.Atom.Quellzeilen
public import Core.Ast.Semantik.Runtime.Speicherplan.Loader
public import Core.Ast.Declaration.AsyncFrame
public import Core.Beobachtung.Projektion

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine Katalog
def callInstruction (call : DirectCall scope) (bind : Option (Ty .value)) : Befehl :=
  .rufe call.name (call.args.map Sigma.fst) bind

def optionInstruction (slot : Nat) (value : OptionInitializer scope count) : Befehl :=
  let tag : Fin (indexOptionPayloads count).length :=
    match value with
    | .absent => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
    | .present .. => ⟨0, Nat.zero_lt_succ _⟩
  .baueVariante slot [] indexOptionLabels (indexOptionPayloads count) tag

def optionOperand (slot : Nat) : OptionInitializer scope count → Fragment
  | .absent => .leer
  | .present value _ => expr slot value

def optionCode (slot : Nat) (value : OptionInitializer scope count) : Fragment :=
  (optionOperand slot value).anhaengen (.einzel (optionInstruction slot value))

def callCode (call : DirectCall scope) (bind : Option (Ty .value)) : Fragment :=
  (argsCode 0 call.args).anhaengen (.einzel (callInstruction call bind))

def whileInstruction (condition : Expr scope .bool) (body : Fragment) (handler : Identifier) :
    Befehl := .whileTest 0 (body.code.length + 2) handler

def forInstruction (body : Fragment) (handler : Option Identifier) : Befehl :=
  .forTest (body.code.length + 2) handler

def BracedBlock.freigabe : BracedBlock result before → Nat
  | @BracedBlock.braces _ _ after _ => after.length - before.length

/-- The memory order of the memory model that a written order names. -/
def _root_.Gabbro.Core.Ast.AccessMode.modus : AccessMode → Gabbro.Core.Speicher.Modus
  | .na => .na
  | .rlx => .rlx
  | .ra => .ra
  | .sc => .sc

/-- **The code of an access form**: the index (and the value) are evaluated into the temporaries `0` (and `1`), then ONE
    access instruction names the region by the position of its owner local, and a load binds the value it read. -/
def accessCode : Access before after → Fragment
  | .load _ _ written _ region _ _ index mode =>
    ((expr 0 index).anhaengen
      (.einzel (.zugriff (.lade 0 region.index 0 written.type mode.modus)))).anhaengen
      (.einzel (.bindeWert 0 written.type false))
  | .store region _ _ index value mode =>
    ((expr 0 index).anhaengen (expr 1 value)).anhaengen
      (.einzel (.zugriff (.speichere region.index 0 1 mode.modus)))
  | .swap _ _ written _ region _ _ index value mode =>
    ((((expr 0 index).anhaengen (expr 1 value)).anhaengen
      (.einzel (.zugriff (.tausche 0 region.index 0 1 written.type mode.modus)))).anhaengen
      (.einzel (.bindeWert 0 written.type false)))
  | .vergleicheTausche _ _ written _ region _ _ index expected neu mode =>
    (((((expr 0 index).anhaengen (expr 1 expected)).anhaengen (expr 2 neu)).anhaengen
      (.einzel (.zugriff (.vergleicheTausche 0 region.index 0 1 2 written.type mode.modus)))).anhaengen
      (.einzel (.bindeWert 0 written.type false)))
  | .holeUndAddiere _ _ written _ region _ _ index betrag mode =>
    ((((expr 0 index).anhaengen (expr 1 betrag)).anhaengen
      (.einzel (.zugriff (.holeUndAddiere 0 region.index 0 1 written.type mode.modus)))).anhaengen
      (.einzel (.bindeWert 0 written.type false)))
  | .erwarte _ _ written _ region _ _ index marker mode =>
    (((expr 0 index).anhaengen
      (.einzel (.zugriff (.erwarte 0 region.index 0 marker written.type mode.modus)))).anhaengen
      (.einzel (.bindeWert 0 written.type false)))

  | .veroeffentliche region _ _ index value mode =>
    ((expr 0 index).anhaengen (expr 1 value)).anhaengen
      (.einzel (.zugriff (.veroeffentliche region.index 0 1 mode.modus)))

mutual
/-- Record whether the range index is shadowed or written in its body. -/
def Stmt.rangeUses (index : Identifier) : Stmt result before after → Bool × Bool
  | .letValue name _ _ | .letMutable name _ _ _ _ _ | .bindDirect name _ _ _ _
  | .letOption _ name _ _ _ _ =>
    (name.val == index.val, false)
  | .assignVar ref _ _ _ _ => (false, ref.binding.name.val == index.val)
  | .letMutableValue name _ _ | .letRegion name _ _ _ _ _ => (name.val == index.val, false)
  | .tupleBind pattern _ _ _ =>
    ((pattern.names.filterMap id).any (fun name => name.val == index.val), false)
  | .ite _ yes no =>
    let (ys, yw) := BracedBlock.rangeUses index yes
    let (ns, nw) := BracedBlock.rangeUses index no
    (ys || ns, yw || nw)
  | .variantMatch _ arms => VariantArms.rangeUses index arms
  | .narrowElse source .. => (source.binding.name.val == index.val, false)
  | .whileBounded _ _ _ _ _ body => BracedBlock.rangeUses index body
  | .forever _ body => BracedBlock.rangeUses index body
  | .access (.load name ..) => (name.val == index.val, false)
  | .access (.swap name ..) => (name.val == index.val, false)
  | .access (.vergleicheTausche name ..) => (name.val == index.val, false)
  | .access (.holeUndAddiere name ..) => (name.val == index.val, false)
  | .access (.erwarte name ..) => (name.val == index.val, false)
  | .forRange name _ _ _ _ _ body =>
    let (shadow, writes) := BracedBlock.rangeUses index body
    (name.val == index.val || shadow, writes)
  | _ => (false, false)

def Block.rangeUses (index : Identifier) : Block result before after → Bool × Bool
  | .done => (false, false)
  | .step first rest =>
    let (fs, fw) := Stmt.rangeUses index first
    let (rs, rw) := Block.rangeUses index rest
    (fs || rs, fw || rw)

def BracedBlock.rangeUses (index : Identifier) : BracedBlock result before → Bool × Bool
  | .braces body => Block.rangeUses index body
def VariantArms.rangeUses (index : Identifier) : VariantArms result scope allowed labels payloads → Bool × Bool
  | .done => (false, false)
  | .nullary _ _ body rest =>
    let a := BracedBlock.rangeUses index body
    let b := VariantArms.rangeUses index rest
    (a.1 || b.1, a.2 || b.2)
  | .payload _ binder _ body rest =>
    let a := BracedBlock.rangeUses index body
    let b := VariantArms.rangeUses index rest
    (a.1 || b.1 || binder.val == index.val, a.2 || b.2)
  | .wildcard body _ _ => BracedBlock.rangeUses index body
end

end Gabbro.Core.Ast.Semantik
