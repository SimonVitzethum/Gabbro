module

public import Core.Sicherheit.Base.Syntax
public import Core.Sicherheit.Base.Entries
import Mathlib.Order.Defs.LinearOrder
import Init.Omega

@[expose] public section

noncomputable section

namespace Gabbro.Core.Ast

open Gabbro.Core.Base

def measureOf {scope : Scope} : (bound : Expr scope (.int lo hi)) → 0 ≤ lo → Measure scope :=
  fun bound nonnegative => ⟨lo, hi, bound, nonnegative⟩

theorem rangeBinding_canonical (name : Identifier) (lo hi : Int) :
    rangeBinding name lo hi = rangeBinding name (min lo hi) (max hi lo) := by
  unfold rangeBinding rangeType
  have hmin : min lo hi = min (min lo hi) (max hi lo) := by
    by_cases h : lo ≤ hi
    · have h1 : min lo hi = lo := Int.min_eq_left h
      have h2 : max hi lo = hi := Int.max_eq_left h
      rw [h1, h2, h1]
    · have hle : hi ≤ lo := by omega
      have h1 : min lo hi = hi := Int.min_eq_right hle
      have h2 : max hi lo = lo := Int.max_eq_right hle
      have h3 : min hi lo = hi := Int.min_eq_left hle
      rw [h1, h2, h3]
  have hmax : max lo hi = max (min lo hi) (max hi lo) := by
    by_cases h : lo ≤ hi
    · have h1 : max lo hi = hi := Int.max_eq_right h
      have h2 : min lo hi = lo := Int.min_eq_left h
      have h3 : max hi lo = hi := Int.max_eq_left h
      rw [h1, h2, h3, h1]
    · have hle : hi ≤ lo := by omega
      have h1 : max lo hi = lo := Int.max_eq_left hle
      have h2 : min lo hi = hi := Int.min_eq_right hle
      have h3 : max hi lo = lo := Int.max_eq_right hle
      rw [h1, h2, h3, h3]
  have hpair : (min lo hi, max lo hi) =
      (min (min lo hi) (max hi lo), max (min lo hi) (max hi lo)) := Prod.ext hmin hmax
  exact congrArg
    (fun ty : Ty .value => ({ name := name, type := ty, mutable := true, constant := false } : Binding))
    (congrArg (fun p : Int × Int => Ty.int p.1 p.2) hpair)

def accessOrder : AccessMode → Gabbro.Core.Ref.Order
  | .na => Gabbro.Core.Ref.Order.na
  | .rlx => Gabbro.Core.Ref.Order.rlx
  | .ra => Gabbro.Core.Ref.Order.acqRel
  | .sc => Gabbro.Core.Ref.Order.sc

def Access.toBase (result : Option (Ty .value)) : Access before after → BStmt result before after
  | .load name ordinary written valid region visible receiverOrdinary index mode =>
      .memory (.load name ordinary.2 written valid region visible receiverOrdinary index
        (accessOrder mode) BAccessScope.ownedRegion)
  | .store region visible receiverOrdinary index value mode =>
      .memory (.store region visible receiverOrdinary index value
        (accessOrder mode) BAccessScope.ownedRegion)
  | .swap name ordinary written valid region visible receiverOrdinary index value mode =>
      .memory (.swap name ordinary.2 written valid region visible receiverOrdinary index value
        (accessOrder mode) BAccessScope.ownedRegion)
  | .vergleicheTausche name ordinary written valid region visible receiverOrdinary index
      expected neu mode =>
      .memory (.cas name ordinary.2 written valid region visible receiverOrdinary index expected neu
        (accessOrder mode) BAccessScope.ownedRegion)
  | .holeUndAddiere name ordinary written valid region visible receiverOrdinary index betrag mode =>
      .memory (.fetchAdd name ordinary.2 written valid region visible receiverOrdinary index betrag
        (accessOrder mode) BAccessScope.ownedRegion)
  | .erwarte name ordinary written valid region visible receiverOrdinary index marker mode =>
      .memory (.confirm name ordinary.2 written valid region visible receiverOrdinary index marker
        (accessOrder mode) BAccessScope.ownedRegion)
  | .veroeffentliche region visible receiverOrdinary index value mode =>
      .memory (.publish region visible receiverOrdinary index value
        (accessOrder mode) BAccessScope.ownedRegion)
  | .zaun mode =>
      .memory (.fence (accessOrder mode) BAccessScope.ownedRegion)

def Access.baseName : Access before after → BName
  | .load .. => .load
  | .store .. => .store
  | .swap .. => .swap
  | .vergleicheTausche .. => .cas
  | .holeUndAddiere .. => .fetchAdd
  | .erwarte .. => .confirm
  | .veroeffentliche .. => .publish
  | .zaun .. => .fence

mutual

def Stmt.toBase : Stmt result before after → BStmt result before after
  | .letValue name ordinary value => .core (.letImmutable name ordinary value)
  | .assignVar ref visible writable value fits => .core (.assign ref visible writable value fits)
  | .ret declared value fits => .core (.returnValue declared value fits)
  | .ite condition yes no => .core (.ite condition yes.toBase no.toBase)
  | .retVoid declared => .core (.returnVoid declared)
  | .letMutable name ordinary written valid value fits =>
      .core (.letMutable name ordinary written valid value fits)
  | .directCall call => .core (.callDirect call)
  | .bindDirect name ordinary written valid call => .core (.bindCall name ordinary written valid call)
  | .whileBounded (lo := lo) (hi := hi) condition bound _ nonnegative _ body =>
      .core (.whileMeasure condition (measureOf bound nonnegative) body.toBase)
  | .forRange (low := low) (high := high) name ordinary lo hi staticBounds _ body =>
      .core (.forRange name ordinary lo hi staticBounds.1 staticBounds.2
        (Eq.mp (congrArg (fun s : Scope => BBraced result s) (by
          rw [rangeBinding_canonical name low high]))
          body.toBase))
  | .tupleBind pattern annotation checked value => .core (.letTuple pattern annotation checked value)
  | .assignField ref visible writable field index written value fits =>
      .core (.assignField ref visible writable field index written value fits)
  | .letMutableValue name ordinary value => .core (.letMutableValue name ordinary value)
  | .variantMatch value arms => .core (.variantMatch value arms.toBase)
  | .letOption mutable name ordinary carrier resolved value =>
      .core (.letOption mutable name ordinary.2 carrier resolved value)
  | .retOption declared value => .core (.returnOption declared value)
  | .letRegion name ordinary region visible receiverOrdinary initializer =>
      .memory (.letRegion name ordinary region visible receiverOrdinary initializer)
  | .forever label body => .core (.forever label body.toBase)
  | .access form => form.toBase result
  | .emit channel value visible => .external (.emit channel value visible)
  | .release channel value visible projection domain =>
      .external (.release channel value visible projection domain)
  | .narrowElse source visible publicSource lower upper ordered failure =>
      .core (.narrowElse source visible publicSource lower upper ordered failure)

def Block.toBase : Block result before after → BBlock result before after
  | .done => .done
  | .step first rest => .step first.toBase rest.toBase

def BracedBlock.toBase : BracedBlock result before → BBraced result before
  | .braces body => .braces body.toBase

def VariantArms.toBase :
    VariantArms result scope allowed labels payloads →
    BVariantArms result scope allowed labels payloads
  | .done => .done
  | .nullary label caseName body rest => .nullary label caseName body.toBase rest.toBase
  | .payload label binder ordinary body rest => .payload label binder ordinary body.toBase rest.toBase
  | .wildcard body nonempty shape => .wildcard body.toBase nonempty shape

end

def Stmt.baseName : Stmt result before after → BName
  | .letValue .. => .letImmutable
  | .assignVar .. => .assign
  | .ret .. => .returnValue
  | .ite .. => .ite
  | .retVoid .. => .returnVoid
  | .letMutable .. => .letMutable
  | .directCall .. => .callDirect
  | .bindDirect .. => .bindCall
  | .whileBounded .. => .whileMeasure
  | .forRange .. => .forRange
  | .tupleBind .. => .letTuple
  | .assignField .. => .assignField
  | .letMutableValue .. => .letMutableValue
  | .variantMatch .. => .variantMatch
  | .letOption .. => .letOption
  | .retOption .. => .returnOption
  | .letRegion .. => .letRegion
  | .forever .. => .forever
  | .access form => form.baseName
  | .emit .. => .emit
  | .release .. => .release
  | .narrowElse .. => .narrowElse

theorem toBase_entry (s : Stmt result before after) :
    s.toBase.entry.name = s.baseName := by
  rw [BStmt.entry_name]
  cases s
  case access form =>
    cases form <;>
      simp only [Stmt.toBase, Stmt.baseName, Access.toBase, Access.baseName,
        BStmt.entryName, BMemory.entryName]
  all_goals
    simp only [Stmt.toBase, Stmt.baseName, Access.toBase, Access.baseName,
      BStmt.entryName, BCore.entryName, BMemory.entryName, BExternal.entryName]

end Gabbro.Core.Ast
