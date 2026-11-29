module

public import Core.Sicherheit.Base.Syntax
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

mutual

def Stmt.Translatable : Stmt result before after → Prop
  | .letValue name _ _ => ordinaryLocal name
  | .assignVar .. => True
  | .ret .. => True
  | .ite _ yes no => yes.Translatable ∧ no.Translatable
  | .retVoid .. => True
  | .letMutable .. => True
  | .directCall .. => True
  | .bindDirect .. => True
  | .whileBounded _ _ _ _ _ body => body.Translatable
  | .forRange _ _ _ _ _ _ body => body.Translatable
  | .tupleBind .. => True
  | .assignField .. => True
  | .letMutableValue .. => True
  | .variantMatch .. => True
  | .letOption .. => True
  | .retOption .. => True
  | .letRegion name .. => ordinaryLocal name
  | .forever _ body => body.Translatable
  | .access .. => True
  | .emit _ value _ => ordinaryLocal value.binding.name
  | .release (lo := lo) (hi := hi) _ value _ _ _ =>
      ordinaryLocal value.binding.name ∧ lo ≤ hi
  | .narrowElse .. => True

def Block.Translatable : Block result before after → Prop
  | .done => True
  | .step first rest => first.Translatable ∧ rest.Translatable

def BracedBlock.Translatable : BracedBlock result before → Prop
  | .braces body => body.Translatable

end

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

def Access.baseName : Access before after → BName
  | .load .. => .load
  | .store .. => .store
  | .swap .. => .swap
  | .vergleicheTausche .. => .cas
  | .holeUndAddiere .. => .fetchAdd
  | .erwarte .. => .confirm
  | .veroeffentliche .. => .publish

mutual

def Stmt.toBase : (s : Stmt result before after) → s.Translatable → BStmt result before after
  | .letValue name _ value, h =>
      .core (.letImmutable name (by simpa only [Stmt.Translatable] using h) value)
  | .assignVar ref visible writable value fits, _ => .core (.assign ref visible writable value fits)
  | .ret declared value fits, _ => .core (.returnValue declared value fits)
  | .ite condition yes no, h =>
      .core (.ite condition (yes.toBase (by simpa only [Stmt.Translatable] using h.1))
        (no.toBase (by simpa only [Stmt.Translatable] using h.2)))
  | .retVoid declared, _ => .core (.returnVoid declared)
  | .letMutable name ordinary written valid value fits, _ =>
      .core (.letMutable name ordinary written valid value fits)
  | .directCall call, _ => .core (.callDirect call)
  | .bindDirect name ordinary written valid call, _ =>
      .core (.bindCall name ordinary written valid call)
  | .whileBounded (lo := lo) (hi := hi) condition bound _ nonnegative _ body, h =>
      .core (.whileMeasure condition (measureOf bound nonnegative)
        (body.toBase (by simpa only [Stmt.Translatable] using h)))
  | .forRange (low := low) (high := high) name ordinary lo hi staticBounds _ body, h =>
      .core (.forRange name ordinary lo hi staticBounds.1 staticBounds.2
        (Eq.mp (congrArg (fun s : Scope => BBraced result s) (by
          rw [rangeBinding_canonical name low high]))
          (body.toBase (by simpa only [Stmt.Translatable] using h))))
  | .tupleBind pattern annotation checked value, _ => .core (.letTuple pattern annotation checked value)
  | .assignField ref visible writable field index written value fits, _ =>
      .core (.assignField ref visible writable field index written value fits)
  | .letMutableValue name ordinary value, _ => .core (.letMutableValue name ordinary value)
  | .variantMatch value arms, _ => .core (.variantMatch value arms)
  | .letOption mutable name ordinary carrier resolved value, _ =>
      .core (.letOption mutable name ordinary.2 carrier resolved value)
  | .retOption declared value, _ => .core (.returnOption declared value)
  | .letRegion name _ region visible receiverOrdinary initializer, h =>
      .memory (.letRegion name (by simpa only [Stmt.Translatable] using h)
        region visible receiverOrdinary initializer)
  | .forever label body, h =>
      .core (.forever label (body.toBase (by simpa only [Stmt.Translatable] using h)))
  | .access form, _ => form.toBase result
  | .emit channel value visible, h =>
      .external (.emit channel (Expr.variable value visible
        (by simpa only [Stmt.Translatable] using h)))
  | .release (lo := lo) (hi := hi) channel value visible _ _, h =>
      .external (.release channel (Expr.variable value visible h.1)
        value.binding.secret lo hi h.2)
  | .narrowElse source visible publicSource lower upper ordered failure, _ =>
      .core (.narrowElse source visible publicSource lower upper ordered failure)

def Block.toBase : (b : Block result before after) → b.Translatable → BBlock result before after
  | .done, _ => .done
  | .step first rest, h => .step (first.toBase h.1) (rest.toBase h.2)

def BracedBlock.toBase : (b : BracedBlock result before) → b.Translatable → BBraced result before
  | .braces body, h => .braces (body.toBase h)

end

def VariantArms.toBase :
    VariantArms result scope allowed labels payloads → VariantArms result scope allowed labels payloads :=
  fun arms => arms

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

theorem toBase_entry (s : Stmt result before after) (h : s.Translatable) :
    (s.toBase h).entry.name = s.baseName := by
  rw [BStmt.entry_name]
  cases s
  case access form =>
    cases form <;>
      simp only [Stmt.toBase, Stmt.baseName, Access.toBase, Access.baseName,
        BStmt.entryName, BMemory.entryName]
  all_goals
    simp only [Stmt.toBase, Stmt.baseName, Access.toBase, Access.baseName,
      BStmt.entryName, BCore.entryName, BMemory.entryName, BExternal.entryName] <;>
      try cases h

end Gabbro.Core.Ast
