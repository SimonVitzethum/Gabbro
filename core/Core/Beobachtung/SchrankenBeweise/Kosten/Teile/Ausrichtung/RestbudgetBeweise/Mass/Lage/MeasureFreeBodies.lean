/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/Lage/MeasureFreeBodies.lean
  Subject:   Public measure-free code predicate. The body of a braced block
             contains no measure check, and a backward edge in such a body stays
             past its measure prologue. No definition, model or pinned statement
             changes; this exports the statement of a private helper.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.MassHerkunft
public import Core.Beobachtung.SchrankenBeweise.KostenSchaetzer
public import Core.Ast.Program.Control

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- No instruction of the code is a measure check. -/
def HasNoMeasureCheck (code : List Befehl) : Prop :=
  ∀ slot, Befehl.pruefeMass slot ∉ code

theorem hasNoMeasureCheckNil : HasNoMeasureCheck [] :=
  fun _ h => List.not_mem_nil h

theorem hasNoMeasureCheckAppend (left : HasNoMeasureCheck code₁)
    (right : HasNoMeasureCheck code₂) : HasNoMeasureCheck (code₁ ++ code₂) := by
  intro slot h
  exact (List.mem_append.mp h).elim (left slot) (right slot)

theorem hasNoMeasureCheckSingle (h : ∀ slot, Befehl.pruefeMass slot ≠ b) :
    HasNoMeasureCheck [b] := fun slot atHead => h slot (List.mem_singleton.mp atHead)

theorem exprHasNoMeasureCheck (slot : Nat) (e : Expr scope type) :
    HasNoMeasureCheck (expr slot e).code := by
  intro src present
  obtain ⟨i, lookup⟩ := List.mem_iff_getElem?.mp present
  let r : Rahmen := { Rahmen.start [] with funktion := some mainName }
  have effect := ((expr_ausdruckscode slot e) i _ lookup).2 r
  have haltAt : (Befehl.pruefeMass src).auswerten r = r.halt (.abstieg mainName) := rfl
  rw [haltAt] at effect
  rcases effect with ⟨advances, _, _⟩ | stopped
  · exact (Nat.lt_irrefl r.pc) advances
  · have stopEq := congrArg Rahmen.stopp stopped
    cases stopEq

theorem argsHaveNoMeasureCheck (slot : Nat) (args : List (TypedExpr scope)) :
    HasNoMeasureCheck (argsCode slot args).code := by
  induction args generalizing slot with
  | nil => exact hasNoMeasureCheckNil
  | cons arg args ih => exact hasNoMeasureCheckAppend (exprHasNoMeasureCheck slot arg.2) (ih _)

theorem optionHasNoMeasureCheck (slot : Nat) (value : OptionInitializer scope count) :
    HasNoMeasureCheck (optionCode slot value).code := by
  apply hasNoMeasureCheckAppend
  · cases value
    · exact hasNoMeasureCheckNil
    · exact exprHasNoMeasureCheck _ _
  · exact hasNoMeasureCheckSingle (fun _ h => by cases h)

theorem accessHasNoMeasureCheck (a : Access before after) :
    HasNoMeasureCheck (accessCode a).code := by
  cases a <;> simp only [accessCode, Fragment.anhaengen, Fragment.einzel]
  all_goals
    apply_rules [hasNoMeasureCheckAppend, exprHasNoMeasureCheck, hasNoMeasureCheckSingle]
  all_goals
    intro slot same
    cases same

theorem narrowHasNoMeasureCheck (source : Local scope (.int lo hi)) (lower upper : Int)
    (failure : NarrowFailure result scope) : HasNoMeasureCheck (narrowCode source lower upper failure).code := by
  change HasNoMeasureCheck ((narrowTest source.index lower upper (narrowFailureCode failure).code.length ++
    (narrowFailureCode failure).code) ++ [_])
  apply hasNoMeasureCheckAppend (hasNoMeasureCheckAppend ?_ ?_)
    (hasNoMeasureCheckSingle (fun _ same => by cases same))
  · have signedFree (n : Int) (slot : Nat) : signedLiteral 1 n ≠ .pruefeMass slot := by
      cases n <;> intro same <;> cases same
    intro slot member
    exact narrowTest_all (fun b => .pruefeMass slot ≠ b)
      (fun same => by cases same) (fun h => signedFree lower slot h.symm) (fun h => signedFree upper slot h.symm)
      (fun same => by cases same) (fun same => by cases same) (fun same => by cases same)
      (fun same => by cases same) (fun same => by cases same) _ member rfl
  · cases failure with
    | void => exact hasNoMeasureCheckSingle (fun _ same => by cases same)
    | value _ payload _ =>
      exact hasNoMeasureCheckAppend (exprHasNoMeasureCheck 0 payload)
        (hasNoMeasureCheckSingle (fun _ same => by cases same))

theorem hasNoMeasureCheckNotAt {code : List Befehl} {pc slot : Nat} (free : HasNoMeasureCheck code)
    (atPC : code[pc]? = some (Befehl.pruefeMass slot)) : False :=
  free slot (List.mem_iff_getElem?.mpr ⟨pc, atPC⟩)

/-- The elaborated body of a braced block contains no measure check. -/
theorem bracedBlockHasNoMeasureCheck (tree : BracedBlock result before) :
    HasNoMeasureCheck (bracedBlock tree).code := by
  refine @BracedBlock.rec result
    (fun _ _ t => HasNoMeasureCheck (stmt t).code)
    (fun _ _ t => HasNoMeasureCheck (block t).code)
    (fun _ t => HasNoMeasureCheck (bracedBlock t).code)
    (fun _ _ _ _ t => HasNoMeasureCheck (variantArms t).body.code)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?narrow ?_ ?_ ?_ ?_ ?_ ?_ ?_ before tree
  case narrow =>
    intros
    exact narrowHasNoMeasureCheck _ _ _ _
  all_goals
    intros
    first
    | assumption
    | apply accessHasNoMeasureCheck
    | (simp only [Fragment.mitScope, Fragment.mitGrenzen, Fragment.mitScope_code, Fragment.mitGrenzen_code,
        stmt, block, bracedBlock, variantArms, callCode, callInstruction, whileInstruction,
        forInstruction, releaseFragment, MatchCode.prepend, Bool.false_eq_true, if_false, if_true, Fragment.anhaengen,
        Fragment.einzel]
       try split
       all_goals
         apply_rules [optionHasNoMeasureCheck, argsHaveNoMeasureCheck, exprHasNoMeasureCheck,
           hasNoMeasureCheckNil, hasNoMeasureCheckAppend, hasNoMeasureCheckSingle]
       all_goals
         intro slot same
         cases same)

/-- A backward edge placed in a kernel body stays after that kernel's measure
    prologue. This is the public form of the layout bound at the body. -/
theorem measurePrologueBackEdge {kern : FunktionsKern} {m : Measure kern.koerper.1}
    (pre suffix : List Befehl) {pc : Nat} {b : Befehl}
    (within : pc < (bracedBlock kern.koerper.2.2).code.length)
    (head : (pre ++ (measurePrologue (some m)).code ++
      ((bracedBlock kern.koerper.2.2).code ++ suffix))[((pre ++ (measurePrologue (some m)).code).length + pc)]? = some b) :
    (pre ++ (measurePrologue (some m)).code).length ≤
      (pre ++ (measurePrologue (some m)).code).length + pc - b.rueckweite :=
  measurePrologue_rueckkante pre suffix within head

end Gabbro.Core.Beobachtung
