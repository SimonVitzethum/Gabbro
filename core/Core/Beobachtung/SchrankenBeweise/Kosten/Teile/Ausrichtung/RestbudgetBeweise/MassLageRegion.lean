/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/MassLageRegion.lean
  Subject:   Code-layout predicates that locate a frame's counter relative to a
             declared measure prologue, used by the mass-placement transport.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.MassLage
public import Core.Beobachtung.SchrankenBeweise.Kosten.KostenEinrichtung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The end of a declared kernel's measure prologue in the installed code. -/
def MassPrologEnde (u : Ast.Unit) {kern : FunktionsKern}
    (m : Measure kern.koerper.1) (ende : Nat) : Prop :=
  ∃ pre post header, (programm u).code =
      (pre ++ [header]) ++ (measurePrologue (some m)).code ++ post ∧
    ende = ((pre ++ [header]) ++ (measurePrologue (some m)).code).length

/-- A counter is in the body of a declared kernel when it is at or past the
    end of that kernel's measure prologue. -/
def MassImRumpf (u : Ast.Unit) {kern : FunktionsKern}
    (m : Measure kern.koerper.1) (pc : Nat) : Prop :=
  ∃ ende, MassPrologEnde u m ende ∧ ende ≤ pc

/-- A counter is in the prologue of a declared kernel when it lies after the
    function address and before the end of that kernel's measure prologue. -/
def MassImProlog (u : Ast.Unit) {kern : FunktionsKern}
    (m : Measure kern.koerper.1) (pc : Nat) : Prop :=
  ∃ pre post header, (programm u).code =
      (pre ++ [header]) ++ (measurePrologue (some m)).code ++ post ∧
    pre.length + 1 ≤ pc ∧ pc < ((pre ++ [header]) ++ (measurePrologue (some m)).code).length

/-- Every declared kernel with a measure has a prologue end. -/
theorem MassPrologEnde.exists {u : Ast.Unit} {name : Identifier} {kern : FunktionsKern}
    {m : Measure kern.koerper.1} (found : findeKern u.2 name = some kern)
    (declared : kern.mass = some m) : ∃ ende, MassPrologEnde u m ende := by
  obtain ⟨pre, post, header, layout⟩ := findeKern_measurePrologue (u := u) found declared
  exact ⟨((pre ++ [header]) ++ (measurePrologue (some m)).code).length, pre, post, header, layout, rfl⟩

/-- The prologue end is determined by the code. -/
theorem MassPrologEnde.unique {u : Ast.Unit} {kern : FunktionsKern}
    {m : Measure kern.koerper.1} (left : MassPrologEnde u m a)
    (right : MassPrologEnde u m b) : a = b := by
  obtain ⟨pre, post, header, layout, rfl⟩ := left
  obtain ⟨pre', post', header', layout', eq⟩ := right
  have lenEq : (pre ++ [header] ++ (measurePrologue (some m)).code).length =
      (pre' ++ [header'] ++ (measurePrologue (some m)).code).length := by
    exact congrArg List.length (layout.symm.trans layout')
  exact lenEq.trans eq.symm

/-- The counter immediately after a reached measure check is in the body of the
    kernel that owns the check. -/
theorem pruefeMass_nachfolger_imRumpf {u : Ast.Unit} {pc slot : Nat}
    (head : (programm u).code[pc]? = some (.pruefeMass slot))
    (nodup : ((alleFunktionen u.2).map Subtype.val).Nodup) :
    ∃ name kern m, findeKern u.2 name = some kern ∧ kern.mass = some m ∧
      MassImRumpf u m (pc + 1) := by
  obtain ⟨name, kern, m, pre, post, mem, foundMaybe, declared, header,
    tail, code, position, zero⟩ := programm_pruefeMass_herkunft (u := u) head
  have found := foundMaybe nodup
  obtain ⟨earlier, params, result, globals, skip, calls, effects, preEq⟩ := header
  rw [preEq] at code position
  refine ⟨name, kern, m, found, declared, ?_⟩
  refine ⟨(earlier ++ [.definiere name params result globals skip true calls effects]).length +
      (measurePrologue (some m)).code.length, ?_, ?_⟩
  · exact ⟨earlier, post, .definiere name params result globals skip true calls effects,
      code, rfl⟩
  · have prologLen : (measurePrologue (some m)).code.length =
        (expr 0 m.expression).code.length + 1 := by
      simp only [measurePrologue, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_singleton]
    simp only [List.length_append, List.length_singleton] at position ⊢
    omega

end Gabbro.Core.Beobachtung
