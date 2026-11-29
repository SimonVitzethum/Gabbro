/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/GlobaleLage.lean
  Subject:   Static bookkeeping of global extensions. The five declaration forms
             that prepend to the runtime global store are exactly the ones that
             prepend a binding to the declaration scope; their count in a unit
             prefix is the height gained by that prefix.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.ScopeBeiNullBlock

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- The commands whose evaluation prepends one entry to `globale`. -/
def verlaengertGlobale : Befehl → Bool
  | .bindeWert _ _ true => true
  | .definiereRecord .. | .definiereVariante .. | .definiereTraeger ..
  | .definiereEffektgruppe .. => true
  | _ => false

/-- The source declarations that emit exactly one such command. -/
def verlaengertGlobaleDekl : Decl before after → Bool
  | .constant .. | .record .. | .tagged .. | .table .. | .effectGroup .. => true
  | _ => false

/-- One global extension per global declaration, zero otherwise. -/
def globaleDeklZahl : Decl before after → Nat
  | .constant .. | .record .. | .tagged .. | .table .. | .effectGroup .. => 1
  | _ => 0

/-- Number of global-extending declarations in a unit prefix. -/
def zaehleGlobaleDekl : UnitBody before after → Nat
  | .done => 0
  | .step first rest => globaleDeklZahl first + zaehleGlobaleDekl rest

theorem zaehleGlobaleDekl_eq (body : UnitBody before after) :
    after.length = before.length + zaehleGlobaleDekl body := by
  induction body with
  | done =>
      simp only [zaehleGlobaleDekl, Nat.add_zero]
  | step first rest ih =>
      cases first <;>
        simp only [zaehleGlobaleDekl, globaleDeklZahl, List.length_cons,
          Nat.zero_add, Nat.add_assoc] at ih ⊢ <;> omega

theorem verlaengertGlobale_auswerten_laenge (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (h : verlaengertGlobale b = true) :
    (b.auswerten r live).globale.length = r.globale.length + 1 := by
  cases b with
  | bindeWert src typ global =>
      simp only [verlaengertGlobale] at h
      cases global <;> simp only [Bool.false_eq_true, reduceCtorEq] at h
      simp only [Befehl.auswerten, verlaengertGlobale, List.length_cons, if_true]
  | definiereRecord name labels types =>
      simp only [Befehl.auswerten, Rahmen.installSchema, List.length_cons]
  | definiereVariante name labels cases =>
      simp only [Befehl.auswerten, Rahmen.installSchema, List.length_cons]
  | definiereTraeger count labels layout exported =>
      simp only [Befehl.auswerten, Rahmen.installSchema, List.length_cons]
  | definiereEffektgruppe effects =>
      simp only [Befehl.auswerten, Rahmen.installSchema, List.length_cons]
  | _ => simp only [verlaengertGlobale, Bool.false_eq_true] at h

end Gabbro.Core.Ast.InternalState
