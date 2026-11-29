/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/FunktionsEintrittUnbedingt.lean
  Subject:   The entry-local height at a reached function body. The caller-side
             function-bound invariant discharges the globals premise, so no
             separate length hypothesis remains at the entry.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.GlobaleLageLauf
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

private theorem finde_mem {funktionen : List Funktion} {name : Identifier} {callee : Funktion}
    (h : Funktion.finde funktionen name = some callee) : callee ∈ funktionen := by
  unfold Funktion.finde at h
  exact List.mem_of_find?_eq_some h

/-- At a reached entry the declared function scope and the written arguments
     alone fix the local height; the bound on the callee's constants comes from
     the caller's installed functions. -/
theorem funktionsEintritt_laenge_eintritt {before : Scope}
    (parameters : List (Parameter before)) (frame : Rahmen) (name : Identifier)
    (callee : Funktion) (args : List (Option Dynamisch))
    (hfind : Funktion.finde frame.funktionen name = some callee)
    (hparams : callee.parameter = parameters.map (fun p => p.written.type))
    (hargconv : frame.rufArgumente 0 callee.parameter callee.parameter = some args)
    (hkonst : callee.konstanten = before.length)
    (gut : FunktionenPassen frame) :
    (args.reverse ++ frame.globale.drop (frame.globale.length - callee.konstanten)).length =
      (functionScope before parameters).length := by
  apply funktionsEintritt_laenge before parameters callee args frame.globale hparams hkonst
  · rw [rufArgumente_laenge frame 0 callee.parameter callee.parameter args hargconv, hparams]
    simp only [List.length_map]
  · exact gut callee (finde_mem hfind)

/-- The same statement at every cut of a run, once the header-install premise
     has been supplied. -/
theorem funktionsEintritt_laenge_lauf (p : Fragment) (P : Plattform)
    (bounds : Beobachtung.Schrankendaten Nat Rahmen)
    {ρ : Lauf (p.einheit P bounds)} {h : Katalog.Umgebung}
    (run : Laeufe (p.einheit P bounds) h ρ)
    (installs : ∀ t (s : Zustand) c b, ρ.zeit.zustand t = some s →
      kopf p.code s c = some b →
      (∃ spurv, ρ.zeit.spur t = some (.kontext c (), spurv)) →
      ∀ name ps res g skip m calls eff,
        b = Befehl.definiere name ps res g skip m calls eff →
          g ≤ (s.lokal c).globale.length)
    (t : Nat) (cut : ρ.zeit.zustand t = some s) (c : Kontext)
    {before : Scope} (parameters : List (Parameter before)) (name : Identifier)
    (callee : Funktion) (args : List (Option Dynamisch))
    (hfind : Funktion.finde (s.lokal c).funktionen name = some callee)
    (hparams : callee.parameter = parameters.map (fun p => p.written.type))
    (hargconv : (s.lokal c).rufArgumente 0 callee.parameter callee.parameter = some args)
    (hkonst : callee.konstanten = before.length) :
    (args.reverse ++ (s.lokal c).globale.drop
      ((s.lokal c).globale.length - callee.konstanten)).length =
      (functionScope before parameters).length := by
  exact funktionsEintritt_laenge_eintritt parameters (s.lokal c) name callee args
    hfind hparams hargconv hkonst (funktionenPassen_lauf p P bounds run installs t cut c)

end Gabbro.Core.Ast.InternalState
