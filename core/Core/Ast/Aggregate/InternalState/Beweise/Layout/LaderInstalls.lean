/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/LaderInstalls.lean
  Subject:   Discharge the install premise of the function-bound invariant from
             the loader counting invariant at a definition header, and lift the
             entry-height theorem to that setting. The loader-position and
             counting premises are explicit: `laderLage_lauf` (the run-level
             loader-position invariant) is not available in the model yet.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.LaderKopfZaehlung
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.FunktionsEintrittUnbedingt
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderLauf
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

/-- The globals of a loader frame cover every extension in the executed program
    prefix. The rule applies only to an unactivated frame at a loader position. -/
def LaderZaehlung (u : Ast.Unit) (r : Rahmen) : Prop :=
  r.funktion = none → LaderPcUnit u r.pc →
    zaehleVerlaengert ((programm u).code.take r.pc) ≤ r.globale.length

/-- The header's globals operand fits the acting frame's globals: the operand is
    the extension count of the executed prefix and the loader invariant bounds
    that count by the globals already installed. -/
theorem installs_aus_laderZaehlung (p : Fragment) (P : Plattform)
    (bounds : Beobachtung.Schrankendaten Nat Rahmen)
    {ρ : Lauf (p.einheit P bounds)} {h : Katalog.Umgebung}
    (run : Laeufe (p.einheit P bounds) h ρ)
    (u : Ast.Unit) (codeEq : p.code = (programm u).code)
    (lager : ∀ (t : Nat) (s : Zustand) (c : Kontext),
      ρ.zeit.zustand t = some s →
      ∀ name ps res g skip m calls eff,
        kopf p.code s c = some (.definiere name ps res g skip m calls eff) →
          (s.lokal c).funktion = none ∧ LaderPcUnit u (s.lokal c).pc)
    (zaehl : ∀ (t : Nat) (s : Zustand), ρ.zeit.zustand t = some s →
      ∀ c, LaderZaehlung u (s.lokal c))
    (t : Nat) (s : Zustand) (c : Kontext) (b : Befehl)
    (atCut : ρ.zeit.zustand t = some s)
    (head : kopf p.code s c = some b)
    (tick : ∃ spurv, ρ.zeit.spur t = some (.kontext c (), spurv))
    {name ps res g skip m calls eff}
    (bEq : b = Befehl.definiere name ps res g skip m calls eff) :
    g ≤ (s.lokal c).globale.length := by
  subst b
  have headPos := kopf_position head
  rw [codeEq] at headPos
  obtain ⟨unactivated, position⟩ :=
    lager t s c atCut name ps res g skip m calls eff head
  have bound := zaehl t s atCut c unactivated position
  have counted := definiere_globale_zaehle_unit u position headPos
  omega

/-- The function-bound invariant without a separate install premise, under the
    two explicit loader premises. -/
theorem funktionenPassen_lauf_ohne_installs (p : Fragment) (P : Plattform)
    (bounds : Beobachtung.Schrankendaten Nat Rahmen)
    {ρ : Lauf (p.einheit P bounds)} {h : Katalog.Umgebung}
    (run : Laeufe (p.einheit P bounds) h ρ)
    (u : Ast.Unit) (codeEq : p.code = (programm u).code)
    (lager : ∀ (t : Nat) (s : Zustand) (c : Kontext),
      ρ.zeit.zustand t = some s →
      ∀ name ps res g skip m calls eff,
        kopf p.code s c = some (.definiere name ps res g skip m calls eff) →
          (s.lokal c).funktion = none ∧ LaderPcUnit u (s.lokal c).pc)
    (zaehl : ∀ (t : Nat) (s : Zustand), ρ.zeit.zustand t = some s →
      ∀ c, LaderZaehlung u (s.lokal c))
    (t : Nat) (cut : ρ.zeit.zustand t = some s) : ∀ c, FunktionenPassen (s.lokal c) := by
  apply funktionenPassen_lauf p P bounds run _ t cut
  intro t' s' c' b atCut head tick name ps res g skip m calls eff bEq
  exact installs_aus_laderZaehlung p P bounds run u codeEq lager zaehl
    t' s' c' b atCut head tick (name := name) (ps := ps) (res := res) (g := g)
    (skip := skip) (m := m) (calls := calls) (eff := eff) bEq

private theorem finde_mem {funktionen : List Funktion} {name : Identifier} {callee : Funktion}
    (h : Funktion.finde funktionen name = some callee) : callee ∈ funktionen := by
  unfold Funktion.finde at h
  exact List.mem_of_find?_eq_some h

/-- The entry height at a reached function body without a separate install
    premise, under the two explicit loader premises. -/
theorem funktionsEintritt_laenge_lauf_ohne_installs (p : Fragment) (P : Plattform)
    (bounds : Beobachtung.Schrankendaten Nat Rahmen)
    {ρ : Lauf (p.einheit P bounds)} {h : Katalog.Umgebung}
    (run : Laeufe (p.einheit P bounds) h ρ)
    (u : Ast.Unit) (codeEq : p.code = (programm u).code)
    (lager : ∀ (t : Nat) (s : Zustand) (c : Kontext),
      ρ.zeit.zustand t = some s →
      ∀ name ps res g skip m calls eff,
        kopf p.code s c = some (.definiere name ps res g skip m calls eff) →
          (s.lokal c).funktion = none ∧ LaderPcUnit u (s.lokal c).pc)
    (zaehl : ∀ (t : Nat) (s : Zustand), ρ.zeit.zustand t = some s →
      ∀ c, LaderZaehlung u (s.lokal c))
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
  apply funktionsEintritt_laenge before parameters callee args (s.lokal c).globale hparams hkonst
  · rw [rufArgumente_laenge (s.lokal c) 0 callee.parameter callee.parameter args hargconv, hparams]
    simp only [List.length_map]
  · exact funktionenPassen_lauf_ohne_installs p P bounds run u codeEq lager zaehl t cut c
      callee (finde_mem hfind)

end Gabbro.Core.Ast.InternalState
