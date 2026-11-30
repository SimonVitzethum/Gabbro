module

public import Core.Linken.Aussage
public import Core.Linken.Montage.EintritteImBand
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.EintritteLeer

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Beobachtung
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- Every elaborated source category declares no context entry. -/
theorem quelle_ohneEintritte (category : Category) (tree : category.Tree) :
    OhneEintritte (Semantik.fragment category tree) := by
  cases category with
  | expression scope =>
      exact ohneEintritte_mitGrenzen _ _ _ (expr_ohneEintritte 0 tree.2)
  | statement scope result =>
      exact ohneEintritte_mitGrenzen _ _ _ (stmt_ohneEintritte tree.2)
  | block scope result =>
      exact ohneEintritte_mitGrenzen _ _ _ (bracedBlock_ohneEintritte tree)
  | unit =>
      simpa only [Semantik.fragment, programmMitInvarianten, OhneEintritte] using
        programm_ohneEintritte tree
  | declaration scope =>
      exact ohneEintritte_mitGrenzen _ _ _ (decl_ohneEintritte tree.2)

/-- Every source-bearing module declares no context entry in its standalone fragment. A raw
    module is excluded by its `hatQuelle` flag; every elaborated source path is entry-free. -/
theorem modul_ohneEintritte (m : Modul) (h : m.hatQuelle = true) : OhneEintritte m.fragment := by
  obtain ⟨name, inhalt, exporte, importe⟩ := m
  cases inhalt with
  | roh p => cases h
  | quelle category tree =>
      simpa only [Modul.fragment, Modul.bindefragment] using quelle_ohneEintritte category tree
  | bibliothek tree =>
      simpa only [Modul.fragment, Modul.bindefragment] using
        (ohneEintritte_anhaengen (unitBody_ohneEintritte tree.2) (ohneEintritte_einzel _))
  | mitInvarianten u =>
      simpa only [Modul.fragment, Modul.bindefragment, programmMitInvarianten, OhneEintritte] using
        programm_ohneEintritte u.baum

/-- A successful link forces every module entry declaration to lie inside its own module: the link
    check accepts only source modules, and source elaboration declares no entries at all. -/
theorem eintritteImModul_aus_link (plan : Bauplan) (frag : Fragment)
    (hlink : linke plan = some frag) : EintritteImModulAussage plan := by
  obtain ⟨hok, _⟩ := linke_eq_some hlink
  have hquellen : plan.module.all Modul.hatQuelle = true := by
    simp only [bauplanOk, Bool.and_eq_true] at hok
    tauto
  intro m hm c p hp
  have hn := modul_ohneEintritte m (List.all_eq_true.mp hquellen m hm) c
  rw [hn] at hp
  cases hp

end Gabbro.Core.Linken
