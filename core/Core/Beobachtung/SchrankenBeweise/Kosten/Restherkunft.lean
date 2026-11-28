module

public import Core.Beobachtung.SchrankenBeweise.Kosten.KostenEinrichtung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The entry of a typed operand prefix occurs in the very same context and
    crash-free run segment as the installer. The local walk ends at the
    reached counter, bound or measure instruction. -/
def KostenQuellpraefix {P : Plattform} {u : UnitMitSchranken}
    (ρ : Lauf (einheitMitSchranken P u)) (t : Nat) (c : Kontext) (r : Rahmen)
    (scope : Scope) (pre operand : List Befehl) (entryInfo : Rahmen → Prop) : Prop :=
  ∃ (a : Nat) (s : Zustand) (env : Ast.Umgebung scope),
    a ≤ t ∧ ρ.zeit.zustand a = some s ∧ FensterOhneAbsturzAussage P u ρ a t ∧
    (s.lokal c).pc = pre.length ∧ (s.lokal c).Aktiv ∧ (s.lokal c).traegt env ∧
    entryInfo (s.lokal c) ∧ (s.lokal c).WaechterHalten (pre ++ operand) ∧
    Rahmen.Lauf (pre ++ operand) (s.lokal c) r ∧ r.pc = (pre ++ operand).length

/-- The exact source occurrence and typed execution prefix of an installer.
    The loop cases retain the relocated table that owns the installed counter.
    The measure case retains the named activation and its source declaration. -/
inductive KostenInstallationsUrsprung {P : Plattform} {u : UnitMitSchranken}
    (ρ : Lauf (einheitMitSchranken P u)) (t : Nat) (c : Kontext) (r : Rahmen) : Befehl → Prop
  | whileBounded {scope result lo hi} (condition : Expr scope .bool) (bound : Expr scope (.int lo hi))
      (static : bound.static) (nonnegative : 0 ≤ lo) (handler : Identifier)
      (body : BracedBlock result scope) (pre post : Fragment)
      (code : (programm u.baum).code =
        ((pre.anhaengen (stmt (.whileBounded condition bound static nonnegative handler body))).anhaengen
          post).code)
      (table : (programm u.baum).schleifen =
        ((pre.anhaengen (stmt (.whileBounded condition bound static nonnegative handler body))).anhaengen
          post).schleifen)
      (origin : KostenQuellpraefix ρ t c r scope pre.code (expr 0 bound).code (fun _ => True)) :
      KostenInstallationsUrsprung ρ t c r (.setzePasszahl 0 ((expr 0 condition).code.length + 1))
  | forRange {scope result low lowHi highLo high} (name : Identifier) (ordinary : ordinaryLocal name)
      (lower : Expr scope (.int low lowHi)) (upper : Expr scope (.int highLo high))
      (static : lower.static ∧ upper.static) (handler : Option Identifier)
      (body : BracedBlock result (rangeBinding name low high :: scope)) (pre post : Fragment)
      (code : (programm u.baum).code =
        ((pre.anhaengen (stmt (.forRange name ordinary lower upper static handler body))).anhaengen
          post).code)
      (table : (programm u.baum).schleifen =
        ((pre.anhaengen (stmt (.forRange name ordinary lower upper static handler body))).anhaengen
          post).schleifen)
      (origin : KostenQuellpraefix ρ t c r scope pre.code
        ((expr 0 lower).code ++ (expr 1 upper).code) (fun _ => True)) :
      KostenInstallationsUrsprung ρ t c r
        (.forAnfang 0 1 (rangeBinding name low high).type ((bracedBlock body).code.length + 4)
          (BracedBlock.rangeUses name body).1 ((BracedBlock.rangeUses name body).2 && handler.isNone))
  | mass (name : Identifier) (kern : FunktionsKern) (m : Measure kern.koerper.1)
      (found : findeKern u.baum.2 name = some kern) (declared : kern.mass = some m)
      (pre post : List Befehl)
      (code : (programm u.baum).code = pre ++ (measurePrologue (some m)).code ++ post)
      (origin : KostenQuellpraefix ρ t c r kern.koerper.1 pre (expr 0 m.expression).code
        (fun entry => entry.funktion = some name)) :
      KostenInstallationsUrsprung ρ t c r (.pruefeMass 0)

theorem KostenInstallationsUrsprung.gueltig {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {t : Nat} {c : Kontext} {r : Rahmen} {b : Befehl}
    (source : KostenInstallationsUrsprung ρ t c r b) : KostenEinrichtung u.baum b r := by
  cases source with
  | whileBounded condition bound static nonnegative handler body pre post code table origin =>
    obtain ⟨_, _, env, _, _, _, position, active, typed, _, checked, walk, atSetup⟩ := origin
    exact (whileBounded_kostenEinrichtung_amEnde condition bound static nonnegative handler body
      pre post code table env position active typed checked walk atSetup).2
  | forRange name ordinary lower upper static handler body pre post code table origin =>
    obtain ⟨_, _, env, _, _, _, position, active, typed, _, checked, walk, atSetup⟩ := origin
    exact (forRange_kostenEinrichtung_amEnde name ordinary lower upper static handler body
      pre post code table env position active typed
      (by simpa only [List.append_assoc] using checked)
      (by simpa only [List.append_assoc] using walk)
      (by simpa only [List.append_assoc] using atSetup)).2
  | mass _ _ _ found declared pre _ _ origin =>
    obtain ⟨_, _, env, _, _, _, position, active, typed, owner, checked, walk, atSetup⟩ := origin
    have atCheck := atSetup.trans List.length_append
    exact (pruefeMass_kostenEinrichtung_amEnde found declared env pre position atCheck
      active typed owner checked walk).2

end Gabbro.Core.Beobachtung
