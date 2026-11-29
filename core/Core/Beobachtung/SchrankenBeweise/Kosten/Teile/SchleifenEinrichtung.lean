module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget
import Core.Ast.Program.Control

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The loop-start cost class selects exactly the two setup instructions. -/
theorem kostenTaktart_schleifenStart_iff (b : Befehl) :
    kostenTaktart b = .schleifenStart ↔
      (∃ src dist, b = .setzePasszahl src dist) ∨
        ∃ lower upper index skip shadow missing,
          b = .forAnfang lower upper index skip shadow missing := by
  constructor
  · intro art
    cases b <;> simp only [kostenTaktart] at art ⊢
    all_goals first | exact Or.inl ⟨_, _, rfl⟩ | exact Or.inr ⟨_, _, _, _, _, _, rfl⟩ | cases art
  · rintro (⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩)
    · rfl
    · rfl

private theorem setzePasszahl_nichtAusdruck (src dist room : Nat) :
    ¬ (Befehl.setzePasszahl src dist).Ausdrucksschritt room := by
  intro step
  let value : Ganzzahl := ⟨0, 0, ⟨0, le_rfl, le_rfl⟩⟩
  let r : Rahmen := { Rahmen.start [] with
    temp := fun i => if i = src then some (Ganzzahl.pack value) else none }
  have read : r.zahl src = some value := by
    simp only [Rahmen.zahl, r, if_true, Option.bind_some, Ganzzahl.pack, alsGanzzahl]
  have effect := step.2 r
  simp only [Befehl.auswerten, read, Id.run] at effect
  rcases effect with ⟨_, _, preserves⟩ | halted
  · have counters := congrArg Rahmen.zaehler preserves
    have atDist := congrFun counters dist
    simp only [r, Rahmen.start, Nat.zero_add, Function.update_self] at atDist
    cases atDist
  · cases halted

private theorem expr_ohneSetzePasszahl (slot : Nat) (e : Expr scope type) :
    ∀ src dist, Befehl.setzePasszahl src dist ∉ (expr slot e).code := by
  intro src dist present
  obtain ⟨i, lookup⟩ := List.mem_iff_getElem?.mp present
  have shape := (expr_ausdruckscode slot e) i _ lookup
  exact setzePasszahl_nichtAusdruck src dist _ shape

/-- The dynamic gap in the loop-installer origin proof. A supplied operand-entry
    witness reconstructs one elaborated loop occurrence with its source position,
    relocated table and typed prefix walk, for either elaboration form. -/
def SchleifenEintrittAussage (P : Plattform) (u : UnitMitSchranken)
    (ρ : Lauf (einheitMitSchranken P u)) (t : Nat) (c : Kontext) (r : Rahmen) (b : Befehl) : Prop :=
  (∃ (scope : Scope) (result : Option (Ty .value)) (lo hi : Int) (condition : Expr scope .bool)
      (bound : Expr scope (.int lo hi)) (static : bound.static) (nonnegative : 0 ≤ lo)
      (handler : Identifier) (body : BracedBlock result scope) (pre post : Fragment),
      b = .setzePasszahl 0 ((expr 0 condition).code.length + 1) ∧
      (programm u.baum).code =
        ((pre.anhaengen (stmt (.whileBounded condition bound static nonnegative handler body))).anhaengen post).code ∧
      (programm u.baum).schleifen =
        ((pre.anhaengen (stmt (.whileBounded condition bound static nonnegative handler body))).anhaengen post).schleifen ∧
      r.pc = (pre.code ++ (expr 0 bound).code).length ∧
      ∃ (a : Nat) (s : Zustand) (env : Umgebung scope),
        a ≤ t ∧ ρ.zeit.zustand a = some s ∧ FensterOhneAbsturzAussage P u ρ a t ∧
        (s.lokal c).pc = pre.code.length ∧ (s.lokal c).Aktiv ∧ (s.lokal c).traegt env ∧
        (s.lokal c).WaechterHalten (pre.code ++ (expr 0 bound).code) ∧
        Rahmen.Lauf (pre.code ++ (expr 0 bound).code) (s.lokal c) r) ∨
  (∃ (scope : Scope) (result : Option (Ty .value)) (low lowHi highLo high : Int)
      (name : Identifier) (ordinary : ordinaryLocal name)
      (lower : Expr scope (.int low lowHi)) (upper : Expr scope (.int highLo high))
      (static : lower.static ∧ upper.static) (handler : Option Identifier)
      (body : BracedBlock result (rangeBinding name low high :: scope)) (pre post : Fragment),
      b = .forAnfang 0 1 (rangeBinding name low high).type ((bracedBlock body).code.length + 4)
        (BracedBlock.rangeUses name body).1 ((BracedBlock.rangeUses name body).2 && handler.isNone) ∧
      (programm u.baum).code =
        ((pre.anhaengen (stmt (.forRange name ordinary lower upper static handler body))).anhaengen post).code ∧
      (programm u.baum).schleifen =
        ((pre.anhaengen (stmt (.forRange name ordinary lower upper static handler body))).anhaengen post).schleifen ∧
      r.pc = (pre.code ++ ((expr 0 lower).code ++ (expr 1 upper).code)).length ∧
      ∃ (a : Nat) (s : Zustand) (env : Umgebung scope),
        a ≤ t ∧ ρ.zeit.zustand a = some s ∧ FensterOhneAbsturzAussage P u ρ a t ∧
        (s.lokal c).pc = pre.code.length ∧ (s.lokal c).Aktiv ∧ (s.lokal c).traegt env ∧
        (s.lokal c).WaechterHalten (pre.code ++ (expr 0 lower).code ++ (expr 1 upper).code) ∧
        Rahmen.Lauf (pre.code ++ (expr 0 lower).code ++ (expr 1 upper).code) (s.lokal c) r)

/-- Every supplied operand-entry witness closes the pinned loop-installer origin. -/
theorem kostenSchleifenEinrichtung_ausEintritt
    (eintritt : ∀ (P : Plattform) (u : UnitMitSchranken),
      Akzeptiert (einheitMitSchranken P u) →
      ∀ {h : Umgebung} {ρ : Lauf (einheitMitSchranken P u)},
      Laeufe (einheitMitSchranken P u) h ρ →
      ∀ (t : Nat) (s : Zustand) (c : Kontext) (b : Befehl),
      ρ.zeit.zustand t = some s → (kostenGrenzen u.baum).ZustandGut s →
      (programm u.baum).code[(s.lokal c).pc]? = some b →
      (∃ spurv, ρ.zeit.spur t = some (.kontext c (), spurv)) →
      kostenTaktart b = .schleifenStart → SchleifenEintrittAussage P u ρ t c (s.lokal c) b) :
    KostenSchleifenEinrichtungAussage := by
  intro P u accepted h ρ run t s c b first good head tick art
  obtain ⟨spurv, seen⟩ := tick
  obtain witness | witness := eintritt P u accepted run t s c b first good head ⟨spurv, seen⟩ art
  · obtain ⟨scope, result, lo, hi, condition, bound, static, nonnegative, handler, body,
      pre, post, rfl, code, table, atSetup, a, entry, env, lower, loaded, window,
      position, entryActive, typed, checked, walk⟩ := witness
    exact KostenInstallationsUrsprung.whileBounded condition bound static nonnegative
      handler body pre post code table
      ⟨a, entry, env, lower, loaded, window, position, entryActive, typed, trivial, checked,
        walk, atSetup⟩
  · obtain ⟨scope, result, low, lowHi, highLo, high, name, ordinary, lowerExpr, upperExpr,
      static, handler, body, pre, post, rfl, code, table, atSetup,
      a, entry, env, lower, loaded, window, position, entryActive, typed, checked, walk⟩ := witness
    exact KostenInstallationsUrsprung.forRange name ordinary lowerExpr upperExpr static handler
      body pre post code table
      ⟨a, entry, env, lower, loaded, window, position, entryActive, typed, trivial,
        by simpa only [List.append_assoc] using checked,
        by simpa only [List.append_assoc] using walk,
        by simpa only [List.append_assoc] using atSetup⟩

end Gabbro.Core.Beobachtung
