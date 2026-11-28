module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestSchritt

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The row at an index, or the enclosing tail once the fragment ends. -/
def restZeileOderEnde (rows : KostenRestProfil) (tail : KostenRestZeile)
    (i : Nat) : KostenRestZeile :=
  match rows[i]? with
  | some row => row
  | none => tail

/-- A profile fragment is true to its code: its length matches, its first row
    pays the whole static cost, and every loop test owns its pass entry, hands
    one pass to the body row and leaves the outer tail on exit. -/
def ProfilTreu (code : List Befehl) (base : Nat) (tail : KostenRestZeile)
    (cost : Nat) (rows : KostenRestProfil) : Prop :=
  rows.length = code.length ∧
  (∃ row, rows[0]? = some row ∧ row.paesse = tail.paesse ∧ row.fest = tail.fest + cost) ∧
  ∀ i b skip, code[i]? = some b →
    ((∃ src handler, b = .whileTest src skip handler) ∨ ∃ handler, b = .forTest skip handler) →
    ∃ atTest cycle tailP,
      rows[i]? = some atTest ∧
      atTest.paesse = (base + i, cycle) :: tailP ∧
      2 ≤ cycle ∧ 1 ≤ atTest.fest ∧
      (∃ bodyRow, rows[i + 1]? = some bodyRow ∧
        bodyRow.paesse = atTest.paesse ∧ bodyRow.fest + 1 ≤ atTest.fest + cycle) ∧
      (restZeileOderEnde rows tail (i + skip)).paesse = tailP ∧
      (restZeileOderEnde rows tail (i + skip)).fest + 1 ≤ atTest.fest

/-- A run of leading rows pays out its ticks from front to back. -/
private theorem vor_bei (tail : KostenRestZeile) (ticks pos : Nat) (h : pos < ticks) :
    (tail.vor ticks)[pos]? = some (tail.zahle (ticks - pos)) := by
  simp only [KostenRestZeile.vor, List.getElem?_map, List.getElem?_range, h,
    Option.some.injEq]
  congr 1

theorem stmtRestProfil_treu (oracle : Identifier → Nat → Option Nat)
    (pc : Nat) (T : KostenRestZeile) (s : Stmt result before after)
    (rows : KostenRestProfil) (built : stmtRestProfil oracle pc T s = some rows) :
    ∃ cost, schaetzeStmt oracle s = some cost ∧ ProfilTreu (stmt s).code pc T cost rows := by
  cases s with
  | whileBounded condition bound static nonnegative handler body =>
      simp only [stmtRestProfil] at built
      cases h : schaetzeBracedBlock oracle body with
      | none => simp [h] at built
      | some b =>
        simp only [h, Option.bind_eq_bind, Option.bind_some] at built
        let init := (expr 0 bound).code.length + 1
        let check := (expr 0 condition).code.length
        let pair := schleifenRestZeilen T (pc + init + check) init check b 0 (boundSchranke bound)
        change (bracedRestProfil oracle (pc + pair.1.length) pair.2 body).bind
          (fun inner => some (pair.1 ++ inner ++ [pair.2])) = some rows at built
        cases hrows : bracedRestProfil oracle (pc + pair.1.length) pair.2 body with
        | none => simp only [Option.bind_none] at built
        | some inner =>
          simp only [hrows, Option.bind_some, Option.some.injEq] at built
          subst rows
          refine ⟨fragmentKosten (expr 0 bound) + 1 +
            (boundSchranke bound + 1) * (fragmentKosten (expr 0 condition) + 1) +
            boundSchranke bound * (b + 1), ?_, ?_⟩
          · simp only [schleifenRestZeilen, h, check, init]
            sorry
          · sorry
  | _ => sorry

end Gabbro.Core.Beobachtung
