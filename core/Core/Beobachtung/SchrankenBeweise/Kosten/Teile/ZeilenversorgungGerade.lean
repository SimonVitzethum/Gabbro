module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Zeilenversorgung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem bind_some_versorgung {α β : Type} {x : Option α} {f : α → Option β}
    (P : β → Prop) (step : ∀ a, x = some a → ∀ b, f a = some b → P b) :
    ∀ b, x.bind f = some b → P b := by
  intro b eq
  cases h : x with
  | none =>
      simp only [h, Option.bind_eq_bind, Option.bind_none] at eq
      cases eq
  | some a =>
      simp only [h, Option.bind_eq_bind, Option.bind_some] at eq
      exact step a h b eq

/-- The statements lowered to one straight-line `vor` profile. -/
def GeradeStmt (s : Stmt result before after) : Prop :=
  match s with
  | .whileBounded .. | .forRange .. | .ite .. | .variantMatch .. => False
  | _ => True

/-- The estimator cost of a straight-line statement covers its code length. -/
theorem schaetzeStmt_gerade_laenge_le {oracle : Identifier → Nat → Option Nat}
    (ok : ∀ name site v, oracle name site = some v → site ≤ v)
    {s : Stmt result before after} (gerade : GeradeStmt s) {cost : Nat}
    (h : schaetzeStmt oracle s = some cost) : (stmt s).code.length ≤ cost :=
  match s with
  | .whileBounded .. => by simp only [GeradeStmt] at gerade
  | .forRange .. => by simp only [GeradeStmt] at gerade
  | .ite .. => by simp only [GeradeStmt] at gerade
  | .variantMatch .. => by simp only [GeradeStmt] at gerade
  | .directCall call => by
      simp only [schaetzeStmt] at h
      have hle := ok call.name (fragmentKosten (callCode call none)) cost h
      simpa only [stmt, Fragment.mitScope_code, fragmentKosten_laenge] using hle
  | .bindDirect _ _ written _ call => by
      simp only [schaetzeStmt] at h
      have hle := ok call.name (fragmentKosten (callCode call (some written.type))) cost h
      simpa only [stmt, Fragment.mitScope_code, fragmentKosten_laenge] using hle
  | .forever .. => by
      simp only [schaetzeStmt] at h
      cases h
  | s => by
      have h' : fragmentKosten (stmt s) = cost := by simpa only [schaetzeStmt] using h
      rw [fragmentKosten_laenge] at h'
      omega

/-- A straight-line statement's row supply follows its code and its estimator
    cost: the rows form a `vor` chain, each successor releases a tick with the
    same pass list, the first row is the tail plus the whole cost, and the last
    row is still above the tail. -/
theorem stmtRestProfil_versorgung_gerade
    (oracle : Identifier → Nat → Option Nat)
    (oracleOk : ∀ name site v, oracle name site = some v → site ≤ v)
    (pc : Nat) (tail : KostenRestZeile) (s : Stmt result before after)
    (cost : Nat) (hcost : schaetzeStmt oracle s = some cost)
    (gerade : GeradeStmt s) :
    ∀ rows, stmtRestProfil oracle pc tail s = some rows →
      Zeilenversorgung (stmt s).code rows tail cost := by
  intro rows eq
  have lenLe : (stmt s).code.length ≤ cost := schaetzeStmt_gerade_laenge_le oracleOk gerade hcost
  match s with
  | .whileBounded .. => simp only [GeradeStmt] at gerade
  | .forRange .. => simp only [GeradeStmt] at gerade
  | .ite .. => simp only [GeradeStmt] at gerade
  | .variantMatch .. => simp only [GeradeStmt] at gerade
  | _ =>
      simp only [stmtRestProfil, hcost] at eq
      subst rows
      apply zeilenversorgung_vor_bei (tail.zahle (cost - (stmt s).code.length)) tail
        (stmt s).code rfl
      · simp only [KostenRestZeile.zahle]
      · rfl
      · simp only [KostenRestZeile.zahle]
        omega

end Gabbro.Core.Beobachtung
