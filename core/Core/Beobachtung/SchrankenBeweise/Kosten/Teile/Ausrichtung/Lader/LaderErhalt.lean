module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderLauf

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Expression code never installs a function definition. -/
theorem Ausdruckscode.keinDefiniere {code : List Befehl} (h : Ausdruckscode code) :
    ∀ i b, code[i]? = some b →
      ∀ name ps res g skip m calls eff, b ≠ .definiere name ps res g skip m calls eff := by
  intro i b lookup name ps res g skip m calls eff hb
  have step := h i b lookup
  rcases step.2 (Rahmen.start []) with ⟨_, _, preserved⟩ | stopped
  · rw [hb] at preserved
    simp only [Befehl.auswerten] at preserved
    injection preserved with hpc
    · simp only [Rahmen.start] at hpc
  · rw [hb] at stopped
    rw [Befehl.auswerten] at stopped
    simp only [Rahmen.halt, Option.some.injEq, reduceCtorEq, false_and] at stopped

/-- The straight-line band of a non-function declaration keeps its owner,
    continuation stack and stays inside the band. -/
def BandEigenschaft (tree : Decl before after) : Prop :=
  match tree with
  | Decl.function _ _ _ _ _ _ _ _ _ _ => True
  | Decl.asyncFunction _ => True
  | _ => ∀ (i : Nat) (b : Befehl) (frame : Rahmen) (live : Nat → Bool) (v : Int),
      (decl tree).code[i]? = some b → i + 1 < (decl tree).code.length →
      let out := b.uebertrag frame live v
      out.Aktiv → out.funktion = frame.funktion ∧ out.fortsetzungen = frame.fortsetzungen ∧
        out.pc ≤ frame.pc + ((decl tree).code.length - 1 - i)

private theorem bandEigenschaft (tree : Decl before after) : BandEigenschaft tree := by
  cases tree with
  | function name ordinary parameters result valid measure body distinct returns effects => trivial
  | asyncFunction args => trivial
  | constant name ordinary written valid value static fits =>
      simp only [BandEigenschaft, decl, Fragment.anhaengen, Fragment.einzel]
      intro i b frame live v lookup inside active
      by_cases inExpr : i < (expr 0 value).code.length
      · have exprLookup : (expr 0 value).code[i]? = some b := by
          rw [List.getElem?_append_left inExpr] at lookup
          exact lookup
        have step := (expr_ausdruckscode 0 value) i b exprLookup
        have outEq : b.uebertrag frame live v = b.auswerten frame := by
          cases b <;> rfl
        rw [outEq] at active ⊢
        rcases step.2 frame with ⟨lt, within, preserved⟩ | halted
        · rw [halted] at active
          exact (halt_nichtAktiv frame _ active).elim
        · have funEq := congrArg Rahmen.funktion preserved
          have stackEq := congrArg Rahmen.fortsetzungen preserved
          rw [funEq, stackEq]
          refine ⟨rfl, rfl, ?_⟩
          have lenEq : (expr 0 value).code.length + 1 - 1 - i =
              (expr 0 value).code.length - i := by omega
          rw [lenEq]
          omega
      · have lastEq : i = (expr 0 value).code.length := by omega
        subst i
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at lookup
        subst b
        simp only [Befehl.uebertrag, Befehl.auswerten]
        refine ⟨rfl, rfl, ?_⟩
        omega
  | _ =>
      simp only [BandEigenschaft, decl, Fragment.mitScope_code, Fragment.einzel]
      intro i b frame live v lookup inside active
      omega

/-- Straight-line declaration code never has a definition header. -/
private theorem band_keinDefiniere (tree : Decl before after)
    (notFun : (LaderDeclCode tree).length = (decl tree).code.length) :
    ∀ i b, (decl tree).code[i]? = some b →
      ∀ name ps res g skip m calls eff, b ≠ .definiere name ps res g skip m calls eff := by
  cases tree with
  | function _ _ _ _ _ _ _ _ _ _ => simp only [LaderDeclCode] at notFun; omega
  | asyncFunction _ => simp only [LaderDeclCode] at notFun; omega
  | constant name ordinary written valid value static fits =>
      simp only [decl, Fragment.anhaengen, Fragment.einzel] at *
      intro i b lookup
      by_cases inExpr : i < (expr 0 value).code.length
      · exact Ausdruckscode.keinDefiniere (expr_ausdruckscode 0 value) i b
          (by rw [List.getElem?_append_left inExpr] at lookup; exact lookup)
      · have lastEq : i = (expr 0 value).code.length := by omega
        subst i
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at lookup
        subst b
        intro h
        cases h
  | _ =>
      simp only [decl, Fragment.mitScope_code, Fragment.einzel] at *
      intro i b lookup
      have lastEq : i = 0 := by omega
      subst i
      simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
      subst b
      intro h
      cases h

end Gabbro.Core.Beobachtung
