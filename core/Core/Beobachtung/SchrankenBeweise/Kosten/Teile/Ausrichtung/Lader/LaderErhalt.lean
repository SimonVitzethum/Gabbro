module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderLauf

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Expression code never installs a definition header. -/
theorem Ausdruckscode.keinDefiniere {code : List Befehl} (h : Ausdruckscode code) :
    ∀ i b, code[i]? = some b →
      ∀ name ps res g skip m calls eff, b ≠ Befehl.definiere name ps res g skip m calls eff := by
  intro i b lookup name ps res g skip m calls eff hb
  have step := h i b lookup
  rcases step.2 (Rahmen.start []) with advances | stopped
  · have funEq := congrArg Rahmen.funktionen advances.2.2
    rw [hb] at funEq
    simp only [Befehl.auswerten, Rahmen.start] at funEq
    cases funEq
  · have stopEq := congrArg Rahmen.stopp stopped
    rw [hb] at stopEq
    simp only [Befehl.auswerten, Rahmen.halt, Option.some.injEq, reduceCtorEq, false_and] at stopEq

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
  | function name ordinary parameters result valid measure body distinct returns effects =>
      trivial
  | asyncFunction args => trivial
  | constant name ordinary written valid value static fits =>
      change ∀ (i : Nat) (b : Befehl) (frame : Rahmen) (live : Nat → Bool) (v : Int),
        ((expr 0 value).anhaengen (Fragment.einzel (Befehl.bindeWert 0 written.type true))).code[i]? = some b →
        i + 1 < ((expr 0 value).anhaengen (Fragment.einzel (Befehl.bindeWert 0 written.type true))).code.length →
        let out := b.uebertrag frame live v
        out.Aktiv → out.funktion = frame.funktion ∧ out.fortsetzungen = frame.fortsetzungen ∧
          out.pc ≤ frame.pc + (((expr 0 value).anhaengen
            (Fragment.einzel (Befehl.bindeWert 0 written.type true))).code.length - 1 - i)
      simp only [Fragment.anhaengen, Fragment.einzel, List.length_append, List.length_cons,
        List.length_nil] at *
      intro i b frame live v lookup inside active
      by_cases inExpr : i < (expr 0 value).code.length
      · have exprLookup : (expr 0 value).code[i]? = some b := by
          rw [List.getElem?_append_left inExpr] at lookup
          exact lookup
        have step := (expr_ausdruckscode 0 value) i b exprLookup
        have outEq : b.uebertrag frame live v = b.auswerten frame := by
          cases b <;> rfl
        rw [outEq] at active ⊢
        rcases step.2 frame with advances | stopped
        · have funEq := congrArg Rahmen.funktion advances.2.2
          have stackEq := congrArg Rahmen.fortsetzungen advances.2.2
          rw [funEq, stackEq]
          refine ⟨rfl, rfl, ?_⟩
          omega
        · have stopEq := congrArg Rahmen.stopp stopped
          rw [stopEq] at active
          exact (halt_nichtAktiv frame _ active).elim
      · have lastEq : i = (expr 0 value).code.length := by omega
        subst i
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at lookup
        subst b
        simp only [Befehl.uebertrag, Befehl.auswerten]
        exact ⟨rfl, rfl, by omega⟩
  | record exported name fields valid distinct =>
      change ∀ (i : Nat) (b : Befehl) (frame : Rahmen) (live : Nat → Bool) (v : Int),
        [Befehl.definiereRecord name.val (recordLabels fields) (recordTypes fields)][i]? = some b →
        i + 1 < 1 →
        let out := b.uebertrag frame live v
        out.Aktiv → out.funktion = frame.funktion ∧ out.fortsetzungen = frame.fortsetzungen ∧
          out.pc ≤ frame.pc + (1 - 1 - i)
      intro i b frame live v lookup inside
      omega
  | tagged exported name first tail valid distinct =>
      change ∀ (i : Nat) (b : Befehl) (frame : Rahmen) (live : Nat → Bool) (v : Int),
        [Befehl.definiereVariante name.val (variantLabels (first :: tail))
          (variantPayloads (first :: tail))][i]? = some b →
        i + 1 < 1 →
        let out := b.uebertrag frame live v
        out.Aktiv → out.funktion = frame.funktion ∧ out.fortsetzungen = frame.fortsetzungen ∧
          out.pc ≤ frame.pc + (1 - 1 - i)
      intro i b frame live v lookup inside
      omega
  | table item =>
      change ∀ (i : Nat) (b : Befehl) (frame : Rahmen) (live : Nat → Bool) (v : Int),
        [tableInstruction item][i]? = some b → i + 1 < 1 →
        let out := b.uebertrag frame live v
        out.Aktiv → out.funktion = frame.funktion ∧ out.fortsetzungen = frame.fortsetzungen ∧
          out.pc ≤ frame.pc + (1 - 1 - i)
      intro i b frame live v lookup inside
      omega
  | effectGroup item =>
      change ∀ (i : Nat) (b : Befehl) (frame : Rahmen) (live : Nat → Bool) (v : Int),
        [Befehl.definiereEffektgruppe item.resolved][i]? = some b → i + 1 < 1 →
        let out := b.uebertrag frame live v
        out.Aktiv → out.funktion = frame.funktion ∧ out.fortsetzungen = frame.fortsetzungen ∧
          out.pc ≤ frame.pc + (1 - 1 - i)
      intro i b frame live v lookup inside
      omega
  | environment name abi row secret =>
      change ∀ (i : Nat) (b : Befehl) (frame : Rahmen) (live : Nat → Bool) (v : Int),
        [Befehl.waehleUmgebung name abi row][i]? = some b → i + 1 < 1 →
        let out := b.uebertrag frame live v
        out.Aktiv → out.funktion = frame.funktion ∧ out.fortsetzungen = frame.fortsetzungen ∧
          out.pc ≤ frame.pc + (1 - 1 - i)
      intro i b frame live v lookup inside
      omega

/-- A straight-line declaration band has no definition header. -/
private theorem band_keinDefiniere (tree : Decl before after)
    (notFun : (LaderDeclCode tree).length = (decl tree).code.length) :
    ∀ i b, (decl tree).code[i]? = some b →
      ∀ name ps res g skip m calls eff, b ≠ Befehl.definiere name ps res g skip m calls eff := by
  cases tree with
  | function name ordinary parameters result valid measure body distinct returns effects =>
      simp only [LaderDeclCode, List.length_take] at notFun
      omega
  | asyncFunction args =>
      simp only [LaderDeclCode, List.length_take] at notFun
      omega
  | constant name ordinary written valid value static fits =>
      simp only [LaderDeclCode] at notFun
      simp only [decl, Fragment.anhaengen, Fragment.einzel]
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
      simp only [LaderDeclCode] at notFun
      simp only [decl, Fragment.mitScope_code, Fragment.einzel]
      intro i b lookup
      have lastEq : i = 0 := by omega
      subst i
      simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
      subst b
      intro h
      cases h

end Gabbro.Core.Beobachtung
