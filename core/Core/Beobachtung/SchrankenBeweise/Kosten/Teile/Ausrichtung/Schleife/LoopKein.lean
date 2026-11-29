module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.LoopSupply
public import Core.Ast.Program.Control

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem einzel_keinLoop_art {b : Befehl} {art : KostenTaktart}
    (h : kostenTaktart b = art) (noStart : art ≠ .schleifenStart)
    (noTest : art ≠ .schleifenTest) : KeinLoopbefehl [b] := by
  apply KeinLoopbefehl.einzel
  · intro hs
    exact noStart (h.symm.trans hs)
  · intro ht
    exact noTest (h.symm.trans ht)

private theorem linear_keinLoop {b : Befehl} (h : kostenTaktart b = .linear) :
    KeinLoopbefehl [b] :=
  einzel_keinLoop_art h (by decide) (by decide)

private theorem zugriff_keinLoop {b : Befehl} (h : kostenTaktart b = .zugriff) :
    KeinLoopbefehl [b] :=
  einzel_keinLoop_art h (by decide) (by decide)

private theorem vorwaerts_keinLoop {b : Befehl} (h : kostenTaktart b = .vorwaertskante) :
    KeinLoopbefehl [b] :=
  einzel_keinLoop_art h (by decide) (by decide)

/-- No expression instruction starts or tests a loop. The proof walks the
    four mutually defined expression syntax families by their recursor. -/
theorem expr_keinLoop (tree : Expr scope type) (slot : Nat) :
    KeinLoopbefehl (expr slot tree).code := by
  refine @Expr.rec scope
    (fun _ t => ∀ slot, KeinLoopbefehl (expr slot t).code)
    (fun _ t => ∀ slot, KeinLoopbefehl (itemCode slot t).code)
    (fun _ _ t => ∀ slot, KeinLoopbefehl (labeledCode slot t).code)
    (fun _ t => ∀ slot, KeinLoopbefehl (caseCode slot t).code)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_
    type tree slot
  all_goals
    intros
    simp only [expr, itemCode, labeledCode, caseCode, Fragment.anhaengen, Fragment.einzel,
      List.append_assoc]
  all_goals
    repeat' first
      | apply KeinLoopbefehl.nil
      | apply KeinLoopbefehl.append
      | apply linear_keinLoop
        rfl
      | apply zugriff_keinLoop
        rfl
      | apply vorwaerts_keinLoop
        rfl
      | solve_by_elim

theorem argsCode_keinLoop (slot : Nat) (tree : List (TypedExpr scope)) :
    KeinLoopbefehl (argsCode slot tree).code := by
  induction tree generalizing slot with
  | nil => simpa only [argsCode, Fragment.leer] using (KeinLoopbefehl.nil)
  | cons head tail ih =>
      simp only [argsCode, Fragment.anhaengen, List.append_assoc]
      exact KeinLoopbefehl.append (expr_keinLoop head.2 slot) (ih (slot + 1))

end Gabbro.Core.Beobachtung
