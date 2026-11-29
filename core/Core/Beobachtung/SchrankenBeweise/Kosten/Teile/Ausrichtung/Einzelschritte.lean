module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Band
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestSchritt

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A reservation covering a statement's code puts the exact one-tick row at
    its last instruction, even when the successor belongs to another band. -/
theorem restProfilBand_ende {tail : KostenRestZeile} {len : Nat} (nonempty : 0 < len) :
    (tail.vor len)[len - 1]? = some (tail.zahle 1) := by
  simpa only [KostenRestZeile.zahle, Nat.zero_add] using
    restProfilBand_vor_letzte tail 0 nonempty

/-- The assignment instruction is the last position after evaluating its
    right-hand side and reserves one tick over the enclosing continuation. -/
theorem stmtRestProfil_zuweisung_letzte
    (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
    (ref : Local scope (.int lo hi)) (visible : ref.visible)
    (writable : ref.binding.mutable = true) (value : Expr scope (.int valueLo valueHi))
    (fits : Fits (.int valueLo valueHi) (.int lo hi)) {rows : KostenRestProfil}
    (profile : stmtRestProfil oracle pc tail
      (Stmt.assignVar (result := result) ref visible writable value fits) = some rows) :
    rows[(expr 0 value).code.length]? = some (tail.zahle 1) := by
  simp only [stmtRestProfil, schaetzeStmt, fragmentKosten_laenge, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, Nat.sub_self, KostenRestZeile.zahle, Nat.zero_add,
    Option.some.injEq] at profile
  cases profile
  simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
    List.length_append, List.length_singleton]
  have nonempty : 0 < (expr 0 value).code.length + 1 := by omega
  have last := restProfilBand_ende (tail := tail) nonempty
  rw [show (expr 0 value).code.length + 1 - 1 = (expr 0 value).code.length by omega] at last
  exact last

/-- A synchronous direct call places its instruction after the arguments and
    charges the enclosing continuation, the callee layer and one call tick. -/
theorem stmtRestProfil_ruf_letzte
    (table : KostenTabelle) (pc : Nat) (tail : KostenRestZeile) (call : DirectCall scope)
    {callee : Nat} (calleeCost : table.lookup call.name = some callee)
    {rows : KostenRestProfil}
    (profile : stmtRestProfil (fun target site => (table.lookup target).map (site + ·))
      pc tail (Stmt.directCall (result := result) call) = some rows) :
    let site := (argsCode 0 call.args).code.length
    (callCode call none).code[site]? = some (callInstruction call none) ∧
      rows[site]? = some ((tail.zahle callee).zahle 1) := by
  dsimp only
  simp only [stmtRestProfil, schaetzeStmt, fragmentKosten_laenge, calleeCost, Option.map_some,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Fragment.mitScope_code,
    stmt, Nat.add_sub_cancel_left, Option.some.injEq] at profile
  cases profile
  constructor
  · simp only [callCode, Fragment.anhaengen, Fragment.einzel,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  · simp only [callCode, Fragment.anhaengen, Fragment.einzel,
      List.length_append, List.length_singleton]
    have length : 0 < (argsCode 0 call.args).code.length + 1 := by omega
    have last := restProfilBand_vor_letzte tail callee length
    rw [show (argsCode 0 call.args).code.length + 1 - 1 =
      (argsCode 0 call.args).code.length by omega] at last
    exact last

/-- The generated test row pays the exit tick even when its pass counter is
    absent or zero. Cleanup and the remainder of the outer tail stay reserved. -/
theorem restProfilTest_ausgang (tail : KostenRestZeile) (pc cleanup body condition : Nat)
    (counts counts' : Nat → Option Nat)
    (decreased : ∀ t, (counts' t).getD 0 ≤ (counts t).getD 0) :
    (tail.zahle cleanup).wert counts' + 1 ≤
      (⟨1 + cleanup + tail.fest, (pc, body + 1 + condition + 1) :: tail.paesse⟩ :
        KostenRestZeile).wert counts := by
  have remaining := kostenRestZeile_wert_mono tail decreased
  rw [KostenRestZeile.zahle_wert]
  simp only [KostenRestZeile.wert, List.map_cons, List.sum_cons] at remaining ⊢
  omega

end Gabbro.Core.Beobachtung
