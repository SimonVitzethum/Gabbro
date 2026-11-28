module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

theorem kostenRestZeile_wert_zahle (row : KostenRestZeile) (n : Nat)
    (counts : Nat → Option Nat) :
    (row.zahle n).wert counts = n + row.wert counts := by
  simp only [KostenRestZeile.zahle, KostenRestZeile.wert, Nat.add_assoc]

theorem kostenRestZeile_vor_laenge (tail : KostenRestZeile) (ticks : Nat) :
    (tail.vor ticks).length = ticks := by
  simp only [KostenRestZeile.vor, List.length_map, List.length_range]

theorem kostenRestZeile_vor_get (tail : KostenRestZeile) (ticks i : Nat) (lt : i < ticks) :
    (tail.vor ticks)[i]? = some (tail.zahle (ticks - i)) := by
  simp only [KostenRestZeile.vor, List.getElem?_map, List.getElem?_range lt, Option.map_some]

private theorem some_bind_some {α β} (x : Option α) (f : α → Option β) {b : β}
    (h : x.bind f = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => simp only [Option.bind_none, reduceCtorEq] at h
  | some a => exact ⟨a, rfl, h⟩

theorem callCode_laenge_pos (call : DirectCall scope) (bind : Option (Ty .value)) :
    0 < (callCode call bind).code.length := by
  simp only [callCode, Fragment.anhaengen, Fragment.einzel, List.length_append,
    List.length_cons, List.length_nil]
  omega

/-- A direct-call statement reserves one row per code instruction. -/
theorem stmtRestProfil_directCall_laenge (result : Option (Ty .value))
    (oracle : Identifier → Nat → Option Nat)
    (pc : Nat) (tail : KostenRestZeile) (call : DirectCall scope) {rows : KostenRestProfil}
    (built : stmtRestProfil oracle pc tail (Stmt.directCall (result := result) call) = some rows) :
    rows.length = (callCode call none).code.length := by
  simp only [stmt, stmtRestProfil, Fragment.mitScope, Option.bind_eq_bind] at built ⊢
  obtain ⟨cost, hcost, hrows⟩ := some_bind_some _ _ built
  simp only [Option.pure_def, Option.some.injEq] at hrows
  subst rows
  simp only [kostenRestZeile_vor_laenge]

/-- The call instruction is the last row of its statement. Its reservation pays
    the call tick, the target entry and the continuation at the following pc. -/
theorem stmtRestProfil_directCall_letzteZeile (result : Option (Ty .value))
    (oracle : Identifier → Nat → Option Nat)
    (pc : Nat) (tail : KostenRestZeile) (call : DirectCall scope) {rows : KostenRestProfil}
    (built : stmtRestProfil oracle pc tail (Stmt.directCall (result := result) call) = some rows)
    (hsite : oracle call.name (fragmentKosten (callCode call none)) = some site)
    (hlen : (callCode call none).code.length ≤ site) :
    rows[(callCode call none).code.length - 1]? =
      some (tail.zahle (site - (callCode call none).code.length + 1)) := by
  simp only [stmt, stmtRestProfil, Fragment.mitScope, Option.bind_eq_bind] at built ⊢
  obtain ⟨cost, hcost, hrows⟩ := some_bind_some _ _ built
  simp only [schaetzeStmt, Option.bind_eq_bind] at hcost
  rw [hsite] at hcost
  cases hcost
  simp only [Option.pure_def, Option.some.injEq] at hrows
  subst rows
  have positive := callCode_laenge_pos call none
  rw [kostenRestZeile_vor_get (tail.zahle (site - (callCode call none).code.length))
    (callCode call none).code.length ((callCode call none).code.length - 1)
    (Nat.sub_one_lt (Nat.ne_of_gt positive))]
  simp only [KostenRestZeile.zahle]
  congr 1
  have hsub : (callCode call none).code.length - ((callCode call none).code.length - 1) = 1 := by
    omega
  rw [hsub]
  rw [Nat.add_assoc, Nat.add_comm 1 (site - (callCode call none).code.length)]

/-- The first row of a direct-call statement prices the whole call site. -/
theorem stmtRestProfil_directCall_ersteZeile (result : Option (Ty .value))
    (oracle : Identifier → Nat → Option Nat)
    (pc : Nat) (tail : KostenRestZeile) (call : DirectCall scope) {rows : KostenRestProfil}
    (built : stmtRestProfil oracle pc tail (Stmt.directCall (result := result) call) = some rows)
    (hsite : oracle call.name (fragmentKosten (callCode call none)) = some site)
    (hlen : (callCode call none).code.length ≤ site) :
    rows[0]? = some (tail.zahle site) := by
  simp only [stmt, stmtRestProfil, Fragment.mitScope, Option.bind_eq_bind] at built ⊢
  obtain ⟨cost, hcost, hrows⟩ := some_bind_some _ _ built
  simp only [schaetzeStmt, Option.bind_eq_bind] at hcost
  rw [hsite] at hcost
  cases hcost
  simp only [Option.pure_def, Option.some.injEq] at hrows
  subst rows
  have positive := callCode_laenge_pos call none
  rw [kostenRestZeile_vor_get (tail.zahle (site - (callCode call none).code.length))
    (callCode call none).code.length 0 positive]
  simp only [KostenRestZeile.zahle, Nat.sub_zero]
  congr 1
  rw [← Nat.add_assoc, Nat.add_comm (callCode call none).code.length (site - (callCode call none).code.length),
    Nat.sub_add_cancel hlen]

end Gabbro.Core.Beobachtung
