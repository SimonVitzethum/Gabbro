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
  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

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

/-- Pushing a continuation prices it at the depth it inherits and lowers the
    inherited depth by one precisely when it owns a function activation. -/
theorem gespeichertesRestbudget_kons (u : Ast.Unit) (k : Fortsetzung) (stack : List Fortsetzung)
    {depth saved current : Nat}
    (hstack : gespeichertesRestbudget u stack = some (depth, saved))
    (hcurrent : kostenRestAmOrt u depth k.pc k.funktion k.zaehler = some current) :
    gespeichertesRestbudget u (k :: stack) =
      some (depth - (if k.funktion.isSome then 1 else 0), saved + current) := by
  simp only [gespeichertesRestbudget, hstack, hcurrent, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]

/-- Once the call row pays the call tick, the target entry and the successor
    row, the pushed continuation keeps its own level and the framed budget of
    the callee is strictly smaller than the caller's. -/
theorem rahmenRestbudget_ruf_abnahme (u : Ast.Unit) (r r' : Rahmen)
    (depth saved tailVal calleeCost calleeEntry : Nat)
    (hstack : gespeichertesRestbudget u r.fortsetzungen = some (depth, saved))
    (hr'stopp : r'.stopp.isSome = false) (hr'rueckgabe : r'.rueckgabe.isSome = false)
    (hk : ∃ k, r'.fortsetzungen = k :: r.fortsetzungen ∧ k.pc = r.pc + 1 ∧
      k.funktion = r.funktion ∧ k.zaehler = r.zaehler)
    (hbefore : kostenRestAmOrt u depth r.pc r.funktion r.zaehler =
      some (tailVal + 1 + calleeCost))
    (hnext : kostenRestAmOrt u depth (r.pc + 1) r.funktion r.zaehler = some tailVal)
    (hafter : kostenRestAmOrt u (depth - (if r.funktion.isSome then 1 else 0))
      r'.pc r'.funktion r'.zaehler = some calleeEntry)
    (hle : calleeEntry ≤ calleeCost) :
    ∃ next, rahmenRestbudget u r' = some next ∧
      next + 1 ≤ saved + (tailVal + 1 + calleeCost) := by
  obtain ⟨k, hkstack, hkpc, hkfun, hkz⟩ := hk
  have hcurrent : kostenRestAmOrt u depth k.pc k.funktion k.zaehler = some tailVal := by
    rw [hkpc, hkfun, hkz]
    exact hnext
  have hsaved := gespeichertesRestbudget_kons u k r.fortsetzungen hstack hcurrent
  have hdec : (if k.funktion.isSome then 1 else 0) =
      (if r.funktion.isSome then 1 else 0) := by rw [hkfun]
  rw [hdec] at hsaved
  have hbudget : rahmenRestbudget u r' = some (saved + tailVal + calleeEntry) := by
    have hc : (r'.stopp.isSome || r'.rueckgabe.isSome) = false := by
      rw [hr'stopp, hr'rueckgabe]
      rfl
    simp only [rahmenRestbudget, hc, Bool.false_eq_true, if_false, hkstack, hsaved,
      Option.bind_eq_bind, Option.bind_some, hafter, Option.pure_def]
  exact ⟨saved + tailVal + calleeEntry, hbudget, by omega⟩

/-- The remaining profile supply at a call: the caller's row pays the call tick,
    the callee entry and the successor row. The callee's own row at the reached
    level stays below the entry part of that reservation, and a refused call
    leaves a stopped frame with zero budget. -/
def rufZeilenPflicht : Prop :=
  ∀ (P : Plattform) (u : UnitMitSchranken) (c : Kontext) (s after : Zustand)
    (b : Befehl) (t : Nat) (ρ : Lauf (einheitMitSchranken P u)),
    KostenEigentakt ρ t c s after b → kostenTaktart b = .ruf →
    ∃ (saved tailVal calleeCost calleeEntry : Nat) (counts : Nat → Option Nat),
      zustandRestbudget u.baum c s = some (saved + tailVal + 1 + calleeCost) ∧
      ((zustandRestbudget u.baum c after = some 0) ∨
        (zustandRestbudget u.baum c after = some (saved + tailVal + calleeEntry) ∧
          calleeEntry ≤ calleeCost))

/-- The call tick obligation follows from the row supply by arithmetic. -/
theorem kostenRestRuf_ausZeilen (zeilen : rufZeilenPflicht) : KostenRestRufAussage := by
  intro P u tab z E accepted estimate h ρ run t c s after b tick good ordered install art
  intro rest hrest
  obtain ⟨saved, tailVal, calleeCost, calleeEntry, counts, budgetVor, outcome⟩ :=
    zeilen P u c s after b t ρ tick art
  have restEq : rest = saved + tailVal + 1 + calleeCost :=
    Option.some.inj (hrest.symm.trans budgetVor)
  rcases outcome with halted | moved
  · refine ⟨0, halted, ?_⟩
    rw [restEq]
    omega
  · obtain ⟨budgetNach, bound⟩ := moved
    refine ⟨saved + tailVal + calleeEntry, budgetNach, ?_⟩
    rw [restEq]
    omega

end Gabbro.Core.Beobachtung
