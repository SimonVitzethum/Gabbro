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

private theorem schleifenRestZeilen_laenge (tail : KostenRestZeile) (test init condition body
    cleanup passes : Nat) :
    (schleifenRestZeilen tail test init condition body cleanup passes).1.length =
      init + condition + 1 := by
  simp only [schleifenRestZeilen, kostenRestZeile_vor_laenge, List.length_append, List.length_cons,
    List.length_nil, Nat.add_zero]

private theorem some_bind_some {α β} (x : Option α) (f : α → Option β) {b : β}
    (h : x.bind f = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => simp only [Option.bind_none, reduceCtorEq] at h
  | some a => exact ⟨a, rfl, h⟩

mutual

theorem stmtRestProfil_laenge {result before after}
    (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
    (s : Stmt result before after) {rows : KostenRestProfil}
    (built : stmtRestProfil oracle pc tail s = some rows) :
    rows.length = (stmt s).code.length := by
  have default_case {result before after} (s : Stmt result before after)
      {rows : KostenRestProfil}
      (built : ((do let cost ← schaetzeStmt oracle s
                    let len := (stmt s).code.length
                    pure ((tail.zahle (cost - len)).vor len)) = some rows)) :
      rows.length = (stmt s).code.length := by
    obtain ⟨c, cost, hrows⟩ := some_bind_some _ _ built
    simp only [Option.pure_def, Option.some.injEq] at hrows
    subst rows
    simp only [kostenRestZeile_vor_laenge]
  cases s with
  | whileBounded condition bound static nonnegative handler body =>
    obtain ⟨b, cost, built1⟩ := some_bind_some _ _ built
    obtain ⟨ir, xir, hrows⟩ := some_bind_some _ _ built1
    simp only [Option.pure_def, Option.some.injEq] at hrows
    subst rows
    have innerLen := bracedRestProfil_laenge (oracle := oracle) (pc := _) (tail := _) (b := body) xir
    simp only [List.length_append, List.length_cons, List.length_nil,
      kostenRestZeile_vor_laenge, schleifenRestZeilen_laenge, innerLen]
    simp only [stmt, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope,
      List.length_append, List.length_cons, List.length_nil]
  | forRange name ordinary lo hi stat handler body =>
    obtain ⟨b, cost, built1⟩ := some_bind_some _ _ built
    obtain ⟨ir, xir, hrows⟩ := some_bind_some _ _ built1
    simp only [Option.pure_def, Option.some.injEq] at hrows
    subst rows
    have innerLen := bracedRestProfil_laenge (oracle := oracle) (pc := _) (tail := _) (b := body) xir
    simp only [List.length_append, List.length_cons, List.length_nil,
      schleifenRestZeilen_laenge, innerLen, kostenRestZeile_vor_laenge]
    simp only [stmt, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope,
      List.length_append, List.length_cons, List.length_nil]
  | ite condition yes no =>
    obtain ⟨n, noCost, built1⟩ := some_bind_some _ _ built
    obtain ⟨yr, yesRows, built2⟩ := some_bind_some _ _ built1
    obtain ⟨nr, noRows, built3⟩ := some_bind_some _ _ built2
    obtain ⟨y, yesCost, hrows⟩ := some_bind_some _ _ built3
    simp only [Option.pure_def, Option.some.injEq] at hrows
    subst rows
    have yl := bracedRestProfil_laenge (oracle := oracle) (pc := _) (tail := tail.zahle 1)
      (b := yes) yesRows
    have nl := bracedRestProfil_laenge (oracle := oracle) (pc := _) (tail := tail)
      (b := no) noRows
    simp only [List.length_append, List.length_cons, List.length_nil,
      kostenRestZeile_vor_laenge, yl, nl]
    simp only [stmt, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope,
      List.length_append, List.length_cons, List.length_nil]
  | variantMatch value arms =>
    obtain ⟨a, armsCost, built1⟩ := some_bind_some _ _ built
    obtain ⟨ar, xar, hrows⟩ := some_bind_some _ _ built1
    simp only [Option.pure_def, Option.some.injEq] at hrows
    subst rows
    have al := armsRestProfil_laenge (oracle := oracle) (pc := _) (tail := tail) (a := arms) xar
    simp only [List.length_append, kostenRestZeile_vor_laenge, al]
    simp only [stmt, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope,
      List.length_append, List.length_cons, List.length_nil]
  | letValue name ordinary value => exact default_case _ built
  | assignVar ref visible writable value fits => exact default_case _ built
  | ret declared value fits => exact default_case _ built
  | retVoid declared => exact default_case _ built
  | letMutable name ordinary written valid value fits => exact default_case _ built
  | directCall call => exact default_case _ built
  | bindDirect name ordinary written valid call => exact default_case _ built
  | tupleBind pattern annotation checked value => exact default_case _ built
  | assignField ref visible writable field index written value fits => exact default_case _ built
  | letMutableValue name ordinary value => exact default_case _ built
  | letOption mutable name ordinary carrier resolved value => exact default_case _ built
  | retOption declared value => exact default_case _ built
  | letRegion name ordinary region visible receiverOrdinary initializer => exact default_case _ built
  | forever label body => exact default_case _ built
  | access form => exact default_case _ built

termination_by (stmt s).code.length
  decreasing_by (set_option maxHeartbeats 600000 in simp_all [stmt, block, bracedBlock, variantArms, MatchCode.prepend,
    Fragment.anhaengen, Fragment.einzel, Fragment.mitScope]); omega

theorem blockRestProfil_laenge {result before after}
    (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
    (b : Block result before after) {rows : KostenRestProfil}
    (built : blockRestProfil oracle pc tail b = some rows) :
    rows.length = (block b).code.length := by
  cases b with
  | done => simp only [blockRestProfil, block, Option.some.injEq] at built; subst rows; rfl
  | step first rest =>
    obtain ⟨c, cost, built1⟩ := some_bind_some _ _ built
    obtain ⟨lr, left, built2⟩ := some_bind_some _ _ built1
    obtain ⟨rr, right, hrows⟩ := some_bind_some _ _ built2
    simp only [Option.pure_def, Option.some.injEq] at hrows
    subst rows
    have ll := stmtRestProfil_laenge (oracle := oracle) (pc := pc) (tail := tail.zahle c)
      (s := first) left
    have rl := blockRestProfil_laenge (oracle := oracle) (pc := pc + lr.length) (tail := tail)
      (b := rest) right
    simp only [List.length_append, ll, rl, block, Fragment.anhaengen]

termination_by (block b).code.length
  decreasing_by (set_option maxHeartbeats 600000 in simp_all [stmt, block, bracedBlock, variantArms, MatchCode.prepend,
    Fragment.anhaengen, Fragment.einzel, Fragment.mitScope]); omega

theorem bracedRestProfil_laenge {result before}
    (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
    (b : BracedBlock result before) {rows : KostenRestProfil}
    (built : bracedRestProfil oracle pc tail b = some rows) :
    rows.length = (bracedBlock b).code.length := by
  cases b with
  | braces body =>
    obtain ⟨ir, inner, hrows⟩ := some_bind_some _ _ built
    simp only [Option.pure_def, Option.some.injEq] at hrows
    subst rows
    have il := blockRestProfil_laenge (oracle := oracle) (pc := pc) (tail := tail.zahle 1)
      (b := body) inner
    simp only [List.length_append, List.length_cons, List.length_nil, il]
    simp only [bracedBlock, Fragment.anhaengen, Fragment.mitScope, Fragment.einzel,
      List.length_append, List.length_cons, List.length_nil]

termination_by (bracedBlock b).code.length
  decreasing_by (set_option maxHeartbeats 600000 in simp_all [stmt, block, bracedBlock, variantArms, MatchCode.prepend,
    Fragment.anhaengen, Fragment.einzel, Fragment.mitScope]); omega

theorem armsRestProfil_laenge {result scope allowed labels payloads}
    (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
    (a : VariantArms result scope allowed labels payloads) {rows : KostenRestProfil}
    (built : armsRestProfil oracle pc tail a = some rows) :
    rows.length = (variantArms a).body.code.length := by
  cases a with
  | done => simp only [armsRestProfil, variantArms, Option.some.injEq] at built; subst rows; rfl
  | nullary name label body rest =>
    obtain ⟨lr, left, built1⟩ := some_bind_some _ _ built
    obtain ⟨rr, right, hrows⟩ := some_bind_some _ _ built1
    simp only [Option.pure_def, Option.some.injEq] at hrows
    subst rows
    have ll := bracedRestProfil_laenge (oracle := oracle) (pc := pc) (tail := tail.zahle 1)
      (b := body) left
    have rl := armsRestProfil_laenge (oracle := oracle) (pc := pc + lr.length + 1)
      (tail := tail) (a := rest) right
    simp only [List.length_append, List.length_cons, List.length_nil, ll, rl]
    simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
      Fragment.mitScope, List.length_cons, List.length_append, List.length_nil]
  | payload name binder type body rest =>
    obtain ⟨lr, left, built1⟩ := some_bind_some _ _ built
    obtain ⟨rr, right, hrows⟩ := some_bind_some _ _ built1
    simp only [Option.pure_def, Option.some.injEq] at hrows
    subst rows
    have ll := bracedRestProfil_laenge (oracle := oracle) (pc := pc) (tail := tail.zahle 2)
      (b := body) left
    have rl := armsRestProfil_laenge (oracle := oracle) (pc := pc + lr.length + 2)
      (tail := tail) (a := rest) right
    simp only [List.length_append, List.length_cons, List.length_nil, ll, rl]
    simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
      Fragment.mitScope, List.length_cons, List.length_append, List.length_nil]
  | wildcard body allowed labels =>
    have hl := bracedRestProfil_laenge (oracle := oracle) (pc := pc) (tail := tail)
      (b := body) built
    simpa only [variantArms] using hl

termination_by (variantArms a).body.code.length
  decreasing_by (set_option maxHeartbeats 600000 in simp_all [stmt, block, bracedBlock, variantArms, MatchCode.prepend,
    Fragment.anhaengen, Fragment.einzel, Fragment.mitScope]); omega

end

end Gabbro.Core.Beobachtung
