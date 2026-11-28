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
    cases cost : schaetzeStmt oracle s with
    | none => simp only [cost, Option.bind_none, reduceCtorEq] at built
    | some c =>
      simp only [cost, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at built
      subst rows
      simp only [kostenRestZeile_vor_laenge]
  cases s with
  | whileBounded condition bound static nonnegative handler body =>
    simp only [stmtRestProfil, Option.bind_eq_bind] at built
    cases cost : schaetzeBracedBlock oracle body with
    | none => simp only [cost, Option.bind_none, reduceCtorEq] at built
    | some b =>
      simp only [cost, Option.bind_some] at built
      cases rest : bracedRestProfil oracle _ _ body with
      | none => simp only [rest, Option.bind_none, reduceCtorEq] at built
      | some innerRows =>
        simp only [rest, Option.pure_def, Option.some.injEq] at built
        subst rows
        have innerLen := bracedRestProfil_laenge (oracle := oracle) (pc := _) (tail := _) (b := body) rest
        rw [List.length_append, List.length_append, List.length_cons, List.length_nil,
          schleifenRestZeilen_laenge, innerLen]
        simp only [stmt, schleifenRestZeilen_laenge]
        omega
  | forRange name ordinary lo hi stat handler body =>
    simp only [stmtRestProfil, Option.bind_eq_bind] at built
    cases cost : schaetzeBracedBlock oracle body with
    | none => simp only [cost, Option.bind_none, reduceCtorEq] at built
    | some b =>
      simp only [cost, Option.bind_some] at built
      cases rest : bracedRestProfil oracle _ _ body with
      | none => simp only [rest, Option.bind_none, reduceCtorEq] at built
      | some innerRows =>
        simp only [rest, Option.pure_def, Option.some.injEq] at built
        subst rows
        have innerLen := bracedRestProfil_laenge (oracle := oracle) (pc := _) (tail := _) (b := body) rest
        rw [List.length_append, List.length_append, List.length_append, List.length_cons,
          List.length_nil, schleifenRestZeilen_laenge, innerLen, kostenRestZeile_vor_laenge]
        simp only [stmt, List.length_append, List.length_cons, List.length_nil]
        omega
  | ite condition yes no =>
    simp only [stmtRestProfil, Option.bind_eq_bind] at built
    cases noCost : schaetzeBracedBlock oracle no with
    | none => simp only [noCost, Option.bind_none, reduceCtorEq] at built
    | some n =>
      simp only [noCost, Option.bind_some] at built
      cases yesRows : bracedRestProfil oracle _ _ yes with
      | none => simp only [yesRows, Option.bind_none, reduceCtorEq] at built
      | some yr =>
        simp only [yesRows, Option.bind_some] at built
        cases noRows : bracedRestProfil oracle _ _ no with
        | none => simp only [noRows, Option.bind_none, reduceCtorEq] at built
        | some nr =>
          simp only [noRows, Option.bind_some] at built
          cases yesCost : schaetzeBracedBlock oracle yes with
          | none => simp only [yesCost, Option.bind_none, reduceCtorEq] at built
          | some y =>
            simp only [yesCost, Option.pure_def, Option.some.injEq] at built
            subst rows
            have yl := bracedRestProfil_laenge (oracle := oracle) (pc := _) (tail := tail.zahle 1)
              (b := yes) yesRows
            have nl := bracedRestProfil_laenge (oracle := oracle) (pc := _) (tail := tail)
              (b := no) noRows
            simp only [List.length_append, List.length_cons, List.length_nil,
              kostenRestZeile_vor_laenge, yl, nl]
            simp only [stmt, List.length_append, List.length_cons, List.length_nil]
            omega
  | variantMatch value arms =>
    simp only [stmtRestProfil, Option.bind_eq_bind] at built
    cases armsCost : schaetzeArme oracle arms with
    | none => simp only [armsCost, Option.bind_none, reduceCtorEq] at built
    | some a =>
      simp only [armsCost, Option.bind_some] at built
      cases rows' : armsRestProfil oracle (pc + ((expr 0 value).code.length + 1)) tail arms with
      | none => simp only [rows', Option.bind_none, reduceCtorEq] at built
      | some ar =>
        simp only [rows', Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at built
        subst rows
        have al := armsRestProfil_laenge (oracle := oracle) (pc := _) (tail := tail) (a := arms) rows'
        simp only [List.length_append, kostenRestZeile_vor_laenge, al]
        simp only [stmt, List.length_append, List.length_cons, List.length_nil]
        omega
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

theorem blockRestProfil_laenge {result before after}
    (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
    (b : Block result before after) {rows : KostenRestProfil}
    (built : blockRestProfil oracle pc tail b = some rows) :
    rows.length = (block b).code.length := by
  cases b with
  | done => simp only [blockRestProfil, block, Option.some.injEq] at built; subst rows; rfl
  | step first rest =>
    simp only [blockRestProfil, Option.bind_eq_bind] at built
    cases cost : schaetzeBlock oracle rest with
    | none => simp only [cost, Option.bind_none, reduceCtorEq] at built
    | some c =>
      simp only [cost, Option.bind_some] at built
      cases left : stmtRestProfil oracle pc (tail.zahle c) first with
      | none => simp only [left, Option.bind_none, reduceCtorEq] at built
      | some lr =>
        simp only [left, Option.bind_some] at built
        cases right : blockRestProfil oracle (pc + lr.length) tail rest with
        | none => simp only [right, Option.bind_none, reduceCtorEq] at built
        | some rr =>
          simp only [right, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at built
          subst rows
          have ll := stmtRestProfil_laenge (oracle := oracle) (pc := pc) (tail := tail.zahle c)
            (s := first) left
          have rl := blockRestProfil_laenge (oracle := oracle) (pc := pc + lr.length) (tail := tail)
            (b := rest) right
          simp only [List.length_append, ll, rl, block, Fragment.anhaengen]

theorem bracedRestProfil_laenge {result before}
    (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
    (b : BracedBlock result before) {rows : KostenRestProfil}
    (built : bracedRestProfil oracle pc tail b = some rows) :
    rows.length = (bracedBlock b).code.length := by
  cases b with
  | braces body =>
    simp only [bracedRestProfil, Option.bind_eq_bind] at built
    cases inner : blockRestProfil oracle pc (tail.zahle 1) body with
    | none => simp only [inner, Option.bind_none, reduceCtorEq] at built
    | some ir =>
      simp only [inner, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at built
      subst rows
      have il := blockRestProfil_laenge (oracle := oracle) (pc := pc) (tail := tail.zahle 1)
        (b := body) inner
      simp only [List.length_append, List.length_cons, List.length_nil, il]
      simp only [bracedBlock, Fragment.anhaengen, List.length_append, List.length_cons,
        List.length_nil, Fragment.einzel, Fragment.mitScope]

theorem armsRestProfil_laenge {result scope allowed labels payloads before}
    (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
    (a : VariantArms result scope allowed labels payloads before) {rows : KostenRestProfil}
    (built : armsRestProfil oracle pc tail a = some rows) :
    rows.length = (variantArms a).body.code.length := by
  cases a with
  | done => simp only [armsRestProfil, variantArms, Option.some.injEq] at built; subst rows; rfl
  | nullary name label body rest =>
    simp only [armsRestProfil, Option.bind_eq_bind] at built
    cases left : bracedRestProfil oracle pc (tail.zahle 1) body with
    | none => simp only [left, Option.bind_none, reduceCtorEq] at built
    | some lr =>
      simp only [left, Option.bind_some] at built
      cases right : armsRestProfil oracle (pc + lr.length + 1) tail rest with
      | none => simp only [right, Option.bind_none, reduceCtorEq] at built
      | some rr =>
        simp only [right, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at built
        subst rows
        have ll := bracedRestProfil_laenge (oracle := oracle) (pc := pc) (tail := tail.zahle 1)
          (b := body) left
        have rl := armsRestProfil_laenge (oracle := oracle) (pc := pc + lr.length + 1)
          (tail := tail) (a := rest) right
        simp only [List.length_append, List.length_cons, List.length_nil, ll, rl]
        simp only [variantArms, MatchCode.prepend, List.length_cons, List.length_append]
  | payload name binder type body rest =>
    simp only [armsRestProfil, Option.bind_eq_bind] at built
    cases left : bracedRestProfil oracle pc (tail.zahle 2) body with
    | none => simp only [left, Option.bind_none, reduceCtorEq] at built
    | some lr =>
      simp only [left, Option.bind_some] at built
      cases right : armsRestProfil oracle (pc + lr.length + 2) tail rest with
      | none => simp only [right, Option.bind_none, reduceCtorEq] at built
      | some rr =>
        simp only [right, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at built
        subst rows
        have ll := bracedRestProfil_laenge (oracle := oracle) (pc := pc) (tail := tail.zahle 2)
          (b := body) left
        have rl := armsRestProfil_laenge (oracle := oracle) (pc := pc + lr.length + 2)
          (tail := tail) (a := rest) right
        simp only [List.length_append, List.length_cons, List.length_nil, ll, rl]
        simp only [variantArms, MatchCode.prepend, List.length_cons, List.length_append]
  | wildcard body allowed labels =>
    simp only [armsRestProfil] at built
    have hl := bracedRestProfil_laenge (oracle := oracle) (pc := pc) (tail := tail)
      (b := body) built
    simpa only [variantArms] using hl

end

end Gabbro.Core.Beobachtung
