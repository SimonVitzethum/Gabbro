module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Restzeile

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The loop head reserves one row per setup, condition and test instruction. -/
theorem schleifenRestZeilen_kopf_laenge (tail : KostenRestZeile)
    (test init condition body cleanup passes : Nat) :
    (schleifenRestZeilen tail test init condition body cleanup passes).1.length =
      init + condition + 1 := by
  simp only [schleifenRestZeilen, kostenRestZeile_vor_laenge, List.length_append,
    List.length_singleton]
  omega

mutual

theorem stmtRestProfil_laenge (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (s : Stmt result before after) {rows : List KostenRestZeile}
    (h : stmtRestProfil oracle pc tail s = some rows) :
    rows.length = (stmt s).code.length := by
  cases s
  case whileBounded condition bound static nonnegative handler body =>
    let init := (expr 0 bound).code.length + 1
    let check := (expr 0 condition).code.length
    cases hcost : schaetzeBracedBlock oracle body with
    | none =>
      simp only [stmtRestProfil, init, check, hcost, Option.bind_eq_bind, Option.bind_none] at h
    | some b =>
      let head := (schleifenRestZeilen tail (pc + init + check) init check b 0
        (boundSchranke bound)).1
      let back := (schleifenRestZeilen tail (pc + init + check) init check b 0
        (boundSchranke bound)).2
      cases hrows : bracedRestProfil oracle (pc + head.length) back body with
      | none =>
        simp only [stmtRestProfil, init, check, hcost, head, back, hrows,
          Option.bind_eq_bind, Option.bind_none] at h
      | some rs =>
        have eq : rows = head ++ rs ++ [back] := by
          simpa only [stmtRestProfil, init, check, hcost, head, back, hrows,
            Option.bind_eq_bind, Option.bind_some] using h
        subst rows
        obtain ⟨_, hr⟩ := bracedRestProfil_laenge oracle (pc + head.length) back body hrows
        rw [List.length_append, List.length_append, List.length_singleton, hr]
        rw [schleifenRestZeilen_kopf_laenge]
        simp only [init, check, Fragment.anhaengen, Fragment.einzel, List.length_append,
          List.length_singleton]
        omega
  case forRange name ordinary lo hi static overflow body =>
    let init := (expr 0 lo).code.length + (expr 1 hi).code.length + 1
    cases hcost : schaetzeBracedBlock oracle body with
    | none =>
      simp only [stmtRestProfil, init, hcost, Option.bind_eq_bind, Option.bind_none] at h
    | some b =>
      let head := (schleifenRestZeilen tail (pc + init) init 0 b 1 (forSchranke lo hi)).1
      let back := (schleifenRestZeilen tail (pc + init) init 0 b 1 (forSchranke lo hi)).2
      cases hrows : bracedRestProfil oracle (pc + head.length) back body with
      | none =>
        simp only [stmtRestProfil, init, hcost, head, back, hrows,
          Option.bind_eq_bind, Option.bind_none] at h
      | some rs =>
        have eq : rows = head ++ rs ++ [back, tail.zahle 1] := by
          simpa only [stmtRestProfil, init, hcost, head, back, hrows,
            Option.bind_eq_bind, Option.bind_some] using h
        subst rows
        obtain ⟨_, hr⟩ := bracedRestProfil_laenge oracle (pc + head.length) back body hrows
        rw [List.length_append, List.length_append, List.length_append, List.length_singleton, hr]
        rw [schleifenRestZeilen_kopf_laenge]
        simp only [init, Fragment.anhaengen, Fragment.einzel, List.length_append,
          List.length_singleton]
        omega
  case ite condition yes no =>
    cases hno : schaetzeBracedBlock oracle no with
    | none =>
      simp only [stmtRestProfil, hno, Option.bind_eq_bind, Option.bind_none] at h
    | some noCost =>
      cases hyes : schaetzeBracedBlock oracle yes with
      | none =>
        simp only [stmtRestProfil, hno, hyes, Option.bind_eq_bind, Option.bind_none] at h
      | some yesCost =>
        let yesPc := pc + (expr 0 condition).code.length + 1
        cases hyRows : bracedRestProfil oracle yesPc (tail.zahle 1) yes with
        | none =>
          simp only [stmtRestProfil, hno, hyes, yesPc, hyRows,
            Option.bind_eq_bind, Option.bind_none] at h
        | some yesRows =>
          cases hnRows : bracedRestProfil oracle (yesPc + yesRows.length + 1) tail no with
          | none =>
            simp only [stmtRestProfil, hno, hyes, yesPc, hyRows, hnRows,
              Option.bind_eq_bind, Option.bind_none] at h
          | some noRows =>
            have eq : rows = (tail.zahle (yesCost + 1 + noCost)).vor
                ((expr 0 condition).code.length + 1) ++ yesRows ++ [tail.zahle 1] ++ noRows := by
              simpa only [stmtRestProfil, hno, hyes, yesPc, hyRows, hnRows,
                Option.bind_eq_bind, Option.bind_some] using h
            subst rows
            obtain ⟨_, hyr⟩ := bracedRestProfil_laenge oracle yesPc (tail.zahle 1) yes hyRows
            obtain ⟨_, hnr⟩ := bracedRestProfil_laenge oracle (yesPc + yesRows.length + 1) tail no hnRows
            simp only [List.length_append, kostenRestZeile_vor_laenge, List.length_singleton,
              hyr, hnr]
            simp only [Fragment.anhaengen, Fragment.einzel, List.length_append,
              List.length_singleton]
            omega
  case variantMatch value arms =>
    cases hArmCost : schaetzeArme oracle arms with
    | none =>
      simp only [stmtRestProfil, hArmCost, Option.bind_eq_bind, Option.bind_none] at h
    | some armsCost =>
      cases hArms : armsRestProfil oracle (pc + (expr 0 value).code.length + 1) tail arms with
      | none =>
        simp only [stmtRestProfil, hArmCost, hArms, Option.bind_eq_bind, Option.bind_none] at h
      | some rowsArms =>
        have eq : rows = (tail.zahle armsCost).vor ((expr 0 value).code.length + 1) ++ rowsArms := by
          simpa only [stmtRestProfil, hArmCost, hArms, Option.bind_eq_bind,
            Option.bind_some] using h
        subst rows
        obtain ⟨_, hr⟩ := armsRestProfil_laenge oracle (pc + (expr 0 value).code.length + 1)
          tail arms hArms
        simp only [List.length_append, kostenRestZeile_vor_laenge, hr]
        simp only [Fragment.anhaengen, Fragment.einzel, List.length_append, List.length_singleton]
        omega
  all_goals
    cases hcost : schaetzeStmt oracle _ with
    | none =>
      simp only [stmtRestProfil, hcost, Option.bind_eq_bind, Option.bind_none] at h
    | some cost =>
      simp only [stmtRestProfil, hcost, Option.bind_eq_bind, Option.bind_some] at h
      cases h
      rw [kostenRestZeile_vor_laenge]

theorem blockRestProfil_laenge (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (b : Block result before after) {rows : List KostenRestZeile}
    (h : blockRestProfil oracle pc tail b = some rows) :
    rows.length = (block b).code.length := by
  cases b
  case done =>
    simp only [blockRestProfil, block, Fragment.leer, List.length_nil] at h
    cases h
    rfl
  case step first rest =>
    cases hc : schaetzeBlock oracle rest with
    | none =>
      simp only [blockRestProfil, hc, Option.bind_eq_bind, Option.bind_none] at h
    | some cost =>
      cases hl : stmtRestProfil oracle pc (tail.zahle cost) first with
      | none =>
        simp only [blockRestProfil, hc, hl, Option.bind_eq_bind, Option.bind_none] at h
      | some left =>
        cases hr : blockRestProfil oracle (pc + left.length) tail rest with
        | none =>
          simp only [blockRestProfil, hc, hl, hr, Option.bind_eq_bind, Option.bind_none] at h
        | some right =>
          have eq : rows = left ++ right := by
            simpa only [blockRestProfil, hc, hl, hr, Option.bind_eq_bind, Option.bind_some] using h
          subst rows
          obtain ⟨_, hrl⟩ := stmtRestProfil_laenge oracle pc (tail.zahle cost) first hl
          obtain ⟨_, hrr⟩ := blockRestProfil_laenge oracle (pc + left.length) tail rest hr
          simp only [block, Fragment.anhaengen, List.length_append]
          rw [List.length_append, hrl, hrr]

theorem bracedRestProfil_laenge (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (b : BracedBlock result before) {rows : List KostenRestZeile}
    (h : bracedRestProfil oracle pc tail b = some rows) :
    rows.length = (bracedBlock b).code.length := by
  cases b
  case braces body =>
    cases hb : blockRestProfil oracle pc (tail.zahle 1) body with
    | none =>
      simp only [bracedRestProfil, hb, Option.bind_eq_bind, Option.bind_none] at h
    | some inside =>
      have eq : rows = inside ++ [tail.zahle 1] := by
        simpa only [bracedRestProfil, hb, Option.bind_eq_bind] using h
      subst rows
      obtain ⟨_, hr⟩ := blockRestProfil_laenge oracle pc (tail.zahle 1) body hb
      simp only [bracedBlock, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_singleton]
      rw [List.length_append, List.length_singleton, hr]

theorem armsRestProfil_laenge (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (arms : VariantArms result scope allow labels payloads)
    {rows : List KostenRestZeile} (h : armsRestProfil oracle pc tail arms = some rows) :
    rows.length = (variantArms arms).body.code.length := by
  cases arms
  case done =>
    simp only [armsRestProfil, variantArms, MatchCode.body, Fragment.leer, List.length_nil] at h
    cases h
    rfl
  case nullary label valid body rest =>
    let unit := tail.zahle 1
    cases hb : bracedRestProfil oracle pc unit body with
    | none =>
      simp only [armsRestProfil, hb, unit, Option.bind_eq_bind, Option.bind_none] at h
    | some rs =>
      cases hr : armsRestProfil oracle (pc + rs.length + 1) tail rest with
      | none =>
        simp only [armsRestProfil, hb, hr, unit, Option.bind_eq_bind, Option.bind_none] at h
      | some tailRows =>
        have eq : rows = rs ++ [unit] ++ tailRows := by
          simpa only [armsRestProfil, hb, hr, Option.bind_eq_bind, unit] using h
        subst rows
        obtain ⟨_, hbr⟩ := bracedRestProfil_laenge oracle pc unit body hb
        obtain ⟨_, hrr⟩ := armsRestProfil_laenge oracle (pc + rs.length + 1) tail rest hr
        simp only [variantArms, MatchCode.body, Fragment.leer, Fragment.einzel,
          Fragment.anhaengen, MatchCode.prepend, List.length_append, List.length_nil,
          List.length_singleton, Nat.zero_add]
        rw [List.length_append, List.length_append, List.length_singleton, hbr, hrr]
  case payload label binder ordinary body rest =>
    let unit := tail.zahle 2
    let unitOne := tail.zahle 1
    cases hb : bracedRestProfil oracle pc unit body with
    | none =>
      simp only [armsRestProfil, hb, unit, Option.bind_eq_bind, Option.bind_none] at h
    | some rs =>
      cases hr : armsRestProfil oracle (pc + rs.length + 2) tail rest with
      | none =>
        simp only [armsRestProfil, hb, hr, unit, unitOne, Option.bind_eq_bind,
          Option.bind_none] at h
      | some tailRows =>
        have eq : rows = rs ++ [unit, unitOne] ++ tailRows := by
          simpa only [armsRestProfil, hb, hr, Option.bind_eq_bind, unit, unitOne] using h
        subst rows
        obtain ⟨_, hbr⟩ := bracedRestProfil_laenge oracle pc unit body hb
        obtain ⟨_, hrr⟩ := armsRestProfil_laenge oracle (pc + rs.length + 2) tail rest hr
        simp only [variantArms, MatchCode.body, Fragment.leer, Fragment.einzel,
          Fragment.anhaengen, MatchCode.prepend, List.length_append, List.length_nil,
          List.length_singleton, Nat.zero_add]
        rw [List.length_append, List.length_append, List.length_append, List.length_singleton, hbr, hrr]
  case wildcard body nonempty shape =>
    simpa only [armsRestProfil, variantArms, MatchCode.body] using
      bracedRestProfil_laenge oracle pc tail body h

end

end Gabbro.Core.Beobachtung
