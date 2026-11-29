module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Restzeile

set_option maxHeartbeats 400000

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

-- Profile rows and generated code have the same length, phrased as an
-- equality of two option maps so it admits structural recursion.
mutual

theorem stmtRestProfil_laenge_map (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (s : Stmt result before after) :
    (stmtRestProfil oracle pc tail s).map List.length =
      (stmtRestProfil oracle pc tail s).map (fun _ => (stmt s).code.length) := by
  cases s
  case whileBounded =>
    rename_i lo hi nonnegative overflow condition bound staticBound body
    cases hb : schaetzeBracedBlock oracle body with
    | none => simp only [stmtRestProfil, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.map_none, Nat.add_assoc]
    | some b =>
      let head := (schleifenRestZeilen tail
        (pc + ((expr 0 bound).code.length + 1) + (expr 0 condition).code.length)
        ((expr 0 bound).code.length + 1) (expr 0 condition).code.length b 0
        (boundSchranke bound)).1
      let back := (schleifenRestZeilen tail
        (pc + ((expr 0 bound).code.length + 1) + (expr 0 condition).code.length)
        ((expr 0 bound).code.length + 1) (expr 0 condition).code.length b 0
        (boundSchranke bound)).2
      cases hrs : bracedRestProfil oracle (pc + head.length) back body with
      | none =>
        simp only [stmtRestProfil, hb, head, back, hrs, Option.bind_eq_bind, Option.bind_some,
          Option.bind_none, Option.map_none, Nat.add_assoc]
      | some rs =>
        have hlen := bracedRestProfil_laenge_map oracle (pc + head.length) back body
        rw [hrs] at hlen
        have hrl := Option.some.inj hlen
        simp only [stmtRestProfil, hb, head, back, hrs, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def, Option.map_some, Nat.add_assoc]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        rw [hrl]
        rw [schleifenRestZeilen_kopf_laenge]
        simp only [stmt, block, bracedBlock, variantArms, MatchCode.body,
          Fragment.mitScope, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
          List.length_append, List.length_cons, List.length_nil, List.length_singleton,
          Nat.add_zero, Nat.zero_add, Nat.add_assoc]
  case forRange =>
    rename_i low lowHi highLo high name ordinary overflow lo hi staticBounds body
    cases hb : schaetzeBracedBlock oracle body with
    | none => simp only [stmtRestProfil, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.map_none, Nat.add_assoc]
    | some b =>
      let head := (schleifenRestZeilen tail
        (pc + ((expr 0 lo).code.length + (expr 1 hi).code.length + 1))
        ((expr 0 lo).code.length + (expr 1 hi).code.length + 1) 0 b 1
        (forSchranke lo hi)).1
      let back := (schleifenRestZeilen tail
        (pc + ((expr 0 lo).code.length + (expr 1 hi).code.length + 1))
        ((expr 0 lo).code.length + (expr 1 hi).code.length + 1) 0 b 1
        (forSchranke lo hi)).2
      cases hrs : bracedRestProfil oracle (pc + head.length) back body with
      | none =>
        simp only [stmtRestProfil, hb, head, back, hrs, Option.bind_eq_bind, Option.bind_some,
          Option.bind_none, Option.map_none, Nat.add_assoc]
      | some rs =>
        have hlen := bracedRestProfil_laenge_map oracle (pc + head.length) back body
        rw [hrs] at hlen
        have hrl := Option.some.inj hlen
        simp only [stmtRestProfil, hb, head, back, hrs, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def, Option.map_some, Nat.add_assoc]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        rw [hrl]
        rw [schleifenRestZeilen_kopf_laenge]
        simp only [stmt, block, bracedBlock, variantArms, MatchCode.body,
          Fragment.mitScope, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
          List.length_append, List.length_cons, List.length_nil, List.length_singleton,
          Nat.add_zero, Nat.zero_add, Nat.add_assoc]
  case ite =>
    rename_i condition yes no
    cases hy : bracedRestProfil oracle (pc + (expr 0 condition).code.length + 1)
        (tail.zahle 1) yes with
    | none =>
      simp only [stmtRestProfil, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.map_none, Nat.add_assoc]
    | some yesRows =>
      cases hn : bracedRestProfil oracle
          (pc + (expr 0 condition).code.length + 1 + yesRows.length + 1) tail no with
      | none =>
        simp only [stmtRestProfil, hy, hn, Option.bind_eq_bind, Option.bind_some,
          Option.bind_none, Option.map_none, Nat.add_assoc]
      | some noRows =>
        cases hyes : schaetzeBracedBlock oracle yes with
        | none =>
          simp only [stmtRestProfil, hy, hn, hyes, Option.bind_eq_bind, Option.bind_some,
            Option.bind_none, Option.map_none, Nat.add_assoc]
        | some yesCost =>
          cases hno : schaetzeBracedBlock oracle no with
          | none =>
            simp only [stmtRestProfil, hy, hn, hyes, hno, Option.bind_eq_bind,
              Option.bind_none, Option.map_none, Nat.add_assoc]
          | some noCost =>
            have hylen := bracedRestProfil_laenge_map oracle
              (pc + (expr 0 condition).code.length + 1) (tail.zahle 1) yes
            rw [hy] at hylen
            have hyr := Option.some.inj hylen
            have hnlen := bracedRestProfil_laenge_map oracle
              (pc + (expr 0 condition).code.length + 1 + yesRows.length + 1) tail no
            rw [hn] at hnlen
            have hnr := Option.some.inj hnlen
            simp only [stmtRestProfil, hy, hn, hyes, hno, Option.bind_eq_bind,
              Option.bind_some, Option.pure_def, Option.map_some, Nat.add_assoc]
            simp only [List.length_append, kostenRestZeile_vor_laenge,
              List.length_cons, List.length_nil, Nat.add_zero]
            rw [hyr, hnr]
            simp only [stmt, block, bracedBlock, variantArms, MatchCode.body,
              Fragment.mitScope, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
              List.length_append, List.length_cons, List.length_nil, List.length_singleton,
              Nat.add_zero, Nat.zero_add, Nat.add_assoc]
  case variantMatch =>
    rename_i matchName labels payloads value arms
    cases ha : armsRestProfil oracle (pc + (expr 0 value).code.length + 1) tail arms with
    | none =>
      simp only [stmtRestProfil, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.map_none, Nat.add_assoc]
    | some rowsArms =>
      have halen := armsRestProfil_laenge_map oracle
        (pc + (expr 0 value).code.length + 1) tail arms
      rw [ha] at halen
      have har := Option.some.inj halen
      cases hac : schaetzeArme oracle arms with
      | none =>
        simp only [stmtRestProfil, ha, hac, Option.bind_eq_bind, Option.bind_some,
          Option.bind_none, Option.map_none, Nat.add_assoc]
      | some armsCost =>
        simp only [stmtRestProfil, ha, hac, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def, Option.map_some, Nat.add_assoc]
        simp only [List.length_append, kostenRestZeile_vor_laenge]
        rw [har]
        simp only [stmt, block, bracedBlock, variantArms, MatchCode.body,
          Fragment.mitScope, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
          List.length_append, List.length_cons, List.length_nil, List.length_singleton,
          Nat.add_zero, Nat.zero_add, Nat.add_assoc]
  case letValue =>
    simp only [stmtRestProfil]
    rw [option_bind_map, option_bind_map]
    apply option_bind_eq_of_forall
    intro cost
    simp only [Option.map_some, kostenRestZeile_vor_laenge]
  case assignVar =>
    simp only [stmtRestProfil]
    rw [option_bind_map, option_bind_map]
    apply option_bind_eq_of_forall
    intro cost
    simp only [Option.map_some, kostenRestZeile_vor_laenge]
  case ret =>
    simp only [stmtRestProfil]
    rw [option_bind_map, option_bind_map]
    apply option_bind_eq_of_forall
    intro cost
    simp only [Option.map_some, kostenRestZeile_vor_laenge]
  case retVoid =>
    simp only [stmtRestProfil]
    rw [option_bind_map, option_bind_map]
    apply option_bind_eq_of_forall
    intro cost
    simp only [Option.map_some, kostenRestZeile_vor_laenge]
  case letMutable =>
    simp only [stmtRestProfil]
    rw [option_bind_map, option_bind_map]
    apply option_bind_eq_of_forall
    intro cost
    simp only [Option.map_some, kostenRestZeile_vor_laenge]
  case directCall =>
    simp only [stmtRestProfil]
    rw [option_bind_map, option_bind_map]
    apply option_bind_eq_of_forall
    intro cost
    simp only [Option.map_some, kostenRestZeile_vor_laenge]
  case bindDirect =>
    simp only [stmtRestProfil]
    rw [option_bind_map, option_bind_map]
    apply option_bind_eq_of_forall
    intro cost
    simp only [Option.map_some, kostenRestZeile_vor_laenge]
  case tupleBind =>
    simp only [stmtRestProfil]
    rw [option_bind_map, option_bind_map]
    apply option_bind_eq_of_forall
    intro cost
    simp only [Option.map_some, kostenRestZeile_vor_laenge]
  case assignField =>
    simp only [stmtRestProfil]
    rw [option_bind_map, option_bind_map]
    apply option_bind_eq_of_forall
    intro cost
    simp only [Option.map_some, kostenRestZeile_vor_laenge]
  case letMutableValue =>
    simp only [stmtRestProfil]
    rw [option_bind_map, option_bind_map]
    apply option_bind_eq_of_forall
    intro cost
    simp only [Option.map_some, kostenRestZeile_vor_laenge]
  case letOption =>
    simp only [stmtRestProfil]
    rw [option_bind_map, option_bind_map]
    apply option_bind_eq_of_forall
    intro cost
    simp only [Option.map_some, kostenRestZeile_vor_laenge]
  case retOption =>
    simp only [stmtRestProfil]
    rw [option_bind_map, option_bind_map]
    apply option_bind_eq_of_forall
    intro cost
    simp only [Option.map_some, kostenRestZeile_vor_laenge]
  case letRegion =>
    simp only [stmtRestProfil]
    rw [option_bind_map, option_bind_map]
    apply option_bind_eq_of_forall
    intro cost
    simp only [Option.map_some, kostenRestZeile_vor_laenge]
  case forever =>
    simp only [stmtRestProfil]
    rw [option_bind_map, option_bind_map]
    apply option_bind_eq_of_forall
    intro cost
    simp only [Option.map_some, kostenRestZeile_vor_laenge]
  case access =>
    simp only [stmtRestProfil, Option.map_bind, Option.map_pure, kostenRestZeile_vor_laenge]

theorem blockRestProfil_laenge_map (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (b : Block result before after) :
    (blockRestProfil oracle pc tail b).map List.length =
      (blockRestProfil oracle pc tail b).map (fun _ => (block b).code.length) := by
  cases b
  case done => rfl
  case step =>
    rename_i first rest
    cases hc : schaetzeBlock oracle rest with
    | none => simp only [blockRestProfil, hc, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.map_none, Nat.add_assoc]
    | some c =>
      cases hl : stmtRestProfil oracle pc (tail.zahle c) first with
      | none =>
        simp only [blockRestProfil, hc, hl, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.map_none, Nat.add_assoc]
      | some left =>
        cases hrst : blockRestProfil oracle (pc + left.length) tail rest with
        | none =>
          simp only [blockRestProfil, hc, hl, hrst, Option.bind_eq_bind, Option.bind_some,
            Option.bind_none, Option.map_none, Nat.add_assoc]
        | some right =>
          have hllen := stmtRestProfil_laenge_map oracle pc (tail.zahle c) first
          rw [hl] at hllen
          have hrl := Option.some.inj hllen
          have hrstlen := blockRestProfil_laenge_map oracle (pc + left.length) tail rest
          rw [hrst] at hrstlen
          have hrr := Option.some.inj hrstlen
          simp only [blockRestProfil, hc, hl, hrst, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, Option.map_some, Nat.add_assoc]
          simp only [List.length_append]
          rw [hrl, hrr]
          simp only [block, Fragment.anhaengen, List.length_append]

theorem bracedRestProfil_laenge_map (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (b : BracedBlock result before) :
    (bracedRestProfil oracle pc tail b).map List.length =
      (bracedRestProfil oracle pc tail b).map (fun _ => (bracedBlock b).code.length) := by
  cases b
  case braces =>
    rename_i body
    cases hb : blockRestProfil oracle pc (tail.zahle 1) body with
    | none => simp only [bracedRestProfil, Option.map_bind, Option.map_none, Nat.add_assoc]
    | some inside =>
      have hlen := blockRestProfil_laenge_map oracle pc (tail.zahle 1) body
      rw [hb] at hlen
      have hr := Option.some.inj hlen
      simp only [bracedRestProfil, hb, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, Option.map_some, Nat.add_assoc]
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
      rw [hr]
      simp only [bracedBlock, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_singleton]

theorem armsRestProfil_laenge_map (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (arms : VariantArms result scope allow labels payloads) :
    (armsRestProfil oracle pc tail arms).map List.length =
      (armsRestProfil oracle pc tail arms).map (fun _ => (variantArms arms).body.code.length) := by
  cases arms
  case done => rfl
  case nullary =>
    rename_i label valid body rest
    cases hb : bracedRestProfil oracle pc (tail.zahle 1) body with
    | none => simp only [armsRestProfil, Option.map_bind, Option.map_none, Nat.add_assoc]
    | some rs =>
      have hblen := bracedRestProfil_laenge_map oracle pc (tail.zahle 1) body
      rw [hb] at hblen
      have hr := Option.some.inj hblen
      cases hrst : armsRestProfil oracle (pc + rs.length + 1) tail rest with
      | none => simp only [armsRestProfil, hb, Option.map_bind, Option.map_none, Nat.add_assoc]
      | some tailRows =>
        have hrstlen := armsRestProfil_laenge_map oracle (pc + rs.length + 1) tail rest
        rw [hrst] at hrstlen
        have hrr := Option.some.inj hrstlen
        simp only [armsRestProfil, hb, hrst, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.map_some, Nat.add_assoc]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        rw [hr, hrr]
        simp only [variantArms, MatchCode.body, Fragment.leer, Fragment.einzel,
          Fragment.anhaengen, MatchCode.prepend, List.length_append, List.length_nil,
          List.length_singleton, Nat.zero_add]
  case payload =>
    rename_i label binder ordinary body rest
    cases hb : bracedRestProfil oracle pc (tail.zahle 2) body with
    | none => simp only [armsRestProfil, Option.map_bind, Option.map_none, Nat.add_assoc]
    | some rs =>
      have hblen := bracedRestProfil_laenge_map oracle pc (tail.zahle 2) body
      rw [hb] at hblen
      have hr := Option.some.inj hblen
      cases hrst : armsRestProfil oracle (pc + rs.length + 2) tail rest with
      | none => simp only [armsRestProfil, hb, Option.map_bind, Option.map_none, Nat.add_assoc]
      | some tailRows =>
        have hrstlen := armsRestProfil_laenge_map oracle (pc + rs.length + 2) tail rest
        rw [hrst] at hrstlen
        have hrr := Option.some.inj hrstlen
        simp only [armsRestProfil, hb, hrst, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.map_some, Nat.add_assoc]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        rw [hr, hrr]
        simp only [variantArms, MatchCode.body, Fragment.leer, Fragment.einzel,
          Fragment.anhaengen, MatchCode.prepend, List.length_append, List.length_nil,
          List.length_singleton, Nat.zero_add]
        omega
  case wildcard =>
    rename_i body nonempty shape
    simpa only [armsRestProfil, variantArms, MatchCode.body] using
      bracedRestProfil_laenge_map oracle pc tail body

end

end Gabbro.Core.Beobachtung
