module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Every reservation row of a profile charges at least one tick. -/
def ZeilenPositiv (rows : KostenRestProfil) : Prop :=
  ∀ row ∈ rows, 1 ≤ row.fest

private theorem zeilenPositiv_append {first second : KostenRestProfil}
    (left : ZeilenPositiv first) (right : ZeilenPositiv second) :
    ZeilenPositiv (first ++ second) := by
  intro row member
  simp only [List.mem_append] at member
  cases member with
  | inl here => exact left row here
  | inr there => exact right row there

private theorem zeilenPositiv_single {row : KostenRestZeile} (one : 1 ≤ row.fest) :
    ZeilenPositiv [row] := by
  intro item member
  simp only [List.mem_singleton] at member
  subst item
  exact one

private theorem vor_positiv (tail : KostenRestZeile) (ticks : Nat) :
    ZeilenPositiv (tail.vor ticks) := by
  intro row member
  simp only [KostenRestZeile.vor, List.mem_map] at member
  obtain ⟨offset, inside, rfl⟩ := member
  simp only [KostenRestZeile.zahle]
  have less : offset < ticks := List.mem_range.mp inside
  omega

private theorem zahle_positiv {tail : KostenRestZeile} {n : Nat}
    (tailPos : 1 ≤ tail.fest) : 1 ≤ (tail.zahle n).fest := by
  simp only [KostenRestZeile.zahle]
  omega

private theorem schleifenKopf_positiv (tail : KostenRestZeile)
    (test init condition body cleanup passes : Nat) :
    ZeilenPositiv (schleifenRestZeilen tail test init condition body cleanup passes).1 := by
  simp only [schleifenRestZeilen]
  apply zeilenPositiv_append
  · exact vor_positiv _ _
  · apply zeilenPositiv_append
    · exact vor_positiv _ _
    · apply zeilenPositiv_single
      omega

private theorem schleifenRueck_positiv (tail : KostenRestZeile)
    (test init condition body cleanup passes : Nat) :
    1 ≤ (schleifenRestZeilen tail test init condition body cleanup passes).2.fest := by
  simp only [schleifenRestZeilen]
  omega

mutual

private theorem stmtRestProfil_positiv (oracle : Identifier → Nat → Option Nat)
    (pc : Nat) (tail : KostenRestZeile) (tailPos : 1 ≤ tail.fest)
    (statement : Stmt result before after) :
    ∀ rows, stmtRestProfil oracle pc tail statement = some rows → ZeilenPositiv rows := by
  cases statement with
  | whileBounded condition bound static nonnegative handler body =>
      let init := (expr 0 bound).code.length + 1
      let check := (expr 0 condition).code.length
      cases cost : schaetzeBracedBlock oracle body with
      | none =>
          simp only [stmtRestProfil, cost, Option.bind_none]
          intro rows impossible
          cases impossible
      | some b =>
          let layout := schleifenRestZeilen tail (pc + init + check) init check b 0 (boundSchranke bound)
          cases inner : bracedRestProfil oracle (pc + layout.1.length) layout.2 body with
          | none =>
              simp only [stmtRestProfil, cost, inner, Option.bind_eq_bind, Option.bind_some,
                Option.bind_none]
              intro rows impossible
              cases impossible
          | some rows =>
              intro out eq
              simp only [stmtRestProfil, cost, inner, Option.bind_eq_bind, Option.bind_some] at eq
              cases eq
              exact zeilenPositiv_append
                (zeilenPositiv_append (schleifenKopf_positiv tail (pc + init + check) init check b 0
                  (boundSchranke bound))
                  (bracedRestProfil_positiv oracle (pc + layout.1.length) layout.2
                    (schleifenRueck_positiv tail (pc + init + check) init check b 0
                      (boundSchranke bound)) body rows inner))
                (zeilenPositiv_single (schleifenRueck_positiv tail (pc + init + check) init check
                  b 0 (boundSchranke bound)))
  | forRange name ordinary lo hi static handler body =>
      let init := (expr 0 lo).code.length + (expr 1 hi).code.length + 1
      cases cost : schaetzeBracedBlock oracle body with
      | none =>
          simp only [stmtRestProfil, cost, Option.bind_none]
          intro rows impossible
          cases impossible
      | some b =>
          let layout := schleifenRestZeilen tail (pc + init) init 0 b 1 (forSchranke lo hi)
          cases inner : bracedRestProfil oracle (pc + layout.1.length) layout.2 body with
          | none =>
              simp only [stmtRestProfil, cost, inner, Option.bind_eq_bind, Option.bind_some,
                Option.bind_none]
              intro rows impossible
              cases impossible
          | some rows =>
              intro out eq
              simp only [stmtRestProfil, cost, inner, Option.bind_eq_bind, Option.bind_some] at eq
              cases eq
              exact zeilenPositiv_append
                (zeilenPositiv_append
                  (zeilenPositiv_append
                    (schleifenKopf_positiv tail (pc + init) init 0 b 1 (forSchranke lo hi))
                    (bracedRestProfil_positiv oracle (pc + layout.1.length) layout.2
                      (schleifenRueck_positiv tail (pc + init) init 0 b 1 (forSchranke lo hi))
                      body rows inner))
                  (zeilenPositiv_single (schleifenRueck_positiv tail (pc + init) init 0 b 1
                    (forSchranke lo hi))))
                (zeilenPositiv_single (zahle_positiv tailPos))
  | ite condition yes no =>
      let head := (expr 0 condition).code.length + 1
      cases noCost : schaetzeBracedBlock oracle no with
      | none =>
          simp only [stmtRestProfil, noCost, Option.bind_none]
          intro rows impossible
          cases impossible
      | some noTicks =>
          cases yesRows : bracedRestProfil oracle (pc + head) (tail.zahle 1) yes with
          | none =>
              simp only [stmtRestProfil, noCost, yesRows, Option.bind_eq_bind, Option.bind_some,
                Option.bind_none]
              intro rows impossible
              cases impossible
          | some yesList =>
              cases noRows : bracedRestProfil oracle (pc + head + yesList.length + 1) tail no with
              | none =>
                  simp only [stmtRestProfil, noCost, yesRows, noRows, Option.bind_eq_bind,
                    Option.bind_some, Option.bind_none]
                  intro rows impossible
                  cases impossible
              | some noList =>
                  cases yesCost : schaetzeBracedBlock oracle yes with
                  | none =>
                      simp only [stmtRestProfil, noCost, yesRows, noRows, yesCost,
                        Option.bind_eq_bind, Option.bind_some, Option.bind_none]
                      intro rows impossible
                      cases impossible
                  | some yesTicks =>
                      intro out eq
                      simp only [stmtRestProfil, noCost, yesRows, noRows, yesCost,
                        Option.bind_eq_bind, Option.bind_some] at eq
                      cases eq
                      exact zeilenPositiv_append
                        (zeilenPositiv_append
                          (vor_positiv (tail.zahle (yesTicks + 1 + noTicks)) head)
                          (bracedRestProfil_positiv oracle (pc + head) (tail.zahle 1)
                            (zahle_positiv tailPos) yes yesList yesRows))
                        (zeilenPositiv_append
                          (zeilenPositiv_single (zahle_positiv tailPos))
                          (bracedRestProfil_positiv oracle
                            (pc + head + yesList.length + 1) tail tailPos no noList noRows))
  | variantMatch value arms =>
      let head := (expr 0 value).code.length + 1
      cases armsCost : schaetzeArme oracle arms with
      | none =>
          simp only [stmtRestProfil, armsCost, Option.bind_none]
          intro rows impossible
          cases impossible
      | some cost =>
          cases inner : armsRestProfil oracle (pc + head) tail arms with
          | none =>
              simp only [stmtRestProfil, armsCost, inner, Option.bind_eq_bind, Option.bind_some,
                Option.bind_none]
              intro rows impossible
              cases impossible
          | some rows =>
              intro out eq
              simp only [stmtRestProfil, armsCost, inner, Option.bind_eq_bind, Option.bind_some] at eq
              cases eq
              exact zeilenPositiv_append (vor_positiv (tail.zahle cost) head)
                (armsRestProfil_positiv oracle (pc + head) tail tailPos arms rows inner)
  | s =>
      cases estimate : schaetzeStmt oracle s with
      | none =>
          simp only [stmtRestProfil, estimate, Option.bind_none]
          intro rows impossible
          cases impossible
      | some cost =>
          intro out eq
          simp only [stmtRestProfil, estimate, Option.bind_some] at eq
          cases eq
          exact vor_positiv (tail.zahle (cost - (stmt s).code.length)) (stmt s).code.length

private theorem blockRestProfil_positiv (oracle : Identifier → Nat → Option Nat)
    (pc : Nat) (tail : KostenRestZeile) (tailPos : 1 ≤ tail.fest)
    (block : Block result before after) :
    ∀ rows, blockRestProfil oracle pc tail block = some rows → ZeilenPositiv rows := by
  cases block with
  | done =>
      intro rows eq
      simp only [blockRestProfil, Option.some.injEq] at eq
      subst rows
      intro row member
      simp only [List.not_mem_nil] at member
  | step first rest =>
      cases cost : schaetzeBlock oracle rest with
      | none =>
          simp only [blockRestProfil, cost, Option.bind_none]
          intro rows impossible
          cases impossible
      | some ticks =>
          cases left : stmtRestProfil oracle pc (tail.zahle ticks) first with
          | none =>
              simp only [blockRestProfil, cost, left, Option.bind_eq_bind, Option.bind_some,
                Option.bind_none]
              intro rows impossible
              cases impossible
          | some leftRows =>
              cases right : blockRestProfil oracle (pc + leftRows.length) tail rest with
              | none =>
                  simp only [blockRestProfil, cost, left, right, Option.bind_eq_bind,
                    Option.bind_some, Option.bind_none]
                  intro rows impossible
                  cases impossible
              | some rightRows =>
                  intro out eq
                  simp only [blockRestProfil, cost, left, right, Option.bind_eq_bind,
                    Option.bind_some] at eq
                  cases eq
                  exact zeilenPositiv_append
                    (stmtRestProfil_positiv oracle pc (tail.zahle ticks) (zahle_positiv tailPos)
                      first leftRows left)
                    (blockRestProfil_positiv oracle (pc + leftRows.length) tail tailPos rest
                      rightRows right)

private theorem bracedRestProfil_positiv (oracle : Identifier → Nat → Option Nat)
    (pc : Nat) (tail : KostenRestZeile) (tailPos : 1 ≤ tail.fest)
    (body : BracedBlock result before) :
    ∀ rows, bracedRestProfil oracle pc tail body = some rows → ZeilenPositiv rows := by
  cases body with
  | braces block =>
      cases inner : blockRestProfil oracle pc (tail.zahle 1) block with
      | none =>
          simp only [bracedRestProfil, inner, Option.bind_eq_bind, Option.bind_none]
          intro rows impossible
          cases impossible
      | some rows =>
          intro out eq
          simp only [bracedRestProfil, inner, Option.bind_eq_bind, Option.bind_some] at eq
          cases eq
          exact zeilenPositiv_append
            (blockRestProfil_positiv oracle pc (tail.zahle 1) (zahle_positiv tailPos) block rows inner)
            (zeilenPositiv_single (zahle_positiv tailPos))

private theorem armsRestProfil_positiv (oracle : Identifier → Nat → Option Nat)
    (pc : Nat) (tail : KostenRestZeile) (tailPos : 1 ≤ tail.fest)
    (arms : VariantArms result scope allowWildcard labels payloads) :
    ∀ rows, armsRestProfil oracle pc tail arms = some rows → ZeilenPositiv rows := by
  cases arms with
  | done =>
      intro rows eq
      simp only [armsRestProfil, Option.some.injEq] at eq
      subst rows
      intro row member
      simp only [List.not_mem_nil] at member
  | nullary label payload body rest =>
      cases left : bracedRestProfil oracle pc (tail.zahle 1) body with
      | none =>
          simp only [armsRestProfil, left, Option.bind_eq_bind, Option.bind_none]
          intro rows impossible
          cases impossible
      | some leftRows =>
          cases right : armsRestProfil oracle (pc + leftRows.length + 1) tail rest with
          | none =>
              simp only [armsRestProfil, left, right, Option.bind_eq_bind, Option.bind_some,
                Option.bind_none]
              intro rows impossible
              cases impossible
          | some rightRows =>
              intro out eq
              simp only [armsRestProfil, left, right, Option.bind_eq_bind, Option.bind_some] at eq
              cases eq
              exact zeilenPositiv_append
                (zeilenPositiv_append
                  (bracedRestProfil_positiv oracle pc (tail.zahle 1) (zahle_positiv tailPos)
                    body leftRows left)
                  (zeilenPositiv_single (zahle_positiv tailPos)))
                (armsRestProfil_positiv oracle (pc + leftRows.length + 1) tail tailPos rest
                  rightRows right)
  | payload label binder payloadType body rest =>
      cases left : bracedRestProfil oracle pc (tail.zahle 2) body with
      | none =>
          simp only [armsRestProfil, left, Option.bind_eq_bind, Option.bind_none]
          intro rows impossible
          cases impossible
      | some leftRows =>
          cases right : armsRestProfil oracle (pc + leftRows.length + 2) tail rest with
          | none =>
              simp only [armsRestProfil, left, right, Option.bind_eq_bind, Option.bind_some,
                Option.bind_none]
              intro rows impossible
              cases impossible
          | some rightRows =>
              intro out eq
              simp only [armsRestProfil, left, right, Option.bind_eq_bind, Option.bind_some] at eq
              cases eq
              exact zeilenPositiv_append
                (zeilenPositiv_append
                  (bracedRestProfil_positiv oracle pc (tail.zahle 2) (zahle_positiv tailPos)
                    body leftRows left)
                  (zeilenPositiv_append (zeilenPositiv_single (by simp only [KostenRestZeile.zahle]; omega))
                    (zeilenPositiv_single (zahle_positiv tailPos))))
                (armsRestProfil_positiv oracle (pc + leftRows.length + 2) tail tailPos rest
                  rightRows right)
  | wildcard body _ _ =>
      exact bracedRestProfil_positiv oracle pc tail tailPos body

end

end Gabbro.Core.Beobachtung
