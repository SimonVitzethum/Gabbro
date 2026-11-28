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
  · apply zeilenPositiv_append
    · exact vor_positiv _ _
    · exact vor_positiv _ _
  · apply zeilenPositiv_single
    omega

private theorem schleifenRueck_positiv (tail : KostenRestZeile)
    (test init condition body cleanup passes : Nat) :
    1 ≤ (schleifenRestZeilen tail test init condition body cleanup passes).2.fest := by
  simp only [schleifenRestZeilen, KostenRestZeile.zahle]
  omega

mutual

private theorem stmtRestProfil_positiv {result : Type} {before after : Scope}
    (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
    (tailPos : 1 ≤ tail.fest) (statement : Stmt result before after) :
    ∀ rows, stmtRestProfil oracle pc tail statement = some rows → ZeilenPositiv rows :=
  match statement with
  | .whileBounded condition bound static nonnegative handler body => by
      simp only [stmtRestProfil]
      split
      next h => intro rows h'; cases h'
      next b =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        split
        next h => intro rows h'; cases h'
        next rows =>
          intro out eq
          cases eq
          exact zeilenPositiv_append
            (zeilenPositiv_append
              (schleifenKopf_positiv tail _ _ _ _ _ _)
              (bracedRestProfil_positiv oracle _ _ _ body rows (by rfl)))
            (zeilenPositiv_single (schleifenRueck_positiv tail _ _ _ _ _ _))
  | .forRange name ordinary lo hi static handler body => by
      simp only [stmtRestProfil]
      split
      next h => intro rows h'; cases h'
      next b =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        split
        next h => intro rows h'; cases h'
        next rows =>
          intro out eq
          cases eq
          exact zeilenPositiv_append
            (zeilenPositiv_append
              (zeilenPositiv_append
                (schleifenKopf_positiv tail _ _ _ _ _ _)
                (bracedRestProfil_positiv oracle _ _ _ body rows (by rfl)))
              (zeilenPositiv_single (schleifenRueck_positiv tail _ _ _ _ _ _)))
            (zeilenPositiv_single (zahle_positiv tailPos))
  | .ite condition yes no => by
      simp only [stmtRestProfil]
      split
      next h => intro rows h'; cases h'
      next noTicks =>
        split
        next h => intro rows h'; cases h'
        next yesRows =>
          split
          next h => intro rows h'; cases h'
          next noRows =>
            split
            next h => intro rows h'; cases h'
            next yesTicks =>
              intro out eq
              cases eq
              exact zeilenPositiv_append
                (zeilenPositiv_append
                  (vor_positiv (tail.zahle (yesTicks + 1 + noTicks)) _)
                  (bracedRestProfil_positiv oracle _ _ _ yes yesRows (by rfl)))
                (zeilenPositiv_append
                  (zeilenPositiv_single (zahle_positiv tailPos))
                  (bracedRestProfil_positiv oracle _ _ _ no noRows (by rfl)))
  | .variantMatch value arms => by
      simp only [stmtRestProfil]
      split
      next h => intro rows h'; cases h'
      next cost =>
        split
        next h => intro rows h'; cases h'
        next rows =>
          intro out eq
          cases eq
          exact zeilenPositiv_append (vor_positiv (tail.zahle cost) _)
            (armsRestProfil_positiv oracle _ _ tailPos arms rows (by rfl))
  | other => by
      simp only [stmtRestProfil]
      split
      next h => intro rows h'; cases h'
      next cost =>
          intro out eq
          simp only [Option.bind_some] at eq
          cases eq
          exact vor_positiv (tail.zahle (cost - (stmt other).code.length)) _

termination_by stmtRestProfil_positiv _ _ _ _ statement => sizeOf statement

private theorem blockRestProfil_positiv {result : Type} {before after : Scope}
    (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
    (tailPos : 1 ≤ tail.fest) (block : Block result before after) :
    ∀ rows, blockRestProfil oracle pc tail block = some rows → ZeilenPositiv rows :=
  match block with
  | .done => by
      intro rows eq
      simp only [blockRestProfil] at eq
      cases eq
      intro row member
      simp only [List.not_mem_nil] at member
  | .step first rest => by
      simp only [blockRestProfil]
      split
      next h => intro rows h'; cases h'
      next ticks =>
        split
        next h => intro rows h'; cases h'
        next leftRows =>
          split
          next h => intro rows h'; cases h'
          next rightRows =>
            intro out eq
            cases eq
            exact zeilenPositiv_append
              (stmtRestProfil_positiv oracle pc (tail.zahle ticks) (zahle_positiv tailPos)
                first leftRows (by rfl))
              (blockRestProfil_positiv oracle _ tail tailPos rest rightRows (by rfl))

termination_by blockRestProfil_positiv _ _ _ _ block => sizeOf block

private theorem bracedRestProfil_positiv {result : Type} {before : Scope}
    (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
    (tailPos : 1 ≤ tail.fest) (body : BracedBlock result before) :
    ∀ rows, bracedRestProfil oracle pc tail body = some rows → ZeilenPositiv rows :=
  match body with
  | .braces block => by
      simp only [bracedRestProfil]
      split
      next h => intro rows h'; cases h'
      next rows =>
        intro out eq
        cases eq
        exact zeilenPositiv_append
          (blockRestProfil_positiv oracle pc (tail.zahle 1) (zahle_positiv tailPos)
            block rows (by rfl))
          (zeilenPositiv_single (zahle_positiv tailPos))

termination_by bracedRestProfil_positiv _ _ _ _ body => sizeOf body

private theorem armsRestProfil_positiv {result : Type} {scope : Scope} {allowWildcard : Bool}
    {labels : List (List Char)} {payloads : List (List (Ty .value))}
    (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
    (tailPos : 1 ≤ tail.fest) (arms : VariantArms result scope allowWildcard labels payloads) :
    ∀ rows, armsRestProfil oracle pc tail arms = some rows → ZeilenPositiv rows :=
  match arms with
  | .done => by
      intro rows eq
      simp only [armsRestProfil] at eq
      cases eq
      intro row member
      simp only [List.not_mem_nil] at member
  | .nullary label payload body rest => by
      simp only [armsRestProfil]
      split
      next h => intro rows h'; cases h'
      next leftRows =>
        split
        next h => intro rows h'; cases h'
        next rightRows =>
          intro out eq
          cases eq
          exact zeilenPositiv_append
            (zeilenPositiv_append
              (bracedRestProfil_positiv oracle pc (tail.zahle 1) (zahle_positiv tailPos)
                body leftRows (by rfl))
              (zeilenPositiv_single (zahle_positiv tailPos)))
            (armsRestProfil_positiv oracle _ tail tailPos rest rightRows (by rfl))
  | .payload label binder payloadType body rest => by
      simp only [armsRestProfil]
      split
      next h => intro rows h'; cases h'
      next leftRows =>
        split
        next h => intro rows h'; cases h'
        next rightRows =>
          intro out eq
          cases eq
          exact zeilenPositiv_append
            (zeilenPositiv_append
              (bracedRestProfil_positiv oracle pc (tail.zahle 2) (zahle_positiv tailPos)
                body leftRows (by rfl))
              (zeilenPositiv_append
                (zeilenPositiv_single (by simp only [KostenRestZeile.zahle]; omega))
                (zeilenPositiv_single (zahle_positiv tailPos))))
            (armsRestProfil_positiv oracle _ tail tailPos rest rightRows (by rfl))
  | .wildcard body _ _ => by
      exact bracedRestProfil_positiv oracle pc tail tailPos body

termination_by armsRestProfil_positiv _ _ _ _ arms => sizeOf arms

end

end Gabbro.Core.Beobachtung
