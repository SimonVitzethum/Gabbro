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

private theorem bind_some_positiv {α : Type} {x : Option α} {f : α → Option KostenRestProfil}
    (step : ∀ a, x = some a → ∀ rows, f a = some rows → ZeilenPositiv rows) :
    ∀ rows, x.bind f = some rows → ZeilenPositiv rows := by
  intro rows eq
  cases h : x with
  | none =>
      simp only [h, Option.bind_eq_bind, Option.bind_none] at eq
      cases eq
  | some a =>
      simp only [h, Option.bind_eq_bind, Option.bind_some] at eq
      exact step a h rows eq

private theorem schleifenKopf_positiv (tail : KostenRestZeile)
    (test init condition body cleanup passes : Nat) :
    ZeilenPositiv (schleifenRestZeilen tail test init condition body cleanup passes).1 := by
  simp only [schleifenRestZeilen]
  apply zeilenPositiv_append
  · apply zeilenPositiv_append
    · exact vor_positiv _ _
    · exact vor_positiv _ _
  · apply zeilenPositiv_single
    change 1 ≤ 1 + cleanup + tail.fest
    omega

private theorem schleifenRueck_positiv (tail : KostenRestZeile)
    (test init condition body cleanup passes : Nat) :
    1 ≤ (schleifenRestZeilen tail test init condition body cleanup passes).2.fest := by
  simp only [schleifenRestZeilen, KostenRestZeile.zahle]
  omega

mutual

private theorem stmtRestProfil_positiv
    (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
    (tailPos : 1 ≤ tail.fest) (statement : Stmt result before after) :
    ∀ rows, stmtRestProfil oracle pc tail statement = some rows → ZeilenPositiv rows :=
  match statement with
  | .whileBounded condition bound static nonnegative handler body => by
      simp only [stmtRestProfil]
      apply bind_some_positiv
      intro b _
      apply bind_some_positiv
      intro innerRows hinner out eq
      change some (_ ++ innerRows ++ [_] : KostenRestProfil) = some out at eq
      cases eq
      apply zeilenPositiv_append
      · apply zeilenPositiv_append
        · exact schleifenKopf_positiv tail _ _ _ _ _ _
        · exact bracedRestProfil_positiv oracle _ _ _ body innerRows hinner
      · exact zeilenPositiv_single (schleifenRueck_positiv tail _ _ _ _ _ _)
  | .forRange name ordinary lo hi static handler body => by
      simp only [stmtRestProfil]
      apply bind_some_positiv
      intro b _
      apply bind_some_positiv
      intro innerRows hinner out eq
      change some (_ ++ innerRows ++ [_, _] : KostenRestProfil) = some out at eq
      cases eq
      apply zeilenPositiv_append
      · apply zeilenPositiv_append
        · apply zeilenPositiv_append
          · exact schleifenKopf_positiv tail _ _ _ _ _ _
          · exact bracedRestProfil_positiv oracle _ _ _ body innerRows hinner
        · exact zeilenPositiv_single (schleifenRueck_positiv tail _ _ _ _ _ _)
      · exact zeilenPositiv_single (zahle_positiv tailPos)
  | .ite condition yes no => by
      simp only [stmtRestProfil]
      apply bind_some_positiv
      intro noTicks _
      apply bind_some_positiv
      intro yesRows hyes
      apply bind_some_positiv
      intro noRows hno
      apply bind_some_positiv
      intro yesTicks _ out eq
      change some (_ ++ yesRows ++ [_] ++ noRows : KostenRestProfil) = some out at eq
      cases eq
      apply zeilenPositiv_append
      · apply zeilenPositiv_append
        · exact vor_positiv (tail.zahle (yesTicks + 1 + noTicks)) _
        · exact bracedRestProfil_positiv oracle _ _ _ yes yesRows hyes
      · apply zeilenPositiv_append
        · exact zeilenPositiv_single (zahle_positiv tailPos)
        · exact bracedRestProfil_positiv oracle _ _ _ no noRows hno
  | .variantMatch value arms => by
      simp only [stmtRestProfil]
      apply bind_some_positiv
      intro cost _
      apply bind_some_positiv
      intro innerRows hinner out eq
      change some (_ ++ innerRows : KostenRestProfil) = some out at eq
      cases eq
      apply zeilenPositiv_append
      · exact vor_positiv (tail.zahle cost) _
      · exact armsRestProfil_positiv oracle _ _ tailPos arms innerRows hinner
  | other => by
      simp only [stmtRestProfil]
      apply bind_some_positiv
      intro cost _ out eq
      change some (_ : KostenRestProfil) = some out at eq
      cases eq
      exact vor_positiv (tail.zahle (cost - (stmt other).code.length)) _

termination_by stmtRestProfil_positiv _ _ _ _ statement => sizeOf statement

private theorem blockRestProfil_positiv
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
      apply bind_some_positiv
      intro ticks _
      apply bind_some_positiv
      intro leftRows hleft
      apply bind_some_positiv
      intro rightRows hright out eq
      change some (leftRows ++ rightRows) = some out at eq
      cases eq
      apply zeilenPositiv_append
      · exact stmtRestProfil_positiv oracle pc (tail.zahle ticks) (zahle_positiv tailPos)
          first leftRows hleft
      · exact blockRestProfil_positiv oracle _ tail tailPos rest rightRows hright

termination_by blockRestProfil_positiv _ _ _ _ block => sizeOf block

private theorem bracedRestProfil_positiv
    (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
    (tailPos : 1 ≤ tail.fest) (body : BracedBlock result before) :
    ∀ rows, bracedRestProfil oracle pc tail body = some rows → ZeilenPositiv rows :=
  match body with
  | .braces block => by
      simp only [bracedRestProfil]
      apply bind_some_positiv
      intro innerRows hinner out eq
      change some (_ ++ [_] : KostenRestProfil) = some out at eq
      cases eq
      apply zeilenPositiv_append
      · exact blockRestProfil_positiv oracle pc (tail.zahle 1) (zahle_positiv tailPos)
          block innerRows hinner
      · exact zeilenPositiv_single (zahle_positiv tailPos)

termination_by bracedRestProfil_positiv _ _ _ _ body => sizeOf body

private theorem armsRestProfil_positiv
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
      apply bind_some_positiv
      intro leftRows hleft
      apply bind_some_positiv
      intro rightRows hright out eq
      change some (_ ++ [_] ++ rightRows : KostenRestProfil) = some out at eq
      cases eq
      apply zeilenPositiv_append
      · apply zeilenPositiv_append
        · exact bracedRestProfil_positiv oracle pc (tail.zahle 1) (zahle_positiv tailPos)
            body leftRows hleft
        · exact zeilenPositiv_single (zahle_positiv tailPos)
      · exact armsRestProfil_positiv oracle _ tail tailPos rest rightRows hright
  | .payload label binder payloadType body rest => by
      simp only [armsRestProfil]
      apply bind_some_positiv
      intro leftRows hleft
      apply bind_some_positiv
      intro rightRows hright out eq
      change some (_ ++ [_, _] ++ rightRows : KostenRestProfil) = some out at eq
      cases eq
      apply zeilenPositiv_append
      · apply zeilenPositiv_append
        · exact bracedRestProfil_positiv oracle pc (tail.zahle 2) (zahle_positiv tailPos)
            body leftRows hleft
        · apply zeilenPositiv_append
          · exact zeilenPositiv_single (by simp only [KostenRestZeile.zahle]; omega)
          · exact zeilenPositiv_single (zahle_positiv tailPos)
      · exact armsRestProfil_positiv oracle _ tail tailPos rest rightRows hright
  | .wildcard body _ _ =>
      bracedRestProfil_positiv oracle pc tail tailPos body

termination_by armsRestProfil_positiv _ _ _ _ arms => sizeOf arms

end

end Gabbro.Core.Beobachtung
