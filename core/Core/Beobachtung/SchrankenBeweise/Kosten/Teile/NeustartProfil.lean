module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget
public import Core.Beobachtung.SchrankenBeweise.Kosten.AufrufEbenen
public import Core.Beobachtung.SchrankenBeweise.Kosten.SchleifenBudget

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

mutual

private lemma stmtRestProfil_erfolg {oracle : Identifier → Nat → Option Nat}
    {pc : Nat} {tail : KostenRestZeile} (s : Stmt result before after) {cost : Nat}
    (computed : schaetzeStmt oracle s = some cost) :
    ∃ rows, stmtRestProfil oracle pc tail s = some rows := by
  match s with
  | .whileBounded condition bound static nonnegative handler body =>
    simp only [schaetzeStmt] at computed
    cases hb : schaetzeBracedBlock oracle body with
    | none => simp only [hb, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
    | some b =>
      let init := (expr 0 bound).code.length + 1
      let check := (expr 0 condition).code.length
      let pair := schleifenRestZeilen tail (pc + init + check) init check b 0 (boundSchranke bound)
      obtain ⟨rows, hrows⟩ := bracedRestProfil_erfolg
        (oracle := oracle) (pc := pc + pair.1.length) (tail := pair.2) (body := body) hb
      refine ⟨pair.1 ++ rows ++ [pair.2], ?_⟩
      dsimp only [pair] at hrows ⊢
      simp only [stmtRestProfil, hb, hrows, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | .forRange name ordinary lo hi static handler body =>
    simp only [schaetzeStmt] at computed
    cases hb : schaetzeBracedBlock oracle body with
    | none => simp only [hb, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
    | some b =>
      let init := (expr 0 lo).code.length + (expr 1 hi).code.length + 1
      let pair := schleifenRestZeilen tail (pc + init) init 0 b 1 (forSchranke lo hi)
      obtain ⟨rows, hrows⟩ := bracedRestProfil_erfolg
        (oracle := oracle) (pc := pc + pair.1.length) (tail := pair.2) (body := body) hb
      refine ⟨pair.1 ++ rows ++ [pair.2, tail.zahle 1], ?_⟩
      dsimp only [pair] at hrows ⊢
      simp only [stmtRestProfil, hb, hrows, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | .ite condition yes no =>
    simp only [schaetzeStmt] at computed
    cases hn : schaetzeBracedBlock oracle no with
    | none => simp only [hn, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
    | some cn =>
      cases hy : schaetzeBracedBlock oracle yes with
      | none => simp only [hn, hy, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
      | some cy =>
        obtain ⟨yesRows, hyes⟩ := bracedRestProfil_erfolg
          (oracle := oracle) (pc := pc + ((expr 0 condition).code.length + 1))
          (tail := tail.zahle 1) (body := yes) hy
        obtain ⟨noRows, hno⟩ := bracedRestProfil_erfolg
          (oracle := oracle) (pc := pc + ((expr 0 condition).code.length + 1) + yesRows.length + 1)
          (tail := tail) (body := no) hn
        refine ⟨(tail.zahle (cy + 1 + cn)).vor ((expr 0 condition).code.length + 1) ++
          yesRows ++ [tail.zahle 1] ++ noRows, ?_⟩
        unfold stmtRestProfil
        dsimp only
        rw [hn, hyes]
        simp only [Option.bind_eq_bind, Option.bind_some]
        rw [hno, hy]
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | .variantMatch value arms =>
    simp only [schaetzeStmt] at computed
    cases ha : schaetzeArme oracle arms with
    | none => simp only [ha, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
    | some a =>
      obtain ⟨rows, hrows⟩ := armsRestProfil_erfolg
        (oracle := oracle) (pc := pc + ((expr 0 value).code.length + 1)) (tail := tail) (arms := arms) ha
      refine ⟨(tail.zahle a).vor ((expr 0 value).code.length + 1) ++ rows, ?_⟩
      unfold stmtRestProfil
      dsimp only
      rw [ha, hrows]
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | _ =>
    refine ⟨_, ?_⟩
    simp only [stmtRestProfil, schaetzeStmt, Option.some.injEq] at computed ⊢
    subst cost
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
termination_by sizeOf s
decreasing_by simp [sizeOf]

private lemma blockRestProfil_erfolg {oracle : Identifier → Nat → Option Nat}
    {pc : Nat} {tail : KostenRestZeile} (block : Block result before after) {cost : Nat}
    (computed : schaetzeBlock oracle block = some cost) :
    ∃ rows, blockRestProfil oracle pc tail block = some rows := by
  cases block with
  | done => exact ⟨[], rfl⟩
  | step first rest =>
    simp only [schaetzeBlock] at computed
    cases hf : schaetzeStmt oracle first with
    | none => simp only [hf, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
    | some _ =>
      cases hr : schaetzeBlock oracle rest with
      | none => simp only [hf, hr, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
      | some cr =>
        obtain ⟨left, hleft⟩ := stmtRestProfil_erfolg (oracle := oracle)
          (pc := pc) (tail := tail.zahle cr) (s := first) hf
        obtain ⟨right, hright⟩ := blockRestProfil_erfolg (oracle := oracle)
          (pc := pc + left.length) (tail := tail) (block := rest) hr
        refine ⟨left ++ right, ?_⟩
        simp only [blockRestProfil, hr, hleft, hright, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
termination_by sizeOf block
decreasing_by simp [sizeOf]

private lemma bracedRestProfil_erfolg {oracle : Identifier → Nat → Option Nat}
    {pc : Nat} {tail : KostenRestZeile} (body : BracedBlock result before) {cost : Nat}
    (computed : schaetzeBracedBlock oracle body = some cost) :
    ∃ rows, bracedRestProfil oracle pc tail body = some rows := by
  cases body with
  | braces block =>
    simp only [schaetzeBracedBlock] at computed
    cases hb : schaetzeBlock oracle block with
    | none => simp only [hb, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
    | some _ =>
      obtain ⟨rows, hrows⟩ := blockRestProfil_erfolg (oracle := oracle)
        (pc := pc) (tail := tail.zahle 1) (block := block) hb
      refine ⟨rows ++ [tail.zahle 1], ?_⟩
      simp only [bracedRestProfil, hb, hrows, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
termination_by sizeOf body
decreasing_by simp [sizeOf]

private lemma armsRestProfil_erfolg {oracle : Identifier → Nat → Option Nat}
    {pc : Nat} {tail : KostenRestZeile} (arms : VariantArms result scope allow labels payloads) {cost : Nat}
    (computed : schaetzeArme oracle arms = some cost) :
    ∃ rows, armsRestProfil oracle pc tail arms = some rows := by
  cases arms with
  | done => exact ⟨[], rfl⟩
  | nullary label caseName body rest =>
    simp only [schaetzeArme] at computed
    cases hb : schaetzeBracedBlock oracle body with
    | none => simp only [hb, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
    | some _ =>
      cases hr : schaetzeArme oracle rest with
      | none => simp only [hb, hr, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
      | some _ =>
        obtain ⟨left, hleft⟩ := bracedRestProfil_erfolg (oracle := oracle)
          (pc := pc) (tail := tail.zahle 1) (body := body) hb
        obtain ⟨right, hright⟩ := armsRestProfil_erfolg (oracle := oracle)
          (pc := pc + left.length + 1) (tail := tail) (arms := rest) hr
        refine ⟨left ++ [tail.zahle 1] ++ right, ?_⟩
        simp only [armsRestProfil, hb, hr, hleft, hright, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | payload label binder ordinary body rest =>
    simp only [schaetzeArme] at computed
    cases hb : schaetzeBracedBlock oracle body with
    | none => simp only [hb, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
    | some _ =>
      cases hr : schaetzeArme oracle rest with
      | none => simp only [hb, hr, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
      | some _ =>
        obtain ⟨left, hleft⟩ := bracedRestProfil_erfolg (oracle := oracle)
          (pc := pc) (tail := tail.zahle 2) (body := body) hb
        obtain ⟨right, hright⟩ := armsRestProfil_erfolg (oracle := oracle)
          (pc := pc + left.length + 2) (tail := tail) (arms := rest) hr
        refine ⟨left ++ [tail.zahle 2, tail.zahle 1] ++ right, ?_⟩
        simp only [armsRestProfil, hb, hr, hleft, hright, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | wildcard body nonempty shape =>
    exact bracedRestProfil_erfolg (oracle := oracle) (pc := pc) (tail := tail) (body := body) computed
termination_by sizeOf arms
decreasing_by simp [sizeOf]

end

end Gabbro.Core.Beobachtung
