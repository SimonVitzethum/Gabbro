module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget
public import Core.Beobachtung.SchrankenBeweise.Kosten.AufrufEbenen
public import Core.Beobachtung.SchrankenBeweise.Kosten.SchleifenBudget

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem stmtSizePos (s : Stmt result before after) : 0 < sizeOf s := by
  cases s <;>
    simp only [Stmt.letValue.sizeOf_spec, Stmt.assignVar.sizeOf_spec, Stmt.ret.sizeOf_spec,
      Stmt.ite.sizeOf_spec, Stmt.retVoid.sizeOf_spec, Stmt.letMutable.sizeOf_spec,
      Stmt.directCall.sizeOf_spec, Stmt.bindDirect.sizeOf_spec, Stmt.whileBounded.sizeOf_spec,
      Stmt.forRange.sizeOf_spec, Stmt.tupleBind.sizeOf_spec, Stmt.assignField.sizeOf_spec,
      Stmt.letMutableValue.sizeOf_spec, Stmt.variantMatch.sizeOf_spec, Stmt.letOption.sizeOf_spec,
      Stmt.retOption.sizeOf_spec, Stmt.letRegion.sizeOf_spec, Stmt.forever.sizeOf_spec,
      Stmt.access.sizeOf_spec, sizeOf_default] <;> omega

private theorem blockSizePos (block : Block result before after) : 0 < sizeOf block := by
  cases block <;> simp only [Block.done.sizeOf_spec, Block.step.sizeOf_spec, sizeOf_default] <;> omega

private theorem bracedSizePos (body : BracedBlock result before) : 0 < sizeOf body := by
  cases body <;> simp only [BracedBlock.braces.sizeOf_spec, sizeOf_default] <;> omega

private theorem armsSizePos (arms : VariantArms result scope allow labels payloads) :
    0 < sizeOf arms := by
  cases arms <;>
    simp only [VariantArms.done.sizeOf_spec, VariantArms.nullary.sizeOf_spec,
      VariantArms.payload.sizeOf_spec, VariantArms.wildcard.sizeOf_spec,
      sizeOf_default] <;> omega

/-- Every profile function succeeds on estimator-finite syntax. The shared fuel
    bounds syntax size, so the four mutually dependent functions are proved by one
    induction on a natural number instead of a mutual recursion. -/
private lemma profileErfolg (fuel : Nat) :
    (∀ (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
      (s : Stmt result before after) (cost : Nat),
      sizeOf s ≤ fuel → schaetzeStmt oracle s = some cost →
      ∃ rows, stmtRestProfil oracle pc tail s = some rows) ∧
    (∀ (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
      (block : Block result before after) (cost : Nat),
      sizeOf block ≤ fuel → schaetzeBlock oracle block = some cost →
      ∃ rows, blockRestProfil oracle pc tail block = some rows) ∧
    (∀ (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
      (body : BracedBlock result before) (cost : Nat),
      sizeOf body ≤ fuel → schaetzeBracedBlock oracle body = some cost →
      ∃ rows, bracedRestProfil oracle pc tail body = some rows) ∧
    (∀ (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
      (arms : VariantArms result scope allow labels payloads) (cost : Nat),
      sizeOf arms ≤ fuel → schaetzeArme oracle arms = some cost →
      ∃ rows, armsRestProfil oracle pc tail arms = some rows) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro oracle pc tail s cost hsize computed
      have positive := stmtSizePos s
      omega
    · intro oracle pc tail block cost hsize computed
      have positive := blockSizePos block
      omega
    · intro oracle pc tail body cost hsize computed
      have positive := bracedSizePos body
      omega
    · intro oracle pc tail arms cost hsize computed
      have positive := armsSizePos arms
      omega
  | succ fuel ih =>
    rcases ih with ⟨ihStmt, ihBlock, ihBraced, ihArms⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro oracle pc tail s cost hsize computed
      match s with
      | .whileBounded condition bound static nonnegative handler body =>
        simp only [schaetzeStmt] at computed
        cases hb : schaetzeBracedBlock oracle body with
        | none => simp only [hb, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
        | some b =>
          have smaller : sizeOf body ≤ fuel := by
            have strict : sizeOf body < sizeOf
                (Stmt.whileBounded condition bound static nonnegative handler body) := by
              simp only [Stmt.whileBounded.sizeOf_spec, sizeOf_default]
              omega
            omega
          obtain ⟨rows, hrows⟩ := ihBraced oracle
            (pc +
              ((schleifenRestZeilen tail
                (pc + ((expr 0 bound).code.length + 1) + (expr 0 condition).code.length)
                ((expr 0 bound).code.length + 1) (expr 0 condition).code.length b 0
                (boundSchranke bound)).1).length)
            ((schleifenRestZeilen tail
              (pc + ((expr 0 bound).code.length + 1) + (expr 0 condition).code.length)
              ((expr 0 bound).code.length + 1) (expr 0 condition).code.length b 0
              (boundSchranke bound)).2)
            body b smaller hb
          let pair := schleifenRestZeilen tail
            (pc + ((expr 0 bound).code.length + 1) + (expr 0 condition).code.length)
            ((expr 0 bound).code.length + 1) (expr 0 condition).code.length b 0
            (boundSchranke bound)
          refine ⟨pair.1 ++ rows ++ [pair.2], ?_⟩
          dsimp only [pair] at hrows ⊢
          unfold stmtRestProfil
          dsimp only
          rw [hb, hrows]
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      | .forRange name ordinary lo hi static handler body =>
        simp only [schaetzeStmt] at computed
        cases hb : schaetzeBracedBlock oracle body with
        | none => simp only [hb, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
        | some b =>
          have smaller : sizeOf body ≤ fuel := by
            have strict : sizeOf body < sizeOf
                (Stmt.forRange name ordinary lo hi static handler body) := by
              simp only [Stmt.forRange.sizeOf_spec, sizeOf_default]
              omega
            omega
          let pair := schleifenRestZeilen tail
            (pc + ((expr 0 lo).code.length + (expr 1 hi).code.length + 1))
            ((expr 0 lo).code.length + (expr 1 hi).code.length + 1) 0 b 1 (forSchranke lo hi)
          obtain ⟨rows, hrows⟩ := ihBraced oracle (pc + pair.1.length) pair.2
            body b smaller hb
          refine ⟨pair.1 ++ rows ++ [pair.2, tail.zahle 1], ?_⟩
          dsimp only [pair] at hrows ⊢
          unfold stmtRestProfil
          dsimp only
          rw [hb, hrows]
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      | .ite condition yes no =>
        simp only [schaetzeStmt] at computed
        cases hn : schaetzeBracedBlock oracle no with
        | none => simp only [hn, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
        | some cn =>
          cases hy : schaetzeBracedBlock oracle yes with
          | none => simp only [hn, hy, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
          | some cy =>
            have smallerYes : sizeOf yes ≤ fuel := by
              have strict : sizeOf yes < sizeOf (.ite condition yes no) := by
                simp only [Stmt.ite.sizeOf_spec, sizeOf_default]
                omega
              omega
            have smallerNo : sizeOf no ≤ fuel := by
              have strict : sizeOf no < sizeOf (.ite condition yes no) := by
                simp only [Stmt.ite.sizeOf_spec, sizeOf_default]
                omega
              omega
            obtain ⟨yesRows, hyes⟩ := ihBraced oracle
              (pc + ((expr 0 condition).code.length + 1)) (tail.zahle 1)
              yes cy smallerYes hy
            obtain ⟨noRows, hno⟩ := ihBraced oracle
              (pc + ((expr 0 condition).code.length + 1) + yesRows.length + 1) tail
              no cn smallerNo hn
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
          have smaller : sizeOf arms ≤ fuel := by
            have strict : sizeOf arms < sizeOf (.variantMatch value arms) := by
              simp only [Stmt.variantMatch.sizeOf_spec, sizeOf_default]
              omega
            omega
          obtain ⟨rows, hrows⟩ := ihArms oracle
            (pc + ((expr 0 value).code.length + 1)) tail arms a smaller ha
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
    · intro oracle pc tail block cost hsize computed
      cases block with
      | done => exact ⟨[], rfl⟩
      | step first rest =>
        simp only [schaetzeBlock] at computed
        cases hf : schaetzeStmt oracle first with
        | none => simp only [hf, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
        | some cf =>
          cases hr : schaetzeBlock oracle rest with
          | none => simp only [hf, hr, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
          | some cr =>
            have smallerFirst : sizeOf first ≤ fuel := by
              have strict : sizeOf first < sizeOf (.step first rest) := by
                simp only [Block.step.sizeOf_spec, sizeOf_default]
                omega
              omega
            have smallerRest : sizeOf rest ≤ fuel := by
              have strict : sizeOf rest < sizeOf (.step first rest) := by
                simp only [Block.step.sizeOf_spec, sizeOf_default]
                omega
              omega
            obtain ⟨left, hleft⟩ := ihStmt oracle pc (tail.zahle cr) first cf smallerFirst hf
            obtain ⟨right, hright⟩ := ihBlock oracle (pc + left.length) tail rest cr smallerRest hr
            refine ⟨left ++ right, ?_⟩
            simp only [blockRestProfil, hr, hleft, hright,
              Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    · intro oracle pc tail body cost hsize computed
      cases body with
      | braces block =>
        simp only [schaetzeBracedBlock] at computed
        cases hb : schaetzeBlock oracle block with
        | none => simp only [hb, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
        | some b =>
          have smaller : sizeOf block ≤ fuel := by
            have strict : sizeOf block < sizeOf (.braces block) := by
              simp only [BracedBlock.braces.sizeOf_spec, sizeOf_default]
              omega
            omega
          obtain ⟨rows, hrows⟩ := ihBlock oracle pc (tail.zahle 1) block b smaller hb
          refine ⟨rows ++ [tail.zahle 1], ?_⟩
          simp only [bracedRestProfil, hb, hrows,
            Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    · intro oracle pc tail arms cost hsize computed
      cases arms with
      | done => exact ⟨[], rfl⟩
      | nullary label caseName body rest =>
        simp only [schaetzeArme] at computed
        cases hb : schaetzeBracedBlock oracle body with
        | none => simp only [hb, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
        | some b =>
          cases hr : schaetzeArme oracle rest with
          | none => simp only [hb, hr, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
          | some cr =>
            have smallerBody : sizeOf body ≤ fuel := by
              have strict : sizeOf body < sizeOf (.nullary label caseName body rest) := by
                simp only [VariantArms.nullary.sizeOf_spec, sizeOf_default]
                omega
              omega
            have smallerRest : sizeOf rest ≤ fuel := by
              have strict : sizeOf rest < sizeOf (.nullary label caseName body rest) := by
                simp only [VariantArms.nullary.sizeOf_spec, sizeOf_default]
                omega
              omega
            obtain ⟨left, hleft⟩ := ihBraced oracle pc (tail.zahle 1) body b smallerBody hb
            obtain ⟨right, hright⟩ := ihArms oracle (pc + left.length + 1) tail rest cr smallerRest hr
            refine ⟨left ++ [tail.zahle 1] ++ right, ?_⟩
            simp only [armsRestProfil, hb, hr, hleft, hright,
              Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      | payload label binder ordinary body rest =>
        simp only [schaetzeArme] at computed
        cases hb : schaetzeBracedBlock oracle body with
        | none => simp only [hb, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
        | some b =>
          cases hr : schaetzeArme oracle rest with
          | none => simp only [hb, hr, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at computed
          | some cr =>
            have smallerBody : sizeOf body ≤ fuel := by
              have strict : sizeOf body < sizeOf (.payload label binder ordinary body rest) := by
                simp only [VariantArms.payload.sizeOf_spec, sizeOf_default]
                omega
              omega
            have smallerRest : sizeOf rest ≤ fuel := by
              have strict : sizeOf rest < sizeOf (.payload label binder ordinary body rest) := by
                simp only [VariantArms.payload.sizeOf_spec, sizeOf_default]
                omega
              omega
            obtain ⟨left, hleft⟩ := ihBraced oracle pc (tail.zahle 2) body b smallerBody hb
            obtain ⟨right, hright⟩ := ihArms oracle (pc + left.length + 2) tail rest cr smallerRest hr
            refine ⟨left ++ [tail.zahle 2, tail.zahle 1] ++ right, ?_⟩
            simp only [armsRestProfil, hb, hr, hleft, hright,
              Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      | wildcard body nonempty shape =>
        have smaller : sizeOf body ≤ fuel := by
          have strict : sizeOf body < sizeOf (.wildcard body nonempty shape) := by
            simp only [VariantArms.wildcard.sizeOf_spec, sizeOf_default]
            omega
          omega
        exact ihBraced oracle pc tail body cost smaller computed

private lemma bracedRestProfil_erfolg {oracle : Identifier → Nat → Option Nat}
    {pc : Nat} {tail : KostenRestZeile} (body : BracedBlock result before) {cost : Nat}
    (computed : schaetzeBracedBlock oracle body = some cost) :
    ∃ rows, bracedRestProfil oracle pc tail body = some rows := by
  exact (profileErfolg (sizeOf body)).2.2.1 oracle pc tail body cost (Nat.le_refl _) computed

end Gabbro.Core.Beobachtung
