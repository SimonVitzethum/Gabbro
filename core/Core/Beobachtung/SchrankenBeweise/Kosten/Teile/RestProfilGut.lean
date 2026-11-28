module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestProfilBasis

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

theorem profilGutBundle {oracle : Identifier → Nat → Option Nat} (hgut : oracleGut oracle)
    {result : Option (Ty .value)} {before after : Scope}
    (s : Stmt result before after) :
    ∀ pc tail rows, stmtRestProfil oracle pc tail s = some rows →
      RestProfilGut (stmt s).code tail ((schaetzeStmt oracle s).getD 0) rows := by
  let mStmt : (before after : Scope) → Stmt result before after → Prop := fun before after s =>
    ∀ pc tail rows, stmtRestProfil oracle pc tail s = some rows →
      RestProfilGut (stmt s).code tail ((schaetzeStmt oracle s).getD 0) rows
  let mBlock : (before after : Scope) → Block result before after → Prop := fun before after blk =>
    ∀ pc tail rows, blockRestProfil oracle pc tail blk = some rows →
      RestProfilGut (block blk).code tail ((schaetzeBlock oracle blk).getD 0) rows
  let mBraced : (before : Scope) → BracedBlock result before → Prop := fun before body =>
    ∀ pc tail rows, bracedRestProfil oracle pc tail body = some rows →
      RestProfilGut (bracedBlock body).code tail ((schaetzeBracedBlock oracle body).getD 0) rows
  let mArms : (before : Scope) → (allowed : Bool) → (labels : List Identifier) →
      (payloads : List (Option (Ty .value))) → VariantArms result before allowed labels payloads → Prop :=
    fun before allowed labels payloads arms =>
    ∀ pc tail rows, armsRestProfil oracle pc tail arms = some rows →
      RestProfilGut (variantArms arms).body.code tail ((schaetzeArme oracle arms).getD 0) rows
  refine @Stmt.rec result mStmt mBlock mBraced mArms
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    before after s
  case refine_1 =>
    intros before after name ordinary value pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.letValue name ordinary value) with
    | none => cases hrows
    | some cost =>
      simp only [hsc, Option.getD_some] at ⊢
      have eqr : rows = (tail.zahle (fragmentKosten (stmt (Stmt.letValue name ordinary value)) - (stmt (Stmt.letValue name ordinary value)).code.length)).vor (stmt (Stmt.letValue name ordinary value)).code.length := by
        simpa only [schaetzeStmt] using (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have hle : (stmt (Stmt.letValue name ordinary value)).code.length ≤ cost := by
        have eq : cost = fragmentKosten (stmt (Stmt.letValue name ordinary value)) := by
          simp only [schaetzeStmt] at hsc
          exact (Option.some.inj hsc).symm
        rw [eq, fragmentKosten_laenge]

  case refine_2 =>
    intros before after lo hi valueLo valueHi ref visible writable value fits pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.assignVar ref visible writable value fits) with
    | none => cases hrows
    | some cost =>
      simp only [hsc, Option.getD_some] at ⊢
      have eqr : rows = (tail.zahle (fragmentKosten (stmt (Stmt.assignVar ref visible writable value fits)) - (stmt (Stmt.assignVar ref visible writable value fits)).code.length)).vor (stmt (Stmt.assignVar ref visible writable value fits)).code.length := by
        simpa only [schaetzeStmt] using (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have hle : (stmt (Stmt.assignVar ref visible writable value fits)).code.length ≤ cost := by
        have eq : cost = fragmentKosten (stmt (Stmt.assignVar ref visible writable value fits)) := by
          simp only [schaetzeStmt] at hsc
          exact (Option.some.inj hsc).symm
        rw [eq, fragmentKosten_laenge]

  case refine_3 =>
    intros before after expected type declared value fits pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.ret declared value fits) with
    | none => cases hrows
    | some cost =>
      simp only [hsc, Option.getD_some] at ⊢
      have eqr : rows = (tail.zahle (fragmentKosten (stmt (Stmt.ret declared value fits)) - (stmt (Stmt.ret declared value fits)).code.length)).vor (stmt (Stmt.ret declared value fits)).code.length := by
        simpa only [schaetzeStmt] using (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have hle : (stmt (Stmt.ret declared value fits)).code.length ≤ cost := by
        have eq : cost = fragmentKosten (stmt (Stmt.ret declared value fits)) := by
          simp only [schaetzeStmt] at hsc
          exact (Option.some.inj hsc).symm
        rw [eq, fragmentKosten_laenge]

  case refine_4 =>
    intros before after condition yes no pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.ite condition yes no) with
    | none => cases hrows
    | some cost =>
      simp only [hsc, Option.getD_some] at ⊢
      have eqr : rows = (tail.zahle (fragmentKosten (stmt (Stmt.ite condition yes no)) - (stmt (Stmt.ite condition yes no)).code.length)).vor (stmt (Stmt.ite condition yes no)).code.length := by
        simpa only [schaetzeStmt] using (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have hle : (stmt (Stmt.ite condition yes no)).code.length ≤ cost := by
        have eq : cost = fragmentKosten (stmt (Stmt.ite condition yes no)) := by
          simp only [schaetzeStmt] at hsc
          exact (Option.some.inj hsc).symm
        rw [eq, fragmentKosten_laenge]

  case refine_5 =>
    intros before after scope declared pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.retVoid declared) with
    | none => cases hrows
    | some cost =>
      simp only [hsc, Option.getD_some] at ⊢
      have eqr : rows = (tail.zahle (fragmentKosten (stmt (Stmt.retVoid declared)) - (stmt (Stmt.retVoid declared)).code.length)).vor (stmt (Stmt.retVoid declared)).code.length := by
        simpa only [schaetzeStmt] using (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have hle : (stmt (Stmt.retVoid declared)).code.length ≤ cost := by
        have eq : cost = fragmentKosten (stmt (Stmt.retVoid declared)) := by
          simp only [schaetzeStmt] at hsc
          exact (Option.some.inj hsc).symm
        rw [eq, fragmentKosten_laenge]

  case refine_6 =>
    intros before after type name ordinary written valid value fits pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.letMutable name ordinary written valid value fits) with
    | none => cases hrows
    | some cost =>
      simp only [hsc, Option.getD_some] at ⊢
      have eqr : rows = (tail.zahle (fragmentKosten (stmt (Stmt.letMutable name ordinary written valid value fits)) - (stmt (Stmt.letMutable name ordinary written valid value fits)).code.length)).vor (stmt (Stmt.letMutable name ordinary written valid value fits)).code.length := by
        simpa only [schaetzeStmt] using (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have hle : (stmt (Stmt.letMutable name ordinary written valid value fits)).code.length ≤ cost := by
        have eq : cost = fragmentKosten (stmt (Stmt.letMutable name ordinary written valid value fits)) := by
          simp only [schaetzeStmt] at hsc
          exact (Option.some.inj hsc).symm
        rw [eq, fragmentKosten_laenge]

  case refine_7 =>
    intros before after scope call pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.directCall call) with
    | none => cases hrows
    | some cost =>
      simp only [hsc, Option.getD_some] at ⊢
      have eqr : rows = (tail.zahle (fragmentKosten (stmt (Stmt.directCall call)) - (stmt (Stmt.directCall call)).code.length)).vor (stmt (Stmt.directCall call)).code.length := by
        simpa only [schaetzeStmt] using (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have hle : (stmt (Stmt.directCall call)).code.length ≤ cost := by
        cases hcall : oracle call.name (fragmentKosten (callCode call none)) with
        | none => simp only [schaetzeStmt, hcall] at hsc
        | some v =>
          have hv : v = cost := by
            simp only [schaetzeStmt, hcall] at hsc
            exact Option.some.inj hsc
          subst cost
          have := hgut call.name _ v hcall
          simpa only [stmt, Fragment.mitScope, fragmentKosten_laenge] using this

  case refine_8 =>
    intros before after scope name ordinary written valid call pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.bindDirect name ordinary written valid call) with
    | none => cases hrows
    | some cost =>
      simp only [hsc, Option.getD_some] at ⊢
      have eqr : rows = (tail.zahle (fragmentKosten (stmt (Stmt.bindDirect name ordinary written valid call)) - (stmt (Stmt.bindDirect name ordinary written valid call)).code.length)).vor (stmt (Stmt.bindDirect name ordinary written valid call)).code.length := by
        simpa only [schaetzeStmt] using (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have hle : (stmt (Stmt.bindDirect name ordinary written valid call)).code.length ≤ cost := by
        cases hcall : oracle call.name (fragmentKosten (callCode call (some written.type))) with
        | none => simp only [schaetzeStmt, hcall] at hsc
        | some v =>
          have hv : v = cost := by
            simp only [schaetzeStmt, hcall] at hsc
            exact Option.some.inj hsc
          subst cost
          have := hgut call.name _ v hcall
          simpa only [stmt, Fragment.mitScope, fragmentKosten_laenge] using this

  case refine_9 =>
    intros before after lo hi condition bound static nonnegative overflow body pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.whileBounded condition bound static nonnegative overflow body) with
    | none => cases hrows
    | some cost =>
      simp only [hsc, Option.getD_some] at ⊢
      have eqr : rows = (tail.zahle (fragmentKosten (stmt (Stmt.whileBounded condition bound static nonnegative overflow body)) - (stmt (Stmt.whileBounded condition bound static nonnegative overflow body)).code.length)).vor (stmt (Stmt.whileBounded condition bound static nonnegative overflow body)).code.length := by
        simpa only [schaetzeStmt] using (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have hle : (stmt (Stmt.whileBounded condition bound static nonnegative overflow body)).code.length ≤ cost := by
        have eq : cost = fragmentKosten (stmt (Stmt.whileBounded condition bound static nonnegative overflow body)) := by
          simp only [schaetzeStmt] at hsc
          exact (Option.some.inj hsc).symm
        rw [eq, fragmentKosten_laenge]

  case refine_10 =>
    intros before after low lowHi highLo high name ordinary lo hi staticBounds overflow body pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.forRange name ordinary lo hi staticBounds overflow body) with
    | none => cases hrows
    | some cost =>
      simp only [hsc, Option.getD_some] at ⊢
      have eqr : rows = (tail.zahle (fragmentKosten (stmt (Stmt.forRange name ordinary lo hi staticBounds overflow body)) - (stmt (Stmt.forRange name ordinary lo hi staticBounds overflow body)).code.length)).vor (stmt (Stmt.forRange name ordinary lo hi staticBounds overflow body)).code.length := by
        simpa only [schaetzeStmt] using (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have hle : (stmt (Stmt.forRange name ordinary lo hi staticBounds overflow body)).code.length ≤ cost := by
        have eq : cost = fragmentKosten (stmt (Stmt.forRange name ordinary lo hi staticBounds overflow body)) := by
          simp only [schaetzeStmt] at hsc
          exact (Option.some.inj hsc).symm
        rw [eq, fragmentKosten_laenge]

  case refine_11 =>
    intros before after first second types pattern annotation checked value pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.tupleBind pattern annotation checked value) with
    | none => cases hrows
    | some cost =>
      simp only [hsc, Option.getD_some] at ⊢
      have eqr : rows = (tail.zahle (fragmentKosten (stmt (Stmt.tupleBind pattern annotation checked value)) - (stmt (Stmt.tupleBind pattern annotation checked value)).code.length)).vor (stmt (Stmt.tupleBind pattern annotation checked value)).code.length := by
        simpa only [schaetzeStmt] using (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have hle : (stmt (Stmt.tupleBind pattern annotation checked value)).code.length ≤ cost := by
        have eq : cost = fragmentKosten (stmt (Stmt.tupleBind pattern annotation checked value)) := by
          simp only [schaetzeStmt] at hsc
          exact (Option.some.inj hsc).symm
        rw [eq, fragmentKosten_laenge]

  case refine_12 =>
    intros before after name labels types source ref visible writable field index written value fits pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.assignField ref visible writable field index written value fits) with
    | none => cases hrows
    | some cost =>
      simp only [hsc, Option.getD_some] at ⊢
      have eqr : rows = (tail.zahle (fragmentKosten (stmt (Stmt.assignField ref visible writable field index written value fits)) - (stmt (Stmt.assignField ref visible writable field index written value fits)).code.length)).vor (stmt (Stmt.assignField ref visible writable field index written value fits)).code.length := by
        simpa only [schaetzeStmt] using (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have hle : (stmt (Stmt.assignField ref visible writable field index written value fits)).code.length ≤ cost := by
        have eq : cost = fragmentKosten (stmt (Stmt.assignField ref visible writable field index written value fits)) := by
          simp only [schaetzeStmt] at hsc
          exact (Option.some.inj hsc).symm
        rw [eq, fragmentKosten_laenge]

  case refine_13 =>
    intros before after type name ordinary value pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.letMutableValue name ordinary value) with
    | none => cases hrows
    | some cost =>
      simp only [hsc, Option.getD_some] at ⊢
      have eqr : rows = (tail.zahle (fragmentKosten (stmt (Stmt.letMutableValue name ordinary value)) - (stmt (Stmt.letMutableValue name ordinary value)).code.length)).vor (stmt (Stmt.letMutableValue name ordinary value)).code.length := by
        simpa only [schaetzeStmt] using (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have hle : (stmt (Stmt.letMutableValue name ordinary value)).code.length ≤ cost := by
        have eq : cost = fragmentKosten (stmt (Stmt.letMutableValue name ordinary value)) := by
          simp only [schaetzeStmt] at hsc
          exact (Option.some.inj hsc).symm
        rw [eq, fragmentKosten_laenge]

  case refine_14 =>
    intros before after name labels payloads value arms pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.variantMatch value arms) with
    | none => cases hrows
    | some cost =>
      simp only [hsc, Option.getD_some] at ⊢
      have eqr : rows = (tail.zahle (fragmentKosten (stmt (Stmt.variantMatch value arms)) - (stmt (Stmt.variantMatch value arms)).code.length)).vor (stmt (Stmt.variantMatch value arms)).code.length := by
        simpa only [schaetzeStmt] using (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have hle : (stmt (Stmt.variantMatch value arms)).code.length ≤ cost := by
        have eq : cost = fragmentKosten (stmt (Stmt.variantMatch value arms)) := by
          simp only [schaetzeStmt] at hsc
          exact (Option.some.inj hsc).symm
        rw [eq, fragmentKosten_laenge]

  case refine_15 =>
    intros before after count mutable name ordinary carrier resolved value pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.letOption mutable name ordinary carrier resolved value) with
    | none => cases hrows
    | some cost =>
      simp only [hsc, Option.getD_some] at ⊢
      have eqr : rows = (tail.zahle (fragmentKosten (stmt (Stmt.letOption mutable name ordinary carrier resolved value)) - (stmt (Stmt.letOption mutable name ordinary carrier resolved value)).code.length)).vor (stmt (Stmt.letOption mutable name ordinary carrier resolved value)).code.length := by
        simpa only [schaetzeStmt] using (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have hle : (stmt (Stmt.letOption mutable name ordinary carrier resolved value)).code.length ≤ cost := by
        have eq : cost = fragmentKosten (stmt (Stmt.letOption mutable name ordinary carrier resolved value)) := by
          simp only [schaetzeStmt] at hsc
          exact (Option.some.inj hsc).symm
        rw [eq, fragmentKosten_laenge]

  case refine_16 =>
    intros before after count declared value pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.retOption declared value) with
    | none => cases hrows
    | some cost =>
      simp only [hsc, Option.getD_some] at ⊢
      have eqr : rows = (tail.zahle (fragmentKosten (stmt (Stmt.retOption declared value)) - (stmt (Stmt.retOption declared value)).code.length)).vor (stmt (Stmt.retOption declared value)).code.length := by
        simpa only [schaetzeStmt] using (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have hle : (stmt (Stmt.retOption declared value)).code.length ≤ cost := by
        have eq : cost = fragmentKosten (stmt (Stmt.retOption declared value)) := by
          simp only [schaetzeStmt] at hsc
          exact (Option.some.inj hsc).symm
        rw [eq, fragmentKosten_laenge]

  case refine_17 =>
    intros before after scope name ordinary region visible receiverOrdinary initializer pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.letRegion name ordinary region visible receiverOrdinary initializer) with
    | none => cases hrows
    | some cost =>
      simp only [hsc, Option.getD_some] at ⊢
      have eqr : rows = (tail.zahle (fragmentKosten (stmt (Stmt.letRegion name ordinary region visible receiverOrdinary initializer)) - (stmt (Stmt.letRegion name ordinary region visible receiverOrdinary initializer)).code.length)).vor (stmt (Stmt.letRegion name ordinary region visible receiverOrdinary initializer)).code.length := by
        simpa only [schaetzeStmt] using (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have hle : (stmt (Stmt.letRegion name ordinary region visible receiverOrdinary initializer)).code.length ≤ cost := by
        have eq : cost = fragmentKosten (stmt (Stmt.letRegion name ordinary region visible receiverOrdinary initializer)) := by
          simp only [schaetzeStmt] at hsc
          exact (Option.some.inj hsc).symm
        rw [eq, fragmentKosten_laenge]

  case refine_18 =>
    intros before after scope label body pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.forever label body) with
    | none => cases hrows
    | some cost =>
      simp only [hsc, Option.getD_some] at ⊢
      have eqr : rows = (tail.zahle (fragmentKosten (stmt (Stmt.forever label body)) - (stmt (Stmt.forever label body)).code.length)).vor (stmt (Stmt.forever label body)).code.length := by
        simpa only [schaetzeStmt] using (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have hle : (stmt (Stmt.forever label body)).code.length ≤ cost := by
        have eq : cost = fragmentKosten (stmt (Stmt.forever label body)) := by
          simp only [schaetzeStmt] at hsc
          exact (Option.some.inj hsc).symm
        rw [eq, fragmentKosten_laenge]

  case refine_19 =>
    intros before after after form pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.access form) with
    | none => cases hrows
    | some cost =>
      simp only [hsc, Option.getD_some] at ⊢
      have eqr : rows = (tail.zahle (fragmentKosten (stmt (Stmt.access form)) - (stmt (Stmt.access form)).code.length)).vor (stmt (Stmt.access form)).code.length := by
        simpa only [schaetzeStmt] using (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have hle : (stmt (Stmt.access form)).code.length ≤ cost := by
        have eq : cost = fragmentKosten (stmt (Stmt.access form)) := by
          simp only [schaetzeStmt] at hsc
          exact (Option.some.inj hsc).symm
        rw [eq, fragmentKosten_laenge]

  case refine_20 =>
    intros before after  pc tail rows hrows
    sorry
  case refine_21 =>
    intros before after first rest ihFirst ihRest pc tail rows hrows
    sorry
  case refine_22 =>
    intros before body ihBody pc tail rows hrows
    sorry
  case refine_23 =>
    intros before allowed labels payloads  pc tail rows hrows
    sorry
  case refine_24 =>
    intros before allowed labels payloads label caseName body rest ihBody ihRest pc tail rows hrows
    sorry
  case refine_25 =>
    intros before allowed labels payloads label binder ordinary body rest ihBody ihRest pc tail rows hrows
    sorry
  case refine_26 =>
    intros before allowed labels payloads body nonempty shape ihBody pc tail rows hrows
    sorry

end Gabbro.Core.Beobachtung