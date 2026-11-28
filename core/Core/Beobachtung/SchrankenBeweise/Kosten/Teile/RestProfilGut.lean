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
  let mStmt : (before after : Scope) →
      Stmt result before after → Prop := fun before after s =>
    ∀ pc tail rows, stmtRestProfil oracle pc tail s = some rows →
      RestProfilGut (stmt s).code tail ((schaetzeStmt oracle s).getD 0) rows
  let mBlock : (before after : Scope) →
      Block result before after → Prop := fun before after blk =>
    ∀ pc tail rows, blockRestProfil oracle pc tail blk = some rows →
      RestProfilGut (block blk).code tail ((schaetzeBlock oracle blk).getD 0) rows
  let mBraced : (before : Scope) →
      BracedBlock result before → Prop := fun before body =>
    ∀ pc tail rows, bracedRestProfil oracle pc tail body = some rows →
      RestProfilGut (bracedBlock body).code tail ((schaetzeBracedBlock oracle body).getD 0) rows
  let mArms : (before : Scope) → (allowed : Bool) →
      (labels : List Identifier) → (payloads : List (Option (Ty .value))) →
      VariantArms result before allowed labels payloads → Prop :=
    fun before allowed labels payloads arms =>
    ∀ pc tail rows, armsRestProfil oracle pc tail arms = some rows →
      RestProfilGut (variantArms arms).body.code tail ((schaetzeArme oracle arms).getD 0) rows
  refine @Stmt.rec result mStmt mBlock mBraced mArms
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    before after s
  case refine_1 =>
    intros before after name ordinary value pc tail rows hrows
    intro pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.letValue name ordinary value) with
    | none => simp only [hsc, Option.bind_none] at hrows
    | some cost =>
      simp only [hsc, Option.bind_some, Option.getD_some] at hrows ⊢
      have hr : rows = (tail.zahle (cost - (stmt (Stmt.letValue name ordinary value)).code.length)).vor (stmt (Stmt.letValue name ordinary value)).code.length :=
        (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have eq : cost = fragmentKosten (stmt (Stmt.letValue name ordinary value)) := by
        simp only [schaetzeStmt] at hsc
        exact (Option.some.inj hsc).symm
      rw [eq, fragmentKosten_laenge]
  case refine_2 =>
    intros before after ref visible writable value fits pc tail rows hrows
    intro pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.assignVar ref visible writable value fits) with
    | none => simp only [hsc, Option.bind_none] at hrows
    | some cost =>
      simp only [hsc, Option.bind_some, Option.getD_some] at hrows ⊢
      have hr : rows = (tail.zahle (cost - (stmt (Stmt.assignVar ref visible writable value fits)).code.length)).vor (stmt (Stmt.assignVar ref visible writable value fits)).code.length :=
        (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have eq : cost = fragmentKosten (stmt (Stmt.assignVar ref visible writable value fits)) := by
        simp only [schaetzeStmt] at hsc
        exact (Option.some.inj hsc).symm
      rw [eq, fragmentKosten_laenge]
  case refine_3 =>
    intros before after declared value fits pc tail rows hrows
    intro pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.ret declared value fits) with
    | none => simp only [hsc, Option.bind_none] at hrows
    | some cost =>
      simp only [hsc, Option.bind_some, Option.getD_some] at hrows ⊢
      have hr : rows = (tail.zahle (cost - (stmt (Stmt.ret declared value fits)).code.length)).vor (stmt (Stmt.ret declared value fits)).code.length :=
        (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have eq : cost = fragmentKosten (stmt (Stmt.ret declared value fits)) := by
        simp only [schaetzeStmt] at hsc
        exact (Option.some.inj hsc).symm
      rw [eq, fragmentKosten_laenge]
  case refine_4 =>
    intros before after condition yes no pc tail rows hrows
    intros
    sorry
  case refine_5 =>
    intros before after declared pc tail rows hrows
    intro pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.retVoid declared) with
    | none => simp only [hsc, Option.bind_none] at hrows
    | some cost =>
      simp only [hsc, Option.bind_some, Option.getD_some] at hrows ⊢
      have hr : rows = (tail.zahle (cost - (stmt (Stmt.retVoid declared)).code.length)).vor (stmt (Stmt.retVoid declared)).code.length :=
        (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have eq : cost = fragmentKosten (stmt (Stmt.retVoid declared)) := by
        simp only [schaetzeStmt] at hsc
        exact (Option.some.inj hsc).symm
      rw [eq, fragmentKosten_laenge]
  case refine_6 =>
    intros before after name ordinary written valid value fits pc tail rows hrows
    intro pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.letMutable name ordinary written valid value fits) with
    | none => simp only [hsc, Option.bind_none] at hrows
    | some cost =>
      simp only [hsc, Option.bind_some, Option.getD_some] at hrows ⊢
      have hr : rows = (tail.zahle (cost - (stmt (Stmt.letMutable name ordinary written valid value fits)).code.length)).vor (stmt (Stmt.letMutable name ordinary written valid value fits)).code.length :=
        (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have eq : cost = fragmentKosten (stmt (Stmt.letMutable name ordinary written valid value fits)) := by
        simp only [schaetzeStmt] at hsc
        exact (Option.some.inj hsc).symm
      rw [eq, fragmentKosten_laenge]
  case refine_7 =>
    intros before after call pc tail rows hrows
    intro pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.directCall call) with
    | none => simp only [hsc, Option.bind_none] at hrows
    | some cost =>
      simp only [hsc, Option.bind_some, Option.getD_some] at hrows ⊢
      have hr : rows = (tail.zahle (cost - (stmt (Stmt.directCall call)).code.length)).vor (stmt (Stmt.directCall call)).code.length :=
        (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      simp only [schaetzeStmt] at hsc
      cases hcall : oracle call.name (fragmentKosten (callCode call none)) with
      | none => cases hsc
      | some v =>
        have eq : v = cost := Option.some.inj hsc
        subst cost
        have hle := hgut call.name (fragmentKosten (callCode call none)) v hcall
        simpa only [stmt, Fragment.mitScope, fragmentKosten_laenge] using hle
  case refine_8 =>
    intros before after name ordinary written valid call pc tail rows hrows
    intro pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.bindDirect name ordinary written valid call) with
    | none => simp only [hsc, Option.bind_none] at hrows
    | some cost =>
      simp only [hsc, Option.bind_some, Option.getD_some] at hrows ⊢
      have hr : rows = (tail.zahle (cost - (stmt (Stmt.bindDirect name ordinary written valid call)).code.length)).vor (stmt (Stmt.bindDirect name ordinary written valid call)).code.length :=
        (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      simp only [schaetzeStmt] at hsc
      cases hcall : oracle call.name (fragmentKosten (callCode call (some written.type))) with
      | none => cases hsc
      | some v =>
        have eq : v = cost := Option.some.inj hsc
        subst cost
        have hle := hgut call.name (fragmentKosten (callCode call (some written.type))) v hcall
        simpa only [stmt, Fragment.mitScope, fragmentKosten_laenge] using hle
  case refine_9 =>
    intros before after condition bound static nonnegative overflow body pc tail rows hrows
    intros
    sorry
  case refine_10 =>
    intros before after name ordinary lo hi staticBounds overflow body pc tail rows hrows
    intros
    sorry
  case refine_11 =>
    intros before after pattern annotation checked value pc tail rows hrows
    intro pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.tupleBind pattern annotation checked value) with
    | none => simp only [hsc, Option.bind_none] at hrows
    | some cost =>
      simp only [hsc, Option.bind_some, Option.getD_some] at hrows ⊢
      have hr : rows = (tail.zahle (cost - (stmt (Stmt.tupleBind pattern annotation checked value)).code.length)).vor (stmt (Stmt.tupleBind pattern annotation checked value)).code.length :=
        (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have eq : cost = fragmentKosten (stmt (Stmt.tupleBind pattern annotation checked value)) := by
        simp only [schaetzeStmt] at hsc
        exact (Option.some.inj hsc).symm
      rw [eq, fragmentKosten_laenge]
  case refine_12 =>
    intros before after ref visible writable field index written value fits pc tail rows hrows
    intro pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.assignField ref visible writable field index written value fits) with
    | none => simp only [hsc, Option.bind_none] at hrows
    | some cost =>
      simp only [hsc, Option.bind_some, Option.getD_some] at hrows ⊢
      have hr : rows = (tail.zahle (cost - (stmt (Stmt.assignField ref visible writable field index written value fits)).code.length)).vor (stmt (Stmt.assignField ref visible writable field index written value fits)).code.length :=
        (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have eq : cost = fragmentKosten (stmt (Stmt.assignField ref visible writable field index written value fits)) := by
        simp only [schaetzeStmt] at hsc
        exact (Option.some.inj hsc).symm
      rw [eq, fragmentKosten_laenge]
  case refine_13 =>
    intros before after name ordinary value pc tail rows hrows
    intro pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.letMutableValue name ordinary value) with
    | none => simp only [hsc, Option.bind_none] at hrows
    | some cost =>
      simp only [hsc, Option.bind_some, Option.getD_some] at hrows ⊢
      have hr : rows = (tail.zahle (cost - (stmt (Stmt.letMutableValue name ordinary value)).code.length)).vor (stmt (Stmt.letMutableValue name ordinary value)).code.length :=
        (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have eq : cost = fragmentKosten (stmt (Stmt.letMutableValue name ordinary value)) := by
        simp only [schaetzeStmt] at hsc
        exact (Option.some.inj hsc).symm
      rw [eq, fragmentKosten_laenge]
  case refine_14 =>
    intros before after value arms pc tail rows hrows
    intros
    sorry
  case refine_15 =>
    intros before after mutable name ordinary carrier resolved value pc tail rows hrows
    intro pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.letOption mutable name ordinary carrier resolved value) with
    | none => simp only [hsc, Option.bind_none] at hrows
    | some cost =>
      simp only [hsc, Option.bind_some, Option.getD_some] at hrows ⊢
      have hr : rows = (tail.zahle (cost - (stmt (Stmt.letOption mutable name ordinary carrier resolved value)).code.length)).vor (stmt (Stmt.letOption mutable name ordinary carrier resolved value)).code.length :=
        (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have eq : cost = fragmentKosten (stmt (Stmt.letOption mutable name ordinary carrier resolved value)) := by
        simp only [schaetzeStmt] at hsc
        exact (Option.some.inj hsc).symm
      rw [eq, fragmentKosten_laenge]
  case refine_16 =>
    intros before after declared value pc tail rows hrows
    intro pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.retOption declared value) with
    | none => simp only [hsc, Option.bind_none] at hrows
    | some cost =>
      simp only [hsc, Option.bind_some, Option.getD_some] at hrows ⊢
      have hr : rows = (tail.zahle (cost - (stmt (Stmt.retOption declared value)).code.length)).vor (stmt (Stmt.retOption declared value)).code.length :=
        (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have eq : cost = fragmentKosten (stmt (Stmt.retOption declared value)) := by
        simp only [schaetzeStmt] at hsc
        exact (Option.some.inj hsc).symm
      rw [eq, fragmentKosten_laenge]
  case refine_17 =>
    intros before after name ordinary region visible receiverOrdinary initializer pc tail rows hrows
    intro pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.letRegion name ordinary region visible receiverOrdinary initializer) with
    | none => simp only [hsc, Option.bind_none] at hrows
    | some cost =>
      simp only [hsc, Option.bind_some, Option.getD_some] at hrows ⊢
      have hr : rows = (tail.zahle (cost - (stmt (Stmt.letRegion name ordinary region visible receiverOrdinary initializer)).code.length)).vor (stmt (Stmt.letRegion name ordinary region visible receiverOrdinary initializer)).code.length :=
        (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have eq : cost = fragmentKosten (stmt (Stmt.letRegion name ordinary region visible receiverOrdinary initializer)) := by
        simp only [schaetzeStmt] at hsc
        exact (Option.some.inj hsc).symm
      rw [eq, fragmentKosten_laenge]
  case refine_18 =>
    intros before after label body pc tail rows hrows
    intros
    sorry
  case refine_19 =>
    intros before after form pc tail rows hrows
    intro pc tail rows hrows
    cases hsc : schaetzeStmt oracle (Stmt.access form) with
    | none => simp only [hsc, Option.bind_none] at hrows
    | some cost =>
      simp only [hsc, Option.bind_some, Option.getD_some] at hrows ⊢
      have hr : rows = (tail.zahle (cost - (stmt (Stmt.access form)).code.length)).vor (stmt (Stmt.access form)).code.length :=
        (Option.some.inj hrows).symm
      subst rows
      apply vor_gut
      have eq : cost = fragmentKosten (stmt (Stmt.access form)) := by
        simp only [schaetzeStmt] at hsc
        exact (Option.some.inj hsc).symm
      rw [eq, fragmentKosten_laenge]
  case refine_20 =>
    intros before after pc tail rows hrows
    intros
    sorry
  case refine_21 =>
    intros before after first rest ihFirst ihRest pc tail rows hrows
    intros
    sorry
  case refine_22 =>
    intros before body ihBody pc tail rows hrows
    intros
    sorry
  case refine_23 =>
    intros before allowed labels payloads pc tail rows hrows
    intros
    sorry
  case refine_24 =>
    intros before allowed labels payloads label caseName body rest ihBody ihRest pc tail rows hrows
    intros
    sorry
  case refine_25 =>
    intros before allowed labels payloads label binder ordinary body rest ihBody ihRest pc tail rows hrows
    intros
    sorry
  case refine_26 =>
    intros before allowed labels payloads body nonempty shape ihBody pc tail rows hrows
    intros
    sorry

end Gabbro.Core.Beobachtung
