/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/Sprung/RufSupplyKosten/Bau2.lean
  Subject:   The structural induction that carries the estimator cost through
             statements, blocks, braced blocks and variant arms.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufSupplyKosten.Bau

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem keinRuf_schritt (b : Befehl) (no : kostenTaktart b ≠ .ruf) :
    KeinRufbefehl [b] := keinRuf_einzel b no

mutual

theorem stmtRestProfil_rufSupplyKosten (oracle : Identifier → Nat → Option Nat)
    (bound : oracleGut oracle) (pc : Nat) (tail : KostenRestZeile)
    (tree : Stmt result before after) {rows : KostenRestProfil}
    (profile : stmtRestProfil oracle pc tail tree = some rows)
    (rest : KostenRestProfil) :
    RufSupplyKostenPlain (stmt tree).code rows (tail :: rest) oracle :=
  match tree with
  | .whileBounded condition boundExpr staticBound nonnegative overflow body => by
      simp only [stmtRestProfil] at profile
      obtain ⟨bodyCost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨bodyRows, bodyProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let init := (expr 0 boundExpr).code.length + 1
      let cond := (expr 0 condition).code.length
      let passes := boundSchranke boundExpr
      let layout := schleifenRestZeilen tail (pc + init + cond) init cond bodyCost 0 passes
      let jump := cond + (bracedBlock body).code.length + 1
      let headCode := (expr 0 boundExpr).code ++ [.setzePasszahl 0 (cond + 1)] ++
        (expr 0 condition).code ++ [whileInstruction condition (bracedBlock body) overflow]
      have headClean : KeinRufbefehl headCode := by
        simp only [headCode]
        repeat' first
          | apply KeinRufbefehl.append
          | exact expr_keinRuf _ _
          | exact keinRuf_einzel _ (by intro art; simp only [kostenTaktart] at art; cases art)
      let suffix1 := layout.2 :: tail :: rest
      have headLen : layout.1.length = init + cond + 1 :=
        schleifenRestZeilen_kopf_laenge _ _ _ _ _ _ _
      have headCodeLen : headCode.length = layout.1.length := by
        rw [headLen]
        simp only [headCode, List.length_append, List.length_singleton, init, cond]
      have headSupply : RufSupplyKostenPlain headCode layout.1 (bodyRows ++ suffix1) oracle :=
        RufSupplyKostenPlain.of_keinRuf headCodeLen.symm headClean
      have bodySupply : RufSupplyKostenPlain (bracedBlock body).code bodyRows suffix1 oracle :=
        bracedRestProfil_rufSupplyKosten oracle bound (pc + layout.1.length) layout.2 body bodyProfile
          (tail :: rest)
      have backSupply : RufSupplyKostenPlain [.zurueckSprung jump] [layout.2] (tail :: rest) oracle :=
        RufSupplyKostenPlain.of_keinRuf rfl (keinRuf_schritt _ (by
          intro art; simp only [kostenTaktart] at art; cases art))
      have total := RufSupplyKostenPlain.append
        (RufSupplyKostenPlain.append headSupply bodySupply) backSupply
      have codeEq : (stmt (Stmt.whileBounded condition boundExpr staticBound nonnegative overflow body)).code =
          headCode ++ (bracedBlock body).code ++ [.zurueckSprung jump] := by
        rfl
      rw [codeEq]
      simpa only [layout, schleifenRestZeilen, init, cond, passes, List.append_assoc, List.singleton_append,
        KostenRestZeile.vor, List.range_zero, List.map_nil, List.append_nil] using total

  | .forRange name ordinary lower upper staticBounds overflow body => by
      rename_i low lowHi high highLo
      simp only [stmtRestProfil] at profile
      obtain ⟨bodyCost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨bodyRows, bodyProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let init := (expr 0 lower).code.length + (expr 1 upper).code.length + 1
      let passes := forSchranke lower upper
      let layout := schleifenRestZeilen tail (pc + init) init 0 bodyCost 1 passes
      let jump := (bracedBlock body).code.length + 1
      let index := (rangeBinding name low highLo).type
      let setupCode := (expr 0 lower).code ++ (expr 1 upper).code ++
        [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
          (BracedBlock.rangeUses name body).1
            ((BracedBlock.rangeUses name body).2 && overflow.isNone)]
      let branchCode := [forInstruction (bracedBlock body) overflow]
      let headCode := setupCode ++ branchCode
      have headClean : KeinRufbefehl headCode := by
        simp only [headCode, setupCode, branchCode]
        repeat' first
          | apply KeinRufbefehl.append
          | exact expr_keinRuf _ _
          | exact keinRuf_einzel _ (by intro art; simp only [kostenTaktart] at art; cases art)
      let suffix1 := layout.2 :: tail.zahle 1 :: tail :: rest
      have headLen : layout.1.length = init + 1 :=
        schleifenRestZeilen_kopf_laenge _ _ _ _ _ _ _
      have headCodeLen : headCode.length = layout.1.length := by
        rw [headLen]
        simp only [headCode, setupCode, branchCode, List.length_append, List.length_singleton, init]
      have headSupply : RufSupplyKostenPlain headCode layout.1 (bodyRows ++ suffix1) oracle :=
        RufSupplyKostenPlain.of_keinRuf headCodeLen.symm headClean
      have bodySupply : RufSupplyKostenPlain (bracedBlock body).code bodyRows suffix1 oracle :=
        bracedRestProfil_rufSupplyKosten oracle bound (pc + layout.1.length) layout.2 body bodyProfile
          (tail.zahle 1 :: tail :: rest)
      have backSupply : RufSupplyKostenPlain [.forNaechster jump index] [layout.2]
          (tail.zahle 1 :: tail :: rest) oracle :=
        RufSupplyKostenPlain.of_keinRuf rfl (keinRuf_schritt _ (by
          intro art; simp only [kostenTaktart] at art; cases art))
      have endSupply : RufSupplyKostenPlain [.blockEnde 1] [tail.zahle 1] (tail :: rest) oracle :=
        RufSupplyKostenPlain.of_keinRuf rfl (keinRuf_schritt _ (by
          intro art; simp only [kostenTaktart] at art; cases art))
      have total := RufSupplyKostenPlain.append
        (RufSupplyKostenPlain.append (RufSupplyKostenPlain.append headSupply bodySupply) backSupply) endSupply
      have codeEq : (stmt (Stmt.forRange name ordinary lower upper staticBounds overflow body)).code =
          headCode ++ (bracedBlock body).code ++ [.forNaechster jump index] ++ [.blockEnde 1] := by
        simp only [stmt, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          headCode, setupCode, branchCode, jump, index, List.append_assoc]
      rw [codeEq]
      simpa only [layout, schleifenRestZeilen, passes, init, List.append_assoc, List.singleton_append,
        KostenRestZeile.vor, List.range_zero, List.map_nil, List.append_nil, Nat.add_zero] using total

  | .ite condition yes no => by
      simp only [stmtRestProfil] at profile
      obtain ⟨noCost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨yesRows, yesProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨noRows, noProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨yesCost, _, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let head := (expr 0 condition).code.length + 1
      let headCode := (expr 0 condition).code ++ [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]
      let headRows := (tail.zahle (yesCost + 1 + noCost)).vor head
      have headClean : KeinRufbefehl headCode := by
        simp only [headCode]
        repeat' first
          | apply KeinRufbefehl.append
          | exact expr_keinRuf _ _
          | exact keinRuf_einzel _ (by intro art; simp only [kostenTaktart] at art; cases art)
      let suffix2 := noRows ++ tail :: rest
      let suffix1 := tail.zahle 1 :: suffix2
      have headSupply : RufSupplyKostenPlain headCode headRows (yesRows ++ suffix1) oracle :=
        RufSupplyKostenPlain.of_keinRuf (by simp only [headRows, headCode, KostenRestZeile.vor_laenge,
          List.length_append, List.length_singleton, head]) headClean
      have yesSupply : RufSupplyKostenPlain (bracedBlock yes).code yesRows suffix1 oracle :=
        bracedRestProfil_rufSupplyKosten oracle bound (pc + head) (tail.zahle 1) yes yesProfile
          (noRows ++ tail :: rest)
      have midSupply : RufSupplyKostenPlain [.springe ((bracedBlock no).code.length + 1)] [tail.zahle 1]
          suffix2 oracle :=
        RufSupplyKostenPlain.of_keinRuf rfl (keinRuf_schritt _ (by
          intro art; simp only [kostenTaktart] at art; cases art))
      have noSupply : RufSupplyKostenPlain (bracedBlock no).code noRows (tail :: rest) oracle :=
        bracedRestProfil_rufSupplyKosten oracle bound
          (pc + head + yesRows.length + 1) tail no noProfile rest
      have total := RufSupplyKostenPlain.append
        (RufSupplyKostenPlain.append (RufSupplyKostenPlain.append headSupply yesSupply) midSupply) noSupply
      have codeEq : (stmt (Stmt.ite condition yes no)).code =
          headCode ++ (bracedBlock yes).code ++
            [.springe ((bracedBlock no).code.length + 1)] ++ (bracedBlock no).code := by
        rfl
      rw [codeEq]
      simpa only [headCode, headRows, List.append_assoc] using total

  | .variantMatch value arms => by
      rename_i name labels payloads
      simp only [stmtRestProfil] at profile
      obtain ⟨armsCost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨armRows, armProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let head := (expr 0 value).code.length + 1
      let headCode := (expr 0 value).code ++
        [.waehleVariante 0 name labels payloads (variantArms arms).branches]
      let headRows := (tail.zahle armsCost).vor head
      have headClean : KeinRufbefehl headCode := by
        simp only [headCode]
        repeat' first
          | apply KeinRufbefehl.append
          | exact expr_keinRuf _ _
          | exact keinRuf_einzel _ (by intro art; simp only [kostenTaktart] at art; cases art)
      have headSupply : RufSupplyKostenPlain headCode headRows (armRows ++ tail :: rest) oracle :=
        RufSupplyKostenPlain.of_keinRuf (by simp only [headRows, headCode, KostenRestZeile.vor_laenge,
          List.length_append, List.length_singleton, head]) headClean
      have armsSupply : RufSupplyKostenPlain (variantArms arms).body.code armRows (tail :: rest) oracle :=
        armsRestProfil_rufSupplyKosten oracle bound (pc + head) tail arms armProfile rest
      have total := RufSupplyKostenPlain.append headSupply armsSupply
      have codeEq : (stmt (Stmt.variantMatch value arms)).code =
          headCode ++ (variantArms arms).body.code := by
        rfl
      rw [codeEq]
      simpa only [headCode, headRows, List.append_assoc] using total

  | .directCall call => by
      have prof := profile
      simp only [stmtRestProfil] at prof
      obtain ⟨cost, hcost, _⟩ := Option.bind_eq_some_iff.mp prof
      exact stmtRestProfil_directCall_supplyKosten oracle bound result pc tail call profile
        (cost := cost) hcost (rest := rest)

  | .bindDirect name ordinary written valid call => by
      have prof := profile
      simp only [stmtRestProfil] at prof
      obtain ⟨cost, hcost, _⟩ := Option.bind_eq_some_iff.mp prof
      exact stmtRestProfil_bindDirect_supplyKosten oracle bound result pc tail name ordinary
        written valid call profile (cost := cost) hcost (rest := rest)

  | .forever label body => by
      simp only [stmtRestProfil, schaetzeStmt] at profile
      cases profile

  | .letValue .. | .assignVar .. | .ret .. | .retVoid .. | .letMutable .. |
    .tupleBind .. | .assignField .. | .letMutableValue .. | .letOption .. |
    .retOption .. | .letRegion .. | .access .. | .emit .. | .release .. |
    .narrowElse .. => by
      exact stmtRufSupplyKosten_leaf oracle pc tail profile (by simp only [IstRufBlattStmt]) rest

theorem blockRestProfil_rufSupplyKosten (oracle : Identifier → Nat → Option Nat)
    (bound : oracleGut oracle) (pc : Nat) (tail : KostenRestZeile)
    (tree : Block result before after) {rows : KostenRestProfil}
    (profile : blockRestProfil oracle pc tail tree = some rows)
    (rest : KostenRestProfil) :
    RufSupplyKostenPlain (block tree).code rows (tail :: rest) oracle :=
  match tree with
  | .done => by
      cases profile
      exact RufSupplyKostenPlain.nil (tail :: rest) oracle
  | .step first .done => by
      simp only [blockRestProfil] at profile
      obtain ⟨cost, estimatedRest, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      simp only [schaetzeBlock] at estimatedRest
      cases estimatedRest
      cases rightProfile
      have left' : stmtRestProfil oracle pc tail first = some left := by
        simpa only [KostenRestZeile.zahle, Nat.zero_add] using leftProfile
      have leftS := stmtRestProfil_rufSupplyKosten oracle bound pc tail first left' rest
      have rightS : RufSupplyKostenPlain [] [] (tail :: rest) oracle :=
        RufSupplyKostenPlain.nil (tail :: rest) oracle
      simpa only [block, Fragment.anhaengen, Fragment.leer, List.append_nil] using
        (RufSupplyKostenPlain.append leftS rightS)
  | .step first (Block.step next more) => by
      simp only [blockRestProfil] at profile
      obtain ⟨cost, estimatedRest, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      have estimate := blockRestProfil_ersteZeile oracle bound (pc + left.length) tail
        (Block.step next more) rightProfile estimatedRest
      have rightLen : right.length = (block (Block.step next more)).code.length :=
        blockRestProfil_laenge oracle (pc + left.length) tail _ rightProfile
      have rightPos : 0 < right.length := by
        rw [rightLen]
        simp only [block, Fragment.anhaengen, List.length_append]
        have hp := stmtRufSupply_code_pos next
        omega
      cases right with
      | nil => simp only [List.length_nil] at rightPos; omega
      | cons head tailRows =>
          simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at estimate
          have headEq : head = tail.zahle cost := estimate
          subst head
          have leftS := stmtRestProfil_rufSupplyKosten oracle bound pc (tail.zahle cost) first leftProfile
            (tailRows ++ tail :: rest)
          have rightS := blockRestProfil_rufSupplyKosten oracle bound (pc + left.length) tail
            (Block.step next more) rightProfile rest
          have total := RufSupplyKostenPlain.append leftS rightS
          simpa only [block, Fragment.anhaengen, List.append_assoc] using total

theorem bracedRestProfil_rufSupplyKosten (oracle : Identifier → Nat → Option Nat)
    (bound : oracleGut oracle) (pc : Nat) (tail : KostenRestZeile)
    (tree : BracedBlock result before) {rows : KostenRestProfil}
    (profile : bracedRestProfil oracle pc tail tree = some rows)
    (rest : KostenRestProfil) :
    RufSupplyKostenPlain (bracedBlock tree).code rows (tail :: rest) oracle :=
  match tree with
  | .braces body => by
      rename_i after
      simp only [bracedRestProfil] at profile
      obtain ⟨inner, innerProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      have innerS := blockRestProfil_rufSupplyKosten oracle bound pc (tail.zahle 1) body innerProfile
        (tail :: rest)
      have endSupply : RufSupplyKostenPlain [.blockEnde (after.length - before.length)] [tail.zahle 1]
          (tail :: rest) oracle :=
        RufSupplyKostenPlain.of_keinRuf rfl (keinRuf_schritt _ (by
          intro art; simp only [kostenTaktart] at art; cases art))
      have total := RufSupplyKostenPlain.append innerS endSupply
      simpa only [bracedBlock, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
        List.append_assoc] using total

theorem armsRestProfil_rufSupplyKosten (oracle : Identifier → Nat → Option Nat)
    (bound : oracleGut oracle) (pc : Nat) (tail : KostenRestZeile)
    (tree : VariantArms result scope allowed labels payloads) {rows : KostenRestProfil}
    (profile : armsRestProfil oracle pc tail tree = some rows)
    (rest : KostenRestProfil) :
    RufSupplyKostenPlain (variantArms tree).body.code rows (tail :: rest) oracle :=
  match tree with
  | .done => by
      cases profile
      exact RufSupplyKostenPlain.nil (tail :: rest) oracle
  | .nullary label caseName body more => by
      simp only [armsRestProfil] at profile
      obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let suffix1 := right ++ tail :: rest
      have leftS := bracedRestProfil_rufSupplyKosten oracle bound pc (tail.zahle 1) body leftProfile suffix1
      have midSupply : RufSupplyKostenPlain [.springe ((variantArms more).body.code.length + 1)]
          [tail.zahle 1] suffix1 oracle :=
        RufSupplyKostenPlain.of_keinRuf rfl (keinRuf_schritt _ (by
          intro art; simp only [kostenTaktart] at art; cases art))
      have rightS := armsRestProfil_rufSupplyKosten oracle bound (pc + left.length + 1) tail more
        rightProfile rest
      have total := RufSupplyKostenPlain.append (RufSupplyKostenPlain.append leftS midSupply) rightS
      have leftLen : left.length = (bracedBlock body).code.length :=
        bracedRestProfil_laenge oracle pc (tail.zahle 1) body leftProfile
      simpa only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel, leftLen,
        List.append_assoc] using total
  | .payload label binder ordinary body more => by
      simp only [armsRestProfil] at profile
      obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let suffix3 := right ++ tail :: rest
      let suffix2 := tail.zahle 1 :: suffix3
      let suffix1 := tail.zahle 2 :: suffix2
      have leftS := bracedRestProfil_rufSupplyKosten oracle bound pc (tail.zahle 2) body leftProfile suffix2
      have mid1 : RufSupplyKostenPlain [.blockEnde 1] [tail.zahle 2] suffix2 oracle :=
        RufSupplyKostenPlain.of_keinRuf rfl (keinRuf_schritt _ (by
          intro art; simp only [kostenTaktart] at art; cases art))
      have mid2 : RufSupplyKostenPlain [.springe ((variantArms more).body.code.length + 1)]
          [tail.zahle 1] suffix3 oracle :=
        RufSupplyKostenPlain.of_keinRuf rfl (keinRuf_schritt _ (by
          intro art; simp only [kostenTaktart] at art; cases art))
      have rightS := armsRestProfil_rufSupplyKosten oracle bound (pc + left.length + 2) tail more
        rightProfile rest
      have total := RufSupplyKostenPlain.append
        (RufSupplyKostenPlain.append (RufSupplyKostenPlain.append leftS mid1) mid2) rightS
      have leftLen : left.length = (bracedBlock body).code.length :=
        bracedRestProfil_laenge oracle pc (tail.zahle 2) body leftProfile
      simpa only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code, leftLen, List.append_assoc, List.singleton_append] using total
  | .wildcard body _ _ => bracedRestProfil_rufSupplyKosten oracle bound pc tail body profile rest
termination_by structural tree
end

end Gabbro.Core.Beobachtung
