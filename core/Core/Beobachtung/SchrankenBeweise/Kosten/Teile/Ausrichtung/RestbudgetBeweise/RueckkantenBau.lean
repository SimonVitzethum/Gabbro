module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.RueckkantenLiftung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem keinBack_schleifenkopf (condition : Expr scope .bool) (body : Fragment)
    (handler : Identifier) : KeinBackbefehl [whileInstruction condition body handler] := by
  apply KeinBackbefehl.einzel
  intro d h
  simp only [whileInstruction, Rueckkantenbefehl, reduceCtorEq, false_or, exists_false] at h

mutual

theorem stmtRestProfil_supply (oracle : Identifier → Nat → Option Nat)
    (tree : Stmt result before after) (pc : Nat) (tail : KostenRestZeile)
    {rows : KostenRestProfil}
    (profile : stmtRestProfil oracle pc tail tree = some rows) :
    BackPairSupply (stmt tree).code rows :=
  match tree with
  | .whileBounded condition bound staticBound nonnegative overflow body => by
      simp only [stmtRestProfil] at profile
      obtain ⟨bodyCost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨bodyRows, bodyProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let init := (expr 0 bound).code.length + 1
      let cond := (expr 0 condition).code.length
      let passes := boundSchranke bound
      let layout := schleifenRestZeilen tail (pc + init + cond) init cond bodyCost 0 passes
      let jump := cond + (bracedBlock body).code.length + 1
      let pre := (expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++
        (expr 0 condition).code ++ [whileInstruction condition (bracedBlock body) overflow] ++
        (bracedBlock body).code
      have bodyLen : bodyRows.length = (bracedBlock body).code.length :=
        bracedRestProfil_laenge _ _ _ body bodyProfile
      have headLen : layout.1.length = init + cond + 1 :=
        schleifenRestZeilen_kopf_laenge _ _ _ _ _ _ _
      have preLen : pre.length = layout.1.length + bodyRows.length := by
        simp only [pre, List.length_append, List.length_singleton]
        rw [headLen, bodyLen]
      have codeEq :
          (stmt (Stmt.whileBounded condition bound staticBound nonnegative overflow body)).code =
            pre ++ [.zurueckSprung jump] := by
        rfl
      obtain ⟨next, targetLook, edgeLook, _⟩ :=
        schleifenRestZeilen_rueckkante tail (pc + init + cond) init cond bodyCost 0 passes bodyRows []
      simp only [List.append_nil] at targetLook edgeLook
      have targetIdx : layout.1.length + bodyRows.length - (cond + bodyRows.length + 1) = init := by omega
      rw [targetIdx] at targetLook
      let setup : KostenRestZeile := tail.zahle (cond + schleifenTestRest cond bodyCost 0 passes)
      let atTest : KostenRestZeile :=
        ⟨1 + 0 + tail.fest, (pc + init + cond, bodyCost + 1 + cond + 1) :: tail.paesse⟩
      have headSupply : BackPairSupply
          ((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++
            (expr 0 condition).code ++ [whileInstruction condition (bracedBlock body) overflow])
          layout.1 := by
        have s1 : BackPairSupply ((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)])
            (setup.vor init) :=
          BackPairSupply.of_keinBack (by simp only [KostenRestZeile.vor_laenge, List.length_append, List.length_singleton]; omega)
            (KeinBackbefehl.append (expr_keinBack 0 bound)
              (keinBack_singleton _ (by
                intro d h
                rcases h with h | ⟨_, h⟩
                all_goals cases h)))
        have s2 : BackPairSupply (expr 0 condition).code (atTest.vor cond) :=
          BackPairSupply.of_keinBack (by simp only [KostenRestZeile.vor_laenge, List.length_append, List.length_singleton]; omega)
            (expr_keinBack 0 condition)
        have s3 : BackPairSupply [whileInstruction condition (bracedBlock body) overflow] [atTest] :=
          BackPairSupply.of_keinBack rfl (keinBack_schleifenkopf condition (bracedBlock body) overflow)
        simpa only [layout, schleifenRestZeilen, setup, atTest, List.append_assoc] using
          (BackPairSupply.append (BackPairSupply.append s1 s2) s3)
      have bodySupply : BackPairSupply (bracedBlock body).code bodyRows :=
        bracedRestProfil_supply oracle body (pc + layout.1.length) layout.2 (rows := bodyRows) bodyProfile
      have preSupply : BackPairSupply pre (layout.1 ++ bodyRows) := by
        rw [show pre = ((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++
          (expr 0 condition).code ++ [whileInstruction condition (bracedBlock body) overflow]) ++
          (bracedBlock body).code by rfl]
        exact BackPairSupply.append headSupply bodySupply
      refine ⟨?_, ?_⟩
      · rw [codeEq]
        simp only [List.length_append, List.length_singleton]
        rw [preLen]
      · intro i d b lookup back moving
        have lookup' : (pre ++ [.zurueckSprung jump])[i]? = some b := by rwa [codeEq] at lookup
        by_cases atEnd : i = pre.length
        · subst i
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero] at lookup'
          have bEq : b = .zurueckSprung jump := Option.some.inj lookup'.symm
          subst b
          have dEq : d = jump := by
            have hw := Rueckkantenbefehl.weite back
            simp only [Befehl.rueckweite] at hw
            exact hw.symm
          subst d
          refine ⟨next, ?_, ?_, ?_⟩
          · rw [preLen]
            exact edgeLook
          · rw [preLen]
            omega
          · have idx : pre.length - jump = init := by rw [preLen]; omega
            rw [idx]
            simpa only [List.append_assoc] using targetLook
        · have iLess : i < pre.length := by
            have within := (List.getElem?_eq_some_iff.mp lookup').1
            simp only [List.length_append, List.length_singleton] at within
            omega
          obtain ⟨n, row, bound', target⟩ := preSupply.2 i d b
            ((List.getElem?_append_left iLess).symm.trans lookup') back moving
          refine ⟨n, ?_, bound', ?_⟩
          · rw [List.getElem?_append_left (by rw [preLen] at iLess; simpa only [List.length_append] using iLess)]
            exact row
          · rw [List.getElem?_append_left (by
                rw [preLen] at iLess
                exact Nat.lt_of_le_of_lt (Nat.sub_le i d) (by simpa only [List.length_append] using iLess))]
            exact target

  | .forRange name ordinary lower upper staticBounds overflow body => by
      rename_i low lowHi high highLo
      simp only [stmtRestProfil] at profile
      obtain ⟨bodyCost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨bodyRows, bodyProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let init := (expr 0 lower).code.length + (expr 1 upper).code.length + 1
      let layout := schleifenRestZeilen tail (pc + init) init 0 bodyCost 1 (forSchranke lower upper)
      let jump := (bracedBlock body).code.length + 1
      let index := (rangeBinding name low highLo).type
      let pre := (expr 0 lower).code ++ (expr 1 upper).code ++
        [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4) (BracedBlock.rangeUses name body).1
          ((BracedBlock.rangeUses name body).2 && overflow.isNone)] ++
        [forInstruction (bracedBlock body) overflow] ++ (bracedBlock body).code
      have bodyLen : bodyRows.length = (bracedBlock body).code.length :=
        bracedRestProfil_laenge _ _ _ body bodyProfile
      have headLen : layout.1.length = init + 1 :=
        schleifenRestZeilen_kopf_laenge _ _ _ _ _ _ _
      have preLen : pre.length = layout.1.length + bodyRows.length := by
        simp only [pre, List.length_append, List.length_singleton]
        rw [headLen, bodyLen]
      have codeEq :
          (stmt (Stmt.forRange name ordinary lower upper staticBounds overflow body)).code =
            pre ++ [.forNaechster jump index] ++ [.blockEnde 1] := by
        simp only [stmt, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          pre, jump, index]
      obtain ⟨next, targetLook, edgeLook, _⟩ :=
        schleifenRestZeilen_rueckkante tail (pc + init) init 0 bodyCost 1
          (forSchranke lower upper) bodyRows [tail.zahle 1]
      simp only [List.append_assoc, List.singleton_append] at targetLook edgeLook
      have targetIdx : layout.1.length + bodyRows.length - (0 + bodyRows.length + 1) = init := by omega
      rw [targetIdx] at targetLook
      let setup : KostenRestZeile := tail.zahle (0 + schleifenTestRest 0 bodyCost 1 (forSchranke lower upper))
      let atTest : KostenRestZeile :=
        ⟨1 + 1 + tail.fest, (pc + init, bodyCost + 1 + 0 + 1) :: tail.paesse⟩
      have headSupply : BackPairSupply
          ((expr 0 lower).code ++ (expr 1 upper).code ++
            [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4) (BracedBlock.rangeUses name body).1
              ((BracedBlock.rangeUses name body).2 && overflow.isNone)] ++
            [forInstruction (bracedBlock body) overflow]) layout.1 := by
        have sA : BackPairSupply
            ((expr 0 lower).code ++ (expr 1 upper).code ++
              [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4) (BracedBlock.rangeUses name body).1
                ((BracedBlock.rangeUses name body).2 && overflow.isNone)]) (setup.vor init) :=
          BackPairSupply.of_keinBack (by simp only [KostenRestZeile.vor_laenge, List.length_append, List.length_singleton]; omega)
            (KeinBackbefehl.append
              (KeinBackbefehl.append (expr_keinBack 0 lower) (expr_keinBack 1 upper))
              (keinBack_singleton _ (by
                intro d h
                rcases h with h | ⟨_, h⟩
                all_goals cases h)))
        have sB : BackPairSupply [forInstruction (bracedBlock body) overflow] [atTest] :=
          BackPairSupply.of_keinBack rfl (keinBack_singleton _ (by
            intro d h
            rcases h with h | ⟨_, h⟩
            all_goals cases h))
        have combined := BackPairSupply.append sA sB
        simpa only [layout, schleifenRestZeilen, setup, atTest, List.append_assoc,
          Nat.add_zero, List.append_nil, KostenRestZeile.vor, List.range_zero, List.map_nil] using combined
      have bodySupply : BackPairSupply (bracedBlock body).code bodyRows :=
        bracedRestProfil_supply oracle body (pc + layout.1.length) layout.2 (rows := bodyRows) bodyProfile
      have preSupply : BackPairSupply pre (layout.1 ++ bodyRows) := by
        rw [show pre = ((expr 0 lower).code ++ (expr 1 upper).code ++
          [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4) (BracedBlock.rangeUses name body).1
            ((BracedBlock.rangeUses name body).2 && overflow.isNone)] ++
          [forInstruction (bracedBlock body) overflow]) ++ (bracedBlock body).code by rfl]
        exact BackPairSupply.append headSupply bodySupply
      refine ⟨?_, ?_⟩
      · rw [codeEq]
        simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil, preLen, Nat.add_assoc]
        rfl
      · intro i d b lookup back moving
        have lookup' : (pre ++ [.forNaechster jump index] ++ [.blockEnde 1])[i]? = some b := by
          rwa [codeEq] at lookup
        by_cases atEnd : i = pre.length
        · subst i
          simp only [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero] at lookup'
          have bEq : b = .forNaechster jump index := Option.some.inj lookup'.symm
          subst b
          have dEq : d = jump := by
            have hw := Rueckkantenbefehl.weite back
            simp only [Befehl.rueckweite] at hw
            exact hw.symm
          subst d
          refine ⟨next, ?_, ?_, ?_⟩
          · rw [preLen]
            simpa only [List.append_assoc] using edgeLook
          · rw [preLen]
            omega
          · have idx : pre.length - jump = init := by rw [preLen]; omega
            rw [idx]
            simpa only [List.append_assoc] using targetLook
        · have iLess : i < pre.length := by
            have within := (List.getElem?_eq_some_iff.mp lookup').1
            simp only [List.length_append, List.length_singleton] at within
            by_cases after : i = pre.length + 1
            · subst i
              rw [codeEq] at lookup
              simp only [List.append_assoc, List.getElem?_append_right (by omega : pre.length + 1 ≤ (pre ++ [.forNaechster jump index]).length),
                Nat.sub_self, List.getElem?_cons_succ, List.getElem?_cons_zero] at lookup
              have : b = .blockEnde 1 := by
                have hb := lookup'
                rw [List.append_assoc] at hb
                have hbeq : some b = some (.blockEnde 1) := by
                  simpa only [List.getElem?_append_right (by omega : pre.length ≤ pre.length + 1),
                    Nat.sub_self, Nat.add_sub_cancel_left, List.singleton_append,
                    List.getElem?_cons_succ, List.getElem?_cons_zero] using hb.symm
                exact Option.some.inj hbeq
              subst b
              rcases back with h | ⟨_, h⟩ <;> cases h
            · omega
          have lookup'' : (pre ++ ([.forNaechster jump index] ++ [.blockEnde 1]))[i]? = some b := by
            simpa only [List.append_assoc] using lookup'
          obtain ⟨n, row, bound', target⟩ := preSupply.2 i d b
            ((List.getElem?_append_left iLess).symm.trans lookup'') back moving
          refine ⟨n, ?_, bound', ?_⟩
          · rw [List.getElem?_append_left (by rw [preLen] at iLess; simpa only [List.length_append] using iLess)]
            exact row
          · rw [List.getElem?_append_left (by
                rw [preLen] at iLess
                exact Nat.lt_of_le_of_lt (Nat.sub_le i d) (by simpa only [List.length_append] using iLess))]
            exact target

  | .ite condition yes no => by
      simp only [stmtRestProfil] at profile
      obtain ⟨noCost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨yesRows, yesProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨noRows, noProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨yesCost, _, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      have yesSupply : BackPairSupply (bracedBlock yes).code yesRows :=
        bracedRestProfil_supply oracle yes (pc + (expr 0 condition).code.length + 1)
          (tail.zahle 1) (rows := yesRows) yesProfile
      have noSupply : BackPairSupply (bracedBlock no).code noRows :=
        bracedRestProfil_supply oracle no
          (pc + (expr 0 condition).code.length + 1 + yesRows.length + 1) tail (rows := noRows) noProfile
      have headClean : KeinBackbefehl
          ((expr 0 condition).code ++ [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]) :=
        KeinBackbefehl.append (expr_keinBack 0 condition) (keinBack_singleton _ (by
          intro d h
          rcases h with h | ⟨_, h⟩
          all_goals cases h))
      have headSupply : BackPairSupply
          ((expr 0 condition).code ++ [.springeWenn 0 false ((bracedBlock yes).code.length + 2)])
          ((tail.zahle (yesCost + 1 + noCost)).vor ((expr 0 condition).code.length + 1)) :=
        BackPairSupply.of_keinBack (by simp only [KostenRestZeile.vor_laenge, List.length_append, List.length_singleton]) headClean
      have midClean : KeinBackbefehl [.springe ((bracedBlock no).code.length + 1)] :=
        keinBack_singleton _ (by
          intro d h
          rcases h with h | ⟨_, h⟩
          all_goals cases h)
      have midSupply : BackPairSupply [.springe ((bracedBlock no).code.length + 1)] [tail.zahle 1] :=
        BackPairSupply.of_keinBack rfl midClean
      have total := BackPairSupply.append
        (BackPairSupply.append (BackPairSupply.append headSupply yesSupply) midSupply) noSupply
      have codeEq : (stmt (Stmt.ite condition yes no)).code =
          ((expr 0 condition).code ++ [.springeWenn 0 false ((bracedBlock yes).code.length + 2)] ++
            (bracedBlock yes).code ++ [.springe ((bracedBlock no).code.length + 1)] ++
            (bracedBlock no).code) := by
        rfl
      rw [codeEq]
      simpa only [List.append_assoc] using total

  | .variantMatch value arms => by
      rename_i name labels payloads
      simp only [stmtRestProfil] at profile
      obtain ⟨armsCost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨armRows, armProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      have armsSupply : BackPairSupply (variantArms arms).body.code armRows :=
        armsRestProfil_supply oracle arms (pc + (expr 0 value).code.length + 1) tail (rows := armRows) armProfile
      have headClean : KeinBackbefehl ((expr 0 value).code ++
          [.waehleVariante 0 name labels payloads (variantArms arms).branches]) :=
        KeinBackbefehl.append (expr_keinBack 0 value) (keinBack_singleton _ (by
          intro d h
          rcases h with h | ⟨_, h⟩
          all_goals cases h))
      have headSupply : BackPairSupply ((expr 0 value).code ++
          [.waehleVariante 0 name labels payloads (variantArms arms).branches])
          ((tail.zahle armsCost).vor ((expr 0 value).code.length + 1)) :=
        BackPairSupply.of_keinBack (by simp only [KostenRestZeile.vor_laenge, List.length_append, List.length_singleton]) headClean
      have total := BackPairSupply.append headSupply armsSupply
      have codeEq : (stmt (Stmt.variantMatch value arms)).code =
          ((expr 0 value).code ++ [.waehleVariante 0 name labels payloads (variantArms arms).branches] ++
            (variantArms arms).body.code) := by
        rfl
      rw [codeEq]
      simpa only [List.append_assoc] using total

  | .letValue .. | .assignVar .. | .ret .. | .retVoid .. | .letMutable .. |
    .directCall .. | .bindDirect .. | .tupleBind .. | .assignField .. |
    .letMutableValue .. | .letOption .. | .retOption .. | .letRegion .. |
    .access .. | .emit .. | .release .. | .narrowElse .. => by
      apply stmtSupply_leaf oracle pc tail
      · exact profile
      · simp only [IstBlattStmt]

  | .forever label body => by
      simp only [stmtRestProfil, schaetzeStmt] at profile
      cases profile

theorem blockRestProfil_supply (oracle : Identifier → Nat → Option Nat)
    (tree : Block result before after) (pc : Nat) (tail : KostenRestZeile)
    {rows : KostenRestProfil}
    (profile : blockRestProfil oracle pc tail tree = some rows) :
    BackPairSupply (block tree).code rows :=
  match tree with
  | .done => by
      cases profile
      exact BackPairSupply.of_keinBack rfl KeinBackbefehl.nil
  | .step first rest => by
      simp only [blockRestProfil] at profile
      obtain ⟨cost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      have leftSupply := stmtRestProfil_supply oracle first pc (tail.zahle cost) leftProfile
      have rightSupply := blockRestProfil_supply oracle rest (pc + left.length) tail rightProfile
      have total := BackPairSupply.append leftSupply rightSupply
      simpa only [block, Fragment.anhaengen, List.append_assoc] using total

theorem bracedRestProfil_supply (oracle : Identifier → Nat → Option Nat)
    (tree : BracedBlock result before) (pc : Nat) (tail : KostenRestZeile)
    {rows : KostenRestProfil}
    (profile : bracedRestProfil oracle pc tail tree = some rows) :
    BackPairSupply (bracedBlock tree).code rows :=
  match tree with
  | .braces body => by
      rename_i after
      simp only [bracedRestProfil] at profile
      obtain ⟨inner, innerProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      have innerSupply := blockRestProfil_supply oracle body pc (tail.zahle 1) innerProfile
      have endSupply : BackPairSupply [.blockEnde (after.length - before.length)] [tail.zahle 1] :=
        BackPairSupply.of_keinBack rfl (keinBack_singleton _ (by
          intro d h
          rcases h with h | ⟨_, h⟩
          all_goals cases h))
      have total := BackPairSupply.append innerSupply endSupply
      simpa only [bracedBlock, Fragment.anhaengen, Fragment.mitScope_code,
        Fragment.einzel, List.append_assoc] using total

theorem armsRestProfil_supply (oracle : Identifier → Nat → Option Nat)
    (tree : VariantArms result scope allowed labels payloads) (pc : Nat) (tail : KostenRestZeile)
    {rows : KostenRestProfil}
    (profile : armsRestProfil oracle pc tail tree = some rows) :
    BackPairSupply (variantArms tree).body.code rows :=
  match tree with
  | .done => by
      cases profile
      exact BackPairSupply.of_keinBack rfl KeinBackbefehl.nil
  | .nullary label caseName body rest => by
      simp only [armsRestProfil] at profile
      obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      have leftSupply := bracedRestProfil_supply oracle body pc (tail.zahle 1) leftProfile
      have midSupply : BackPairSupply
          [.springe ((variantArms rest).body.code.length + 1)] [tail.zahle 1] :=
        BackPairSupply.of_keinBack rfl (keinBack_singleton _ (by
          intro d h
          rcases h with h | ⟨_, h⟩
          all_goals cases h))
      have rightSupply := armsRestProfil_supply oracle rest
        (pc + left.length + 1) tail rightProfile
      have total := BackPairSupply.append (BackPairSupply.append leftSupply midSupply) rightSupply
      simpa only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        show left.length = (bracedBlock body).code.length from leftSupply.1,
        List.append_assoc] using total
  | .payload label binder ordinary body rest => by
      simp only [armsRestProfil] at profile
      obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      have leftSupply := bracedRestProfil_supply oracle body pc (tail.zahle 2) leftProfile
      have midSupply1 : BackPairSupply [.blockEnde 1] [tail.zahle 2] :=
        BackPairSupply.of_keinBack rfl (keinBack_singleton _ (by
          intro d h
          rcases h with h | ⟨_, h⟩
          all_goals cases h))
      have midSupply2 : BackPairSupply
          [.springe ((variantArms rest).body.code.length + 1)] [tail.zahle 1] :=
        BackPairSupply.of_keinBack rfl (keinBack_singleton _ (by
          intro d h
          rcases h with h | ⟨_, h⟩
          all_goals cases h))
      have rightSupply := armsRestProfil_supply oracle rest
        (pc + left.length + 2) tail rightProfile
      have total := BackPairSupply.append
        (BackPairSupply.append (BackPairSupply.append leftSupply midSupply1) midSupply2) rightSupply
      simpa only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code,
        show left.length = (bracedBlock body).code.length from leftSupply.1,
        List.append_assoc, List.singleton_append] using total
  | .wildcard body _ _ => bracedRestProfil_supply oracle body pc tail profile
termination_by structural tree
end

end Gabbro.Core.Beobachtung
