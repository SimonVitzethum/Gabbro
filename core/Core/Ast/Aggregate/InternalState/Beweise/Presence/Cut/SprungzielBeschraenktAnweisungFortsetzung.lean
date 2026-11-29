/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/SprungzielBeschraenktAnweisungFortsetzung.lean
  Subject:   Statement, block, braced-block and arm jump targets stay inside
              their own code; back edges are valid. No definition, model or
              pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SprungzielBeschraenktAnweisung
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

private theorem szgArmsBranches {result scope allowed labels payloads}
    (tree : VariantArms result scope allowed labels payloads) :
    ∀ o ∈ (variantArms tree).branches.map Prod.fst, o ≤ (variantArms tree).body.code.length :=
  match tree with
  | .done => by
      simp only [variantArms, List.map_nil]
      intro o mem
      cases mem
  | .nullary _ _ body rest => by
      simp only [variantArms, MatchCode.prepend, List.map_cons, List.mem_cons, List.map_map,
        Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
      intro o mem
      rcases mem with rfl | mem
      · simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
      · rcases List.mem_map.mp mem with ⟨⟨o0, p0⟩, o0mem, hEq⟩
        have hle := szgArmsBranches rest o0 (List.mem_map.mpr ⟨⟨o0, p0⟩, o0mem, rfl⟩)
        simp only [Function.comp_apply, Prod.fst] at hEq
        rw [← hEq]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
  | .payload _ _ _ body rest => by
      simp only [variantArms, MatchCode.prepend, List.map_cons, List.mem_cons, List.map_map,
        Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
      intro o mem
      rcases mem with rfl | mem
      · simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
      · rcases List.mem_map.mp mem with ⟨⟨o0, p0⟩, o0mem, hEq⟩
        have hle := szgArmsBranches rest o0 (List.mem_map.mpr ⟨⟨o0, p0⟩, o0mem, rfl⟩)
        simp only [Function.comp_apply, Prod.fst] at hEq
        rw [← hEq]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
  | .wildcard body _ _ => by
      simp only [variantArms]
      intro o mem
      simp only [List.mem_map] at mem
      rcases mem with ⟨⟨o', p'⟩, o'mem, ho'⟩
      have ho : o' = 1 := congrArg Prod.fst (List.eq_of_mem_replicate o'mem)
      subst o
      subst o'
      cases body with
      | braces b =>
          simp only [bracedBlock, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
            List.length_append, List.length_singleton, Nat.add_zero]
          omega
termination_by structural tree

mutual

private theorem szgStmt {result before after} (tree : Stmt result before after) :
    schnittZieleBeschraenkt (stmt tree).code :=
  match tree with
  | .letValue _ _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact szgAppend (szgExpr 0 value)
        (szgOhneZiel (Befehl.binden _ 0) (by simp only [schnittSprungZiele, List.not_mem_nil]))
  | .assignVar _ _ _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact szgAppend (szgExpr 0 value)
        (szgOhneZiel (Befehl.zuweisen 0 _ _) (by simp only [schnittSprungZiele, List.not_mem_nil]))
  | .ret _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact szgAppend (szgExpr 0 value)
        (szgOhneZiel (Befehl.zurueck 0 _) (by simp only [schnittSprungZiele, List.not_mem_nil]))
  | .ite condition yes no => by
      dsimp only [stmt, Fragment.mitScope_code]
      let cond := (expr 0 condition).code
      let yesCode := (bracedBlock yes).code
      let noCode := (bracedBlock no).code
      have hcond := szgExpr 0 condition
      have hyes : schnittZieleBeschraenkt yesCode := by dsimp only [yesCode]; exact szgBraced yes
      have hno : schnittZieleBeschraenkt noCode := by dsimp only [noCode]; exact szgBraced no
      have hhead : schnittZieleBeschraenkt (cond ++ [Befehl.springeWenn 0 false (yesCode.length + 2)]) := by
        apply szgKontext hcond (by dsimp only [cond]; exact szgExprPositiv 0 condition) hyes
        · intro t ht
          simp only [schnittSprungZiele, List.mem_singleton] at ht
          subst t
          dsimp only [cond, yesCode, noCode]
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
          omega
        · simp only [schnittRueckDistanz]
      have hcondPos : 0 < (cond ++ [Befehl.springeWenn 0 false (yesCode.length + 2)]).length := by
        dsimp only [cond]
        have hp := szgExprPositiv 0 condition
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
      apply szgKontext hhead hcondPos hno
      · intro t ht
        simp only [schnittSprungZiele, List.mem_singleton] at ht
        subst t
        dsimp only [cond, yesCode, noCode]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
      · simp only [schnittRueckDistanz]
  | .retVoid _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.einzel]
      exact szgOhneZiel Befehl.rueckVoid (by simp only [schnittSprungZiele, List.not_mem_nil])
  | .letMutable _ _ written _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact szgAppend (szgExpr 0 value)
        (szgOhneZiel (Befehl.bindeWert 0 written.type false) (by simp only [schnittSprungZiele, List.not_mem_nil]))
  | .directCall call => by simpa only [stmt, Fragment.mitScope_code] using szgCall call none
  | .bindDirect _ _ written _ call => by
      simpa only [stmt, Fragment.mitScope_code] using szgCall call (some written.type)
  | .whileBounded condition bound _ _ handler body => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel, whileInstruction]
      let boundCode := (expr 0 bound).code
      let test := (expr 0 condition).code
      let bodyCode := (bracedBlock body).code
      let exit := bodyCode.length + 2
      let back := test.length + bodyCode.length + 1
      let mid := ((boundCode ++ [Befehl.setzePasszahl 0 (test.length + 1)]) ++ test) ++
        [Befehl.whileTest 0 exit handler]
      have hb := szgExpr 0 bound
      have hset : schnittZieleBeschraenkt [Befehl.setzePasszahl 0 (test.length + 1)] := by
        apply szgOhneZiel
        simp only [schnittSprungZiele, List.not_mem_nil]
      have ht := szgExpr 0 condition
      have hbody : schnittZieleBeschraenkt bodyCode := by dsimp only [bodyCode]; exact szgBraced body
      have hpre : schnittZieleBeschraenkt (boundCode ++ [Befehl.setzePasszahl 0 (test.length + 1)] ++ test) :=
        szgAppend (szgAppend hb hset) ht
      have hmid : schnittZieleBeschraenkt (mid ++ bodyCode) := by
        dsimp only [mid]
        apply szgKontext hpre (by dsimp only [boundCode, test]; have hp := szgExprPositiv 0 bound; simp only [
          List.length_append, List.length_cons, List.length_nil, Nat.add_zero]; omega) hbody
        · intro t htm
          simp only [schnittSprungZiele, List.mem_singleton] at htm
          subst t
          dsimp only [boundCode, test, bodyCode, exit]
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
          omega
        · simp only [schnittRueckDistanz]
      have hmidPos : 0 < (mid ++ bodyCode).length := by
        dsimp only [mid, boundCode, test]
        have hp := szgExprPositiv 0 bound
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
      have hz : ∀ t ∈ schnittSprungZiele (Befehl.zurueckSprung back) (mid ++ bodyCode).length,
          t ≤ ((mid ++ bodyCode) ++ [Befehl.zurueckSprung back] ++ ([] : List Befehl)).length := by
        intro t htm
        simp only [schnittSprungZiele, List.mem_singleton] at htm
        subst t
        dsimp only [mid, boundCode, test, bodyCode, back, exit]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
      have hb : schnittRueckDistanz (Befehl.zurueckSprung back) (mid ++ bodyCode).length := by
        dsimp only [back, mid, boundCode, test, bodyCode]
        simp only [schnittRueckDistanz]
        have hp := szgExprPositiv 0 bound
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
      simpa only [List.append_nil] using (szgKontext hmid hmidPos szgNil hz hb)
  | .forRange _ _ lo hi _ overflow body => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel, forInstruction]
      let bodyCode := (bracedBlock body).code
      let endpoints := (expr 0 lo).code ++ (expr 1 hi).code
      let back := bodyCode.length + 1
      let mid := ((endpoints ++ [Befehl.forAnfang 0 1 _ (bodyCode.length + 4) _ _]) ++
        [Befehl.forTest (bodyCode.length + 2) overflow]) ++ bodyCode
      have hend : schnittZieleBeschraenkt endpoints := by
        dsimp only [endpoints]
        exact szgAppend (szgExpr 0 lo) (szgExpr 1 hi)
      have hfa : schnittZieleBeschraenkt [Befehl.forAnfang 0 1 _ (bodyCode.length + 4) _ _] := by
        apply szgOhneZiel
        simp only [schnittSprungZiele, List.not_mem_nil]
      have hpre : schnittZieleBeschraenkt (endpoints ++ [Befehl.forAnfang 0 1 _ (bodyCode.length + 4) _ _]) :=
        szgAppend hend hfa
      have hbody : schnittZieleBeschraenkt bodyCode := by dsimp only [bodyCode]; exact szgBraced body
      have hmid : schnittZieleBeschraenkt (mid ++ [Befehl.forNaechster back _]) := by
        dsimp only [mid]
        apply szgKontext (szgAppend hpre [Befehl.forTest (bodyCode.length + 2) overflow]
          (by apply szgOhneZiel; simp only [schnittSprungZiele, List.not_mem_nil]))
          (by dsimp only [endpoints]; have hp := szgExprPositiv 0 lo; simp only [List.length_append,
            List.length_cons, List.length_nil, Nat.add_zero]; omega) hbody
        · intro t htm
          simp only [schnittSprungZiele, List.mem_singleton] at htm
          subst t
          dsimp only [endpoints, bodyCode]
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
          omega
        · simp only [schnittRueckDistanz]
      have hmidPos : 0 < (mid ++ [Befehl.forNaechster back _]).length := by
        dsimp only [mid, endpoints]
        have hp := szgExprPositiv 0 lo
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
      have hz : ∀ t ∈ schnittSprungZiele (Befehl.forNaechster back (rangeBinding name low high).type) mid.length,
          t ≤ (mid ++ [Befehl.forNaechster back (rangeBinding name low high).type] ++
            [Befehl.blockEnde 1]).length := by
        intro t htm
        simp only [schnittSprungZiele, List.mem_singleton] at htm
        subst t
        dsimp only [mid, endpoints, bodyCode, back]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
      have hb : schnittRueckDistanz (Befehl.forNaechster back (rangeBinding name low high).type) mid.length := by
        dsimp only [back, mid, endpoints, bodyCode]
        simp only [schnittRueckDistanz]
        have hp := szgExprPositiv 0 lo
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
      simpa only [List.append_nil] using (szgKontext hmid hmidPos
        (szgOhneZiel (Befehl.blockEnde 1) (by simp only [schnittSprungZiele, List.not_mem_nil])) hz hb)
  | .tupleBind _ _ _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact szgAppend (szgExpr 0 value)
        (szgOhneZiel (Befehl.bindeTupel 0 _ _) (by simp only [schnittSprungZiele, List.not_mem_nil]))
  | .assignField _ _ _ _ _ _ value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact szgAppend (szgExpr 0 value)
        (szgOhneZiel (Befehl.setzeRecordFeld 0 _ _ _ _ _) (by simp only [schnittSprungZiele, List.not_mem_nil]))
  | .letMutableValue _ _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact szgAppend (szgExpr 0 value)
        (szgOhneZiel (Befehl.bindeWert 0 _ false) (by simp only [schnittSprungZiele, List.not_mem_nil]))
  | .variantMatch (name := name) (labels := labels) (payloads := payloads) value arms => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      let valueCode := (expr 0 value).code
      let mc := variantArms arms
      have hv := szgExpr 0 value
      have hm : schnittZieleBeschraenkt mc.body.code := by simpa only [mc] using szgArms arms
      have hb := szgArmsBranches arms
      apply szgKontext hv (szgExprPositiv 0 value) hm
      · intro t ht
        simp only [schnittSprungZiele, List.mem_map] at ht
        rcases ht with ⟨⟨o0, p0⟩, o0mem, hEq⟩
        have hbmem : o0 ∈ mc.branches.map Prod.fst :=
          List.mem_map.mpr ⟨⟨o0, p0⟩, o0mem, rfl⟩
        have hle := hb o0 hbmem
        simp only [Function.comp_apply, Prod.fst] at hEq
        rw [← hEq]
        dsimp only [valueCode, mc]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
      · simp only [schnittRueckDistanz]
  | .letOption (count := count) _ _ _ _ _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact szgAppend (szgOption 0 value)
        (szgOhneZiel (Befehl.bindeWert 0 (indexOptionType count) false) (by simp only [schnittSprungZiele, List.not_mem_nil]))
  | .retOption (count := count) _ value => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact szgAppend (szgOption 0 value)
        (szgOhneZiel (Befehl.zurueck 0 (indexOptionType count)) (by simp only [schnittSprungZiele, List.not_mem_nil]))
  | .letRegion _ _ _ _ _ _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.einzel]
      exact szgOhneZiel (Befehl.bindeRegion _ _) (by simp only [schnittSprungZiele, List.not_mem_nil])
  | .forever _ body => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      let pass := (bracedBlock body).code
      have hp : schnittZieleBeschraenkt pass := by dsimp only [pass]; exact szgBraced body
      have hpPos : 0 < pass.length := by
        dsimp only [pass]
        cases body with
        | braces b =>
            simp only [bracedBlock, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
              List.length_append, List.length_singleton, Nat.add_zero]
            omega
      have hz : ∀ t ∈ schnittSprungZiele (Befehl.zurueckSprung pass.length) pass.length,
          t ≤ (pass ++ [Befehl.zurueckSprung pass.length] ++ ([] : List Befehl)).length := by
        intro t ht
        simp only [schnittSprungZiele, List.mem_singleton] at ht
        subst t
        dsimp only [pass]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        rw [Nat.sub_self]
        omega
      have hb : schnittRueckDistanz (Befehl.zurueckSprung pass.length) pass.length := by
        dsimp only [pass]
        simp only [schnittRueckDistanz]
        cases body with
        | braces b =>
            simp only [bracedBlock, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
              List.length_append, List.length_singleton, Nat.add_zero]
            omega
      simpa only [List.append_nil] using (szgKontext hp hpPos (szgNil) hz hb)
  | .access form => by simpa only [stmt, Fragment.mitScope_code] using szgAccess form
  | .emit channel value _ => by
      simp only [stmt, Fragment.mitScope_code, Fragment.einzel]
      exact szgOhneZiel (Befehl.emit channel value.index) (by simp only [schnittSprungZiele, List.not_mem_nil])
  | .release channel value _ projection _ => by
      simpa only [stmt, Fragment.mitScope_code] using szgRelease channel value.index value.binding.secret projection
  | .narrowElse source _ _ lower upper _ failure => by
      simpa only [stmt, Fragment.mitScope_code] using szgNarrow source lower upper failure

private theorem szgBlock {result before after} (tree : Block result before after) :
    schnittZieleBeschraenkt (block tree).code :=
  match tree with
  | .done => by simp only [block, Fragment.leer]; exact szgNil
  | .step first rest => by
      simpa only [block, Fragment.anhaengen] using szgAppend (szgStmt first) (szgBlock rest)

private theorem szgBraced {result before} (tree : BracedBlock result before) :
    schnittZieleBeschraenkt (bracedBlock tree).code :=
  match tree with
  | @BracedBlock.braces _ _ after body => by
      simp only [bracedBlock, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact szgAppend (szgBlock body)
        (szgOhneZiel (Befehl.blockEnde (after.length - before.length))
          (by simp only [schnittSprungZiele, List.not_mem_nil]))

private theorem szgArms {result scope allowed labels payloads}
    (tree : VariantArms result scope allowed labels payloads) :
    schnittZieleBeschraenkt (variantArms tree).body.code :=
  match tree with
  | .done => by simp only [variantArms, Fragment.leer]; exact szgNil
  | .nullary _ _ body rest => by
      simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code]
      have hb : schnittZieleBeschraenkt (bracedBlock body).code := szgBraced body
      have hbPos : 0 < (bracedBlock body).code.length := by
        cases body with
        | braces b =>
            simp only [bracedBlock, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
              List.length_append, List.length_singleton, Nat.add_zero]
            omega
      apply szgKontext hb hbPos (szgArms rest)
      · intro t ht
        simp only [schnittSprungZiele, List.mem_singleton] at ht
        subst t
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
      · simp only [schnittRueckDistanz]
  | .payload _ _ _ body rest => by
      simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code]
      let pre := (bracedBlock body).code ++ [Befehl.blockEnde 1]
      have hpre : schnittZieleBeschraenkt pre := by
        dsimp only [pre]
        exact szgAppend (szgBraced body)
          (szgOhneZiel (Befehl.blockEnde 1) (by simp only [schnittSprungZiele, List.not_mem_nil]))
      have hprePos : 0 < pre.length := by
        dsimp only [pre]
        cases body with
        | braces b =>
            simp only [bracedBlock, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
              List.length_append, List.length_singleton, Nat.add_zero]
            omega
      change schnittZieleBeschraenkt
        (pre ++ [Befehl.springe ((variantArms rest).body.code.length + 1)] ++
          (variantArms rest).body.code)
      apply szgKontext hpre hprePos (szgArms rest)
      · intro t ht
        simp only [schnittSprungZiele, List.mem_singleton] at ht
        subst t
        dsimp only [pre]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
      · simp only [schnittRueckDistanz]
  | .wildcard body _ _ => by
      simpa only [variantArms] using szgBraced body
termination_by structural tree
end

/-- Every static jump target of statement, block, braced-block or arm code stays
    inside that code and every back edge is valid. -/
theorem anweisungsZieleBeschraenkt :
    (∀ result before after (t : Stmt result before after),
      schnittZieleBeschraenkt (stmt t).code) ∧
    (∀ result before after (t : Block result before after),
      schnittZieleBeschraenkt (block t).code) ∧
    (∀ result before (t : BracedBlock result before),
      schnittZieleBeschraenkt (bracedBlock t).code) ∧
    (∀ result scope allowed labels payloads (t : VariantArms result scope allowed labels payloads),
      schnittZieleBeschraenkt (variantArms t).body.code) :=
  ⟨@szgStmt, @szgBlock, @szgBraced, @szgArms⟩

end Gabbro.Core.Ast.InternalState
