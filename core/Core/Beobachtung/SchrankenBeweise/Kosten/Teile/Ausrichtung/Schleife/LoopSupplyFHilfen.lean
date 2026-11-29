module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.LoopSupplyF
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.LoopSupply
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.SchleifenZeilen

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A call oracle built from a measured table charges the call site on top of
    the callee's own cost. -/
theorem tabelle_oracleGut (table : KostenTabelle) :
    oracleGut (fun callee site => (table.lookup callee).map (site + ·)) := by
  intro name site v lookup
  cases h : table.lookup name with
  | none =>
      simp only [h, Option.map_none] at lookup
      cases lookup
  | some cost =>
      simp only [h, Option.map_some] at lookup
      cases lookup
      exact Nat.le_add_right _ _

theorem keinLoop_singletonF (b : Befehl) (art : KostenTaktart)
    (h : kostenTaktart b = art) (noStart : art ≠ .schleifenStart)
    (noTest : art ≠ .schleifenTest) : KeinLoopbefehl [b] := by
  apply KeinLoopbefehl.einzel
  · intro ha; exact noStart (h.symm.trans ha)
  · intro ha; exact noTest (h.symm.trans ha)

private theorem keinLoop_callInstructionF (call : DirectCall scope) (bind : Option (Ty .value)) :
    KeinLoopbefehl [callInstruction call bind] := by
  apply KeinLoopbefehl.einzel <;> simp only [callInstruction, kostenTaktart] <;> decide

private theorem keinLoop_optionOperandF (slot : Nat) (value : OptionInitializer scope count) :
    KeinLoopbefehl (optionOperand slot value).code := by
  cases value with
  | absent => simpa only [optionOperand, Fragment.leer] using (KeinLoopbefehl.nil : KeinLoopbefehl [])
  | present value _ => simpa only [optionOperand] using expr_keinLoop value slot

private theorem keinLoop_optionInstructionF (slot : Nat) (value : OptionInitializer scope count) :
    KeinLoopbefehl [optionInstruction slot value] := by
  apply KeinLoopbefehl.einzel <;> simp only [optionInstruction, kostenTaktart] <;> decide

private theorem keinLoop_accessCodeF (form : Access before after) :
    KeinLoopbefehl (accessCode form).code := by
  cases form <;> simp only [accessCode, Fragment.anhaengen, Fragment.einzel]
  all_goals
    repeat' first
      | exact KeinLoopbefehl.nil
      | exact keinLoop_narrowTestListF _ _ _ _
      | exact keinLoop_narrowFailureF _
      | exact keinLoop_narrowCodeF _ _ _
      | exact keinLoop_callInstructionF _ _
      | exact keinLoop_optionOperandF _ _
      | exact keinLoop_optionInstructionF _ _
      | exact keinLoop_accessCodeF _
      | exact expr_keinLoop _ _
      | apply KeinLoopbefehl.append
      | exact keinLoop_singletonF _ _ rfl
          (by simp only [kostenTaktart]; decide) (by simp only [kostenTaktart]; decide)

private theorem keinLoop_of_taktartF {code : List Befehl}
    (noLoop : ∀ b ∈ code, kostenTaktart b ≠ .schleifenStart ∧
      kostenTaktart b ≠ .schleifenTest) : KeinLoopbefehl code := by
  intro i b lookup
  exact noLoop b (List.mem_of_getElem? lookup)

private theorem keinLoop_narrowFailureF (failure : NarrowFailure result scope) :
    KeinLoopbefehl (narrowFailureCode failure).code := by
  cases failure with
  | void _ => exact keinLoop_singletonF _ _ rfl (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide) (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide)
  | value _ payload _ =>
      exact KeinLoopbefehl.append (expr_keinLoop payload 0)
        (keinLoop_singletonF _ _ rfl (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide) (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide))

private theorem keinLoop_narrowTestListF (source : Nat) (lower upper : Int) (len : Nat) :
    KeinLoopbefehl (narrowTest source lower upper len) := by
  apply keinLoop_of_taktartF
  intro b mem
  simp only [narrowTest, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [kostenTaktart]; decide
  · cases lower <;> simp only [signedLiteral, kostenTaktart] <;> decide
  · simp only [kostenTaktart]; decide
  · simp only [kostenTaktart]; decide
  · cases upper <;> simp only [signedLiteral, kostenTaktart] <;> decide
  · simp only [kostenTaktart]; decide
  · simp only [kostenTaktart]; decide
  · simp only [kostenTaktart]; decide

private theorem keinLoop_narrowCodeF (source : Local scope (.int lo hi)) (lower upper : Int)
    (failure : NarrowFailure result scope) : KeinLoopbefehl (narrowCode source lower upper failure).code := by
  have noTest : ∀ b ∈ narrowTest source.index lower upper (narrowFailureCode failure).code.length,
      kostenTaktart b ≠ .schleifenStart ∧ kostenTaktart b ≠ .schleifenTest := by
    apply narrowTest_all
    · simp only [kostenTaktart]; decide
    · cases lower <;> simp only [signedLiteral, kostenTaktart] <;> decide
    · cases upper <;> simp only [signedLiteral, kostenTaktart] <;> decide
    · simp only [kostenTaktart]; decide
    · simp only [kostenTaktart]; decide
    · simp only [kostenTaktart]; decide
    · simp only [kostenTaktart]; decide
    · simp only [kostenTaktart]; decide
  simp only [narrowCode]
  exact KeinLoopbefehl.append (KeinLoopbefehl.append (keinLoop_of_taktartF noTest)
    (keinLoop_narrowFailureF failure))
    (keinLoop_singletonF _ _ rfl (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide) (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide))

/-- A leaf statement emits no loop instruction. -/
theorem keinLoop_leafF (tree : Stmt result before after) (leaf : IstBlattStmt tree) :
    KeinLoopbefehl (stmt tree).code := by
  cases tree <;> simp only [IstBlattStmt] at leaf
  all_goals try exact False.elim leaf
  all_goals simp only [stmt, Fragment.mitScope, Fragment.mitScope_code, Fragment.anhaengen,
    Fragment.einzel, callCode, releaseFragment, narrowCode, narrowFailureCode,
    List.append_assoc]
  all_goals
    repeat' first
      | exact KeinLoopbefehl.nil
      | exact keinLoop_narrowTestListF _ _ _ _
      | exact keinLoop_narrowFailureF _
      | exact keinLoop_narrowCodeF _ _ _
      | exact keinLoop_callInstructionF _ _
      | exact keinLoop_optionOperandF _ _
      | exact keinLoop_optionInstructionF _ _
      | exact keinLoop_accessCodeF _
      | exact expr_keinLoop _ _
      | exact argsCode_keinLoop _ _
      | apply KeinLoopbefehl.append
      | exact keinLoop_singletonF _ _ rfl (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide) (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide)
      | solve_by_elim

/-- The row that a loop test reaches at its exit offset: either the first row
    of the continuation, or the cleanup row inside the loop's own slice. -/
theorem schleifenAusgangOrt {name : Option Identifier} {tail : KostenRestZeile}
    {bodyRows : KostenRestProfil} {back : KostenRestZeile} {bodyLength cleanup : Nat}
    {suffix : List (Option KostenRestOrt)}
    (bodyLen : bodyRows.length = bodyLength)
    (suffixHead : suffix[0]? = some (some ⟨name, tail⟩)) :
    (bodyRows.map (fun r => some ⟨name, r⟩) ++ [some ⟨name, back⟩] ++
      (tail.vor cleanup).map (fun r => some ⟨name, r⟩) ++ suffix)[bodyLength + 1]? =
        some (some ⟨name, tail.zahle cleanup⟩) := by
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [List.length_map, bodyLen]; omega)]
  rw [List.length_map, bodyLen]
  rw [show bodyLength + 1 - bodyLength = 1 by omega]
  rw [List.getElem?_append_right (by simp only [List.length_singleton]; omega)]
  rw [List.length_singleton]
  rw [show 1 - 1 = 0 by omega]
  by_cases zero : cleanup = 0
  · subst cleanup
    simpa only [KostenRestZeile.vor, List.range_zero, List.map_nil, List.nil_append,
      KostenRestZeile.zahle, Nat.zero_add] using suffixHead
  · have positive : 0 < cleanup := by omega
    rw [List.getElem?_append_left (by simp only [List.length_map, KostenRestZeile.vor_laenge]; omega)]
    rw [List.getElem?_map, KostenRestZeile.vor_an _ _ _ positive, Option.map_some, Nat.sub_zero]

/-- The generated test at the head of a loop slice is supplied by the static
    loop layout: its pass key, cycle cost, body entry and exit row all come from
    the same reservation. -/
theorem loopTestSupplyOrtKopf
    {pc init cond bodyCost cleanup passes bodyLength : Nat}
    {tail : KostenRestZeile} {name : Option Identifier}
    {vorCode : List Befehl} {testInst : Befehl}
    {bodyRows : KostenRestProfil} {suffix : List (Option KostenRestOrt)}
    (initPos : 0 < init)
    (prefixLen : vorCode.length = init + cond)
    (cleanPrefix : ∀ (i : Nat) (b : Befehl), vorCode[i]? = some b →
        kostenTaktart b ≠ .schleifenTest)
    (testArt : kostenTaktart testInst = .schleifenTest)
    (weite : kostenTestWeite testInst = bodyLength + 2)
    (bodyFirst : bodyRows[0]? = some
      ((schleifenRestZeilen tail (pc + init + cond) init cond bodyCost cleanup passes).2.zahle bodyCost))
    (bodyLen : bodyRows.length = bodyLength)
    (suffixHead : suffix[0]? = some (some ⟨name, tail⟩)) :
    let layout := schleifenRestZeilen tail (pc + init + cond) init cond bodyCost cleanup passes
    LoopTestSupplyOrt pc (vorCode ++ [testInst])
      (layout.1.map (fun r => some ⟨name, r⟩))
      (bodyRows.map (fun r => some ⟨name, r⟩) ++ [some ⟨name, layout.2⟩] ++
        (tail.vor cleanup).map (fun r => some ⟨name, r⟩) ++ suffix) := by
  dsimp only
  let layout := schleifenRestZeilen tail (pc + init + cond) init cond bodyCost cleanup passes
  change LoopTestSupplyOrt pc (vorCode ++ [testInst])
    (layout.1.map (fun r => some ⟨name, r⟩))
    (bodyRows.map (fun r => some ⟨name, r⟩) ++ [some ⟨name, layout.2⟩] ++
      (tail.vor cleanup).map (fun r => some ⟨name, r⟩) ++ suffix)
  change bodyRows[0]? = some (layout.2.zahle bodyCost) at bodyFirst
  let atTest : KostenRestZeile :=
    ⟨1 + cleanup + tail.fest, (pc + init + cond, bodyCost + 1 + cond + 1) :: tail.paesse⟩
  have backEq : layout.2 = atTest.zahle (1 + cond) := by
    dsimp only [layout, atTest, schleifenRestZeilen, KostenRestZeile.zahle]
  have headLen : layout.1.length = init + cond + 1 :=
    schleifenRestZeilen_kopf_laenge _ _ _ _ _ _ _
  obtain ⟨_, _, testRowLookup⟩ :=
    schleifenRestZeilen_startTest tail (pc + init + cond) init cond bodyCost cleanup passes initPos
  refine ⟨by simp only [List.length_map, List.length_append, List.length_singleton, prefixLen, headLen], ?_⟩
  intro i b lookup art place here
  have iEq : i = init + cond := by
    by_cases inside : i < vorCode.length
    · have lookup' : vorCode[i]? = some b := (List.getElem?_append_left inside).symm.trans lookup
      exact False.elim (cleanPrefix i b lookup' art)
    · have lower := Nat.le_of_not_gt inside
      have within := (List.getElem?_eq_some_iff.mp lookup).1
      have plen : (vorCode ++ [testInst]).length = init + cond + 1 := by
        simp only [List.length_append, List.length_singleton, prefixLen]
      omega
  subst i
  rw [← prefixLen] at lookup
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero] at lookup
  cases lookup
  rw [List.getElem?_map] at here
  rw [testRowLookup] at here
  change (some atTest).map (fun r => some (KostenRestOrt.mk name r)) = some place at here
  simp only [Option.map_some] at here
  cases here
  have bodyPlace : (bodyRows.map (fun r => some ⟨name, r⟩) ++
      [some ⟨name, layout.2⟩] ++ (tail.vor cleanup).map (fun r => some ⟨name, r⟩) ++ suffix)[0]? =
      some (some ⟨name, layout.2.zahle bodyCost⟩) := by
    simp only [List.append_assoc]
    rw [List.getElem?_append_left (by
      rw [List.length_map, bodyLen]
      simpa only [bodyLen] using (List.getElem?_eq_some_iff.mp bodyFirst).1)]
    rw [List.getElem?_map, bodyFirst, Option.map_some]
  have exitPlace := schleifenAusgangOrt (name := name) (tail := tail)
    (bodyRows := bodyRows) (back := layout.2) (bodyLength := bodyLength)
    (cleanup := cleanup) (suffix := suffix) bodyLen suffixHead
  refine ⟨layout.2.zahle bodyCost, tail.zahle cleanup, bodyCost + 1 + cond + 1,
    tail.paesse, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [atTest]
    rw [show pc + init + cond = pc + (init + cond) by omega]
  · rw [backEq]
    rfl
  · rw [backEq]
    dsimp only [KostenRestZeile.zahle, atTest]
    omega
  · rfl
  · dsimp only [atTest, KostenRestZeile.zahle]
    omega
  · rw [List.getElem?_append_right (by rw [List.length_map, headLen])]
    rw [List.length_map, headLen]
    rw [show init + cond + 1 - (init + cond + 1) = 0 by omega]
    exact bodyPlace
  · rw [weite]
    rw [List.getElem?_append_right (by rw [List.length_map, headLen]; omega)]
    rw [List.length_map, headLen]
    rw [show init + cond + (bodyLength + 2) - (init + cond + 1) = bodyLength + 1 by omega]
    exact exitPlace


/-- The first row of a measured block profile, including its continuation. -/
theorem blockFirstF {oracle : Identifier → Nat → Option Nat}
    (oracleBound : oracleGut oracle) (pc : Nat) (tail : KostenRestZeile)
    (tree : Block result before after) {rows : KostenRestProfil} {cost : Nat}
    (profile : blockRestProfil oracle pc tail tree = some rows)
    (estimate : schaetzeBlock oracle tree = some cost) :
    (rows ++ [tail])[0]? = some (tail.zahle cost) := by
  cases tree with
  | done =>
      cases profile
      cases estimate
      simp only [List.nil_append, List.getElem?_cons_zero, KostenRestZeile.zahle, Nat.zero_add]
  | step first rest =>
      simp only [blockRestProfil] at profile
      obtain ⟨restCost, restEstimate, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      simp only [schaetzeBlock] at estimate
      obtain ⟨firstCost, firstEstimate, estimate⟩ := Option.bind_eq_some_iff.mp estimate
      obtain ⟨blockCost, blockEstimate, costEq⟩ := Option.bind_eq_some_iff.mp estimate
      have costEq0 : firstCost + blockCost = cost := Option.some.inj costEq
      have restEq : restCost = blockCost := Option.some.inj (restEstimate.symm.trans blockEstimate)
      have costEq' : cost = firstCost + restCost := by rw [restEq]; exact costEq0.symm
      have hleft : left[0]? = some (tail.zahle (firstCost + restCost)) := by
        rw [stmtRestProfil_ersteZeile oracle oracleBound pc (tail.zahle restCost) first
          leftProfile firstEstimate]
        simp only [KostenRestZeile.zahle, Nat.add_assoc]
      simp only [List.append_assoc]
      rw [List.getElem?_append_left (by
        have bound := (List.getElem?_eq_some_iff.mp hleft).1
        omega)]
      rw [hleft]
      rw [costEq']

end Gabbro.Core.Beobachtung
