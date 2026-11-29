module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.LoopSupply
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.LoopKein
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.SchleifenZeilen
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.ErsteZeile
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.RueckkantenLiftung
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Rueckkante.ProfilLaenge

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Row supply indexed by absolute program position instead of a list. This
    makes the structural walk independent of how profile lists are split. -/
def LoopTestSupplyF (start : Nat) (code : List Befehl)
    (rowAt : Nat → Option KostenRestOrt) : Prop :=
  ∀ i b, code[i]? = some b → kostenTaktart b = .schleifenTest →
    ∀ place, rowAt i = some place →
      ∃ bodyRow exitRow : KostenRestZeile, ∃ cycle outer,
        place.zeile.paesse = (start + i, cycle) :: outer ∧
        bodyRow.paesse = place.zeile.paesse ∧
        bodyRow.fest + 1 ≤ place.zeile.fest + cycle ∧
        exitRow.paesse = outer ∧ exitRow.fest + 1 ≤ place.zeile.fest ∧
        rowAt (i + 1) = some ⟨place.name, bodyRow⟩ ∧
        rowAt (i + kostenTestWeite b) = some ⟨place.name, exitRow⟩

/-- The setup side, without the runtime pass bound. -/
def LoopStartSupplyF (start : Nat) (code : List Befehl)
    (rowAt : Nat → Option KostenRestOrt) : Prop :=
  ∀ i b, code[i]? = some b → kostenTaktart b = .schleifenStart →
    ∀ place, rowAt i = some place →
      ∃ (base : KostenRestZeile) (test cond body cleanup passes : Nat),
        place.zeile = base.zahle (cond + schleifenTestRest cond body cleanup passes) ∧
        (∀ p ∈ base.paesse, p.1 ≠ test) ∧
        (∀ src distance, b = .setzePasszahl src distance → test = start + i + distance) ∧
        rowAt (i + 1) = some ⟨place.name,
          ⟨1 + cleanup + base.fest + cond, (test, body + 1 + cond + 1) :: base.paesse⟩⟩ ∧
        (∀ lower upper index skip shadow missing,
          b = .forAnfang lower upper index skip shadow missing →
            test = start + i + 1 ∧ ∃ exit : KostenRestZeile,
              exit.paesse = base.paesse ∧ exit.fest ≤ base.fest ∧
              rowAt (i + skip) = some ⟨place.name, exit⟩)

/-- Pass keys carried by a continuation lie outside the slice it precedes. -/
def PassFrei (pc codeLen : Nat) (tail : KostenRestZeile) : Prop :=
  ∀ p ∈ tail.paesse, p.1 < pc ∨ pc + codeLen ≤ p.1

/-- The row at a position of a plain profile slice, owned by `name`. -/
def rowVon (name : Option Identifier) (rows : List (Option KostenRestZeile)) (i : Nat) :
    Option KostenRestOrt :=
  (rows[i]?.join).map (KostenRestOrt.mk name)

theorem rowVon_some {rows : List (Option KostenRestZeile)} {i : Nat} {row : KostenRestZeile}
    (h : rows[i]? = some (some row)) : rowVon name rows i = some ⟨name, row⟩ := by
  simp only [rowVon, h, Option.join_some, Option.map_some]

/-- A straight-line slice has no loop instruction. -/
theorem supplyF_of_keinLoop {start : Nat} {code : List Befehl}
    {rowAt : Nat → Option KostenRestOrt} (clean : KeinLoopbefehl code) :
    LoopTestSupplyF start code rowAt ∧ LoopStartSupplyF start code rowAt := by
  constructor
  · intro i b lookup art place here
    exact False.elim ((clean i b lookup).2 art)
  · intro i b lookup art place here
    exact False.elim ((clean i b lookup).1 art)

private theorem keinLoop_singleton (b : Befehl) (art : KostenTaktart)
    (h : kostenTaktart b = art) (noStart : art ≠ .schleifenStart)
    (noTest : art ≠ .schleifenTest) : KeinLoopbefehl [b] := by
  apply KeinLoopbefehl.einzel
  · intro ha; exact noStart (h.symm.trans ha)
  · intro ha; exact noTest (h.symm.trans ha)

private theorem keinLoop_callInstruction (call : DirectCall scope) (bind : Option (Ty .value)) :
    KeinLoopbefehl [callInstruction call bind] := by
  apply KeinLoopbefehl.einzel <;> simp only [callInstruction, kostenTaktart] <;> decide

private theorem keinLoop_optionOperand (slot : Nat) (value : OptionInitializer scope count) :
    KeinLoopbefehl (optionOperand slot value).code := by
  cases value with
  | absent => simpa only [optionOperand, Fragment.leer] using (KeinLoopbefehl.nil : KeinLoopbefehl [])
  | present value _ => simpa only [optionOperand] using expr_keinLoop value slot

private theorem keinLoop_optionInstruction (slot : Nat) (value : OptionInitializer scope count) :
    KeinLoopbefehl [optionInstruction slot value] := by
  apply KeinLoopbefehl.einzel <;> simp only [optionInstruction, kostenTaktart] <;> decide

private theorem keinLoop_accessCode (form : Access before after) :
    KeinLoopbefehl (accessCode form).code := by
  cases form <;> simp only [accessCode, Fragment.anhaengen, Fragment.einzel]
  all_goals
    repeat' first
      | exact KeinLoopbefehl.nil
      | exact keinLoop_narrowTestList _ _ _ _
      | exact keinLoop_narrowFailure _
      | exact keinLoop_narrowCode _ _ _
      | exact keinLoop_callInstruction _ _
      | exact keinLoop_optionOperand _ _
      | exact keinLoop_optionInstruction _ _
      | exact keinLoop_accessCode _
      | exact expr_keinLoop _ _
      | apply KeinLoopbefehl.append
      | exact keinLoop_singleton _ _ rfl
          (by simp only [kostenTaktart]; decide) (by simp only [kostenTaktart]; decide)

private theorem keinLoop_leaf (tree : Stmt result before after) (leaf : IstBlattStmt tree) :
    KeinLoopbefehl (stmt tree).code := by
  cases tree <;> simp only [IstBlattStmt] at leaf
  all_goals try exact False.elim leaf
  all_goals simp only [stmt, Fragment.mitScope, Fragment.mitScope_code, Fragment.anhaengen,
    Fragment.einzel, callCode, releaseFragment, narrowCode, narrowFailureCode, narrowTest,
    List.append_assoc]
  all_goals
    repeat' first
      | exact KeinLoopbefehl.nil
      | exact keinLoop_narrowTestList _ _ _ _
      | exact keinLoop_narrowFailure _
      | exact keinLoop_narrowCode _ _ _
      | exact keinLoop_callInstruction _ _
      | exact keinLoop_optionOperand _ _
      | exact keinLoop_optionInstruction _ _
      | exact keinLoop_accessCode _
      | exact expr_keinLoop _ _
      | exact argsCode_keinLoop _ _
      | apply KeinLoopbefehl.append
      | exact keinLoop_singleton _ _ rfl (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide) (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide)
      | solve_by_elim

private theorem keinLoop_of_taktart {code : List Befehl}
    (noLoop : ∀ b ∈ code, kostenTaktart b ≠ .schleifenStart ∧
      kostenTaktart b ≠ .schleifenTest) : KeinLoopbefehl code := by
  intro i b lookup
  exact noLoop b (List.mem_of_getElem? lookup)

private theorem keinLoop_narrowFailure (failure : NarrowFailure result scope) :
    KeinLoopbefehl (narrowFailureCode failure).code := by
  cases failure with
  | void _ => exact keinLoop_singleton _ _ rfl (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide) (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide)
  | value _ payload _ =>
      exact KeinLoopbefehl.append (expr_keinLoop payload 0)
        (keinLoop_singleton _ _ rfl (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide) (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide))

private theorem keinLoop_narrowTestList (source : Nat) (lower upper : Int) (len : Nat) :
    KeinLoopbefehl (narrowTest source lower upper len) := by
  apply keinLoop_of_taktart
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

private theorem keinLoop_narrowCode (source : Local scope (.int lo hi)) (lower upper : Int)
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
  exact KeinLoopbefehl.append (KeinLoopbefehl.append (keinLoop_of_taktart noTest)
    (keinLoop_narrowFailure failure))
    (keinLoop_singleton _ _ rfl (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide) (by simp only [kostenTaktart, whileInstruction, forInstruction]; decide))

private theorem blockFirst {oracle : Identifier → Nat → Option Nat}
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
      have costEq' : cost = firstCost + restCost := by
        rw [restEq]
        exact costEq0.symm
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
