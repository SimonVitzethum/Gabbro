/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/SprungzielBeschraenktAnweisung.lean
  Subject:   Static jump targets of statement, block, braced-block and arm code.
              Every target stays inside the emitting code and every back edge is
              valid at its own position. No definition, model or pinned statement
              changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SprungzielBeschraenktProgramm
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

theorem szgNil : schnittZieleBeschraenkt [] := schnittZieleBeschraenkt.nil

theorem szgOhneZiel (b : Befehl) (h : schnittSprungZiele b 0 = []) :
    schnittZieleBeschraenkt [b] := schnittZieleBeschraenkt.ohneZiel b h

theorem szgAppend {a b : List Befehl}
    (ha : schnittZieleBeschraenkt a) (hb : schnittZieleBeschraenkt b) :
    schnittZieleBeschraenkt (a ++ b) := schnittZieleBeschraenkt.append ha hb

/-- One command with a jump inside a surrounding code list. -/
theorem szgKontext {a c : List Befehl} {b : Befehl}
    (ha : schnittZieleBeschraenkt a) (haPos : 0 < a.length) (hc : schnittZieleBeschraenkt c)
    (hziele : ∀ t ∈ schnittSprungZiele b a.length, t ≤ (a ++ [b] ++ c).length)
    (hback : schnittRueckDistanz b a.length) : schnittZieleBeschraenkt (a ++ [b] ++ c) := by
  intro i cmd lookup
  by_cases hL : i < a.length
  · have inA : a[i]? = some cmd := by
      have lookup' : (a ++ ([b] ++ c))[i]? = some cmd := by
        simpa only [List.append_assoc] using lookup
      exact (List.getElem?_append_left hL).symm.trans lookup'
    obtain ⟨boundA, backA⟩ := ha i cmd inA
    refine ⟨?_, backA⟩
    intro t ht
    have le := boundA t ht
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    omega
  · have hiGe : a.length ≤ i := Nat.le_of_not_gt hL
    by_cases hEq : i = a.length
    · subst i
      have eqcmd : b = cmd := Option.some.inj (by
        have lookup1 : (a ++ ([b] ++ c))[a.length]? = some cmd := by
          simpa only [List.append_assoc] using lookup
        rw [List.getElem?_append_right (Nat.le_refl a.length)] at lookup1
        simpa only [Nat.sub_self, List.cons_append, List.getElem?_cons_zero] using lookup1)
      subst cmd
      exact ⟨hziele, hback⟩
    · have hiGe' : a.length + 1 ≤ i := by omega
      let j := i - (a.length + 1)
      have inC : c[j]? = some cmd := by
        have hiGe'' : (a ++ [b]).length ≤ i := by
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
          omega
        rw [List.getElem?_append_right hiGe''] at lookup
        simpa only [j, List.length_append, List.length_cons, List.length_nil, Nat.add_zero] using lookup
      obtain ⟨boundC, backC⟩ := hc j cmd inC
      have iEq : i = a.length + 1 + j := by omega
      have backCombined : schnittRueckDistanz cmd i := by
        rw [iEq]
        exact schnittRueckDistanz_add backC (a.length + 1)
      refine ⟨?_, backCombined⟩
      intro t ht
      have ht' : t ∈ schnittSprungZiele cmd ((a.length + 1) + j) := by
        rw [← iEq]
        exact ht
      have hge : a.length + 1 ≤ t := schnittSprungZiele_ge backC ht'
      have ht0 : t - (a.length + 1) ∈ schnittSprungZiele cmd j := by
        apply schnittSprungZiele_verschoben_zurueck backC
        rw [Nat.add_sub_of_le hge]
        exact ht'
      have le0 := boundC (t - (a.length + 1)) ht0
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
      omega

theorem szgExpr (slot : Nat) (e : Expr scope type) :
    schnittZieleBeschraenkt (expr slot e).code := expr_zieleBeschraenkt slot e

theorem szgArgs (slot : Nat) (args : List (TypedExpr scope)) :
    schnittZieleBeschraenkt (argsCode slot args).code := by
  induction args generalizing slot with
  | nil => simpa only [argsCode, Fragment.leer] using szgNil
  | cons arg args ih =>
      simp only [argsCode, Fragment.anhaengen]
      exact szgAppend (szgExpr slot arg.2) (ih (slot + 1))

theorem szgOptionOperand (slot : Nat) (value : OptionInitializer scope count) :
    schnittZieleBeschraenkt (optionOperand slot value).code := by
  cases value with
  | absent => simpa only [optionOperand, Fragment.leer] using szgNil
  | present value _ => simpa only [optionOperand] using szgExpr slot value

theorem szgOptionInstruction (slot : Nat) (value : OptionInitializer scope count) :
    schnittZieleBeschraenkt [optionInstruction slot value] := by
  apply szgOhneZiel
  cases value <;> simp only [optionInstruction, schnittSprungZiele, List.not_mem_nil]

theorem szgOption (slot : Nat) (value : OptionInitializer scope count) :
    schnittZieleBeschraenkt (optionCode slot value).code := by
  simp only [optionCode, Fragment.anhaengen]
  exact szgAppend (szgOptionOperand slot value) (szgOptionInstruction slot value)

theorem szgAccess (form : Access before after) :
    schnittZieleBeschraenkt (accessCode form).code := by
  cases form <;>
    simp only [accessCode, Fragment.anhaengen, Fragment.einzel]
  all_goals
    repeat' first
      | exact szgNil
      | exact szgExpr _ _
      | apply szgAppend
      | apply szgOhneZiel
        simp only [schnittSprungZiele, List.not_mem_nil]

theorem szgNarrowFailure (failure : NarrowFailure result scope) :
    schnittZieleBeschraenkt (narrowFailureCode failure).code := by
  cases failure with
  | void _ => simpa only [narrowFailureCode, Fragment.einzel] using
      szgOhneZiel Befehl.rueckVoid (by simp only [schnittSprungZiele, List.not_mem_nil])
  | value _ payload _ =>
      simp only [narrowFailureCode, Fragment.anhaengen, Fragment.einzel]
      exact szgAppend (szgExpr 0 payload)
        (szgOhneZiel (Befehl.zurueck 0 _) (by simp only [schnittSprungZiele, List.not_mem_nil]))

theorem szgNarrow {result} {scope : Scope} {lo hi : Int}
    (source : Local scope (.int lo hi)) (lower upper : Int)
    (failure : NarrowFailure result scope) :
    schnittZieleBeschraenkt (narrowCode source lower upper failure).code := by
  let fb : List Befehl := (narrowFailureCode failure).code
  let bind : Befehl := Befehl.bindeWert 2 (narrowBinding source lower upper).type false
  let test : List Befehl := narrowTest source.index lower upper fb.length
  have hfb : schnittZieleBeschraenkt fb := by dsimp only [fb]; exact szgNarrowFailure failure
  have hbind : schnittZieleBeschraenkt [bind] := by
    dsimp only [bind]
    apply szgOhneZiel
    simp only [schnittSprungZiele, List.not_mem_nil]
  have hrest : schnittZieleBeschraenkt (fb ++ [bind]) := szgAppend hfb hbind
  have hlenTest : test.length = 8 := by
    simp only [test, narrowTest, List.length_cons, List.length_nil, Nat.add_zero]
  have hfull : schnittZieleBeschraenkt (test ++ (fb ++ [bind])) := by
    intro i b lookup
    by_cases hlt : i < test.length
    · rw [hlenTest] at hlt
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        simp only [test, narrowTest, List.cons_append, List.nil_append,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at lookup
        subst b
        constructor
        · intro t ht
          simp only [schnittSprungZiele] at ht
          cases lower <;> cases upper <;>
            simp only [signedLiteral, List.mem_singleton, List.not_mem_nil] at ht <;>
            dsimp only [test, narrowTest] at * <;>
            simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero] at * <;>
            omega
        · cases lower <;> cases upper <;>
            simp only [schnittSprungZiele, schnittRueckDistanz, signedLiteral] <;>
            trivial
    · have inRest : (fb ++ [bind])[i - test.length]? = some b := by
        rw [List.getElem?_append_right (Nat.le_of_not_gt hlt)] at lookup
        exact lookup
      obtain ⟨bound, back⟩ := hrest (i - test.length) b inRest
      refine ⟨?_, ?_⟩
      · intro t ht
        have iEq : i = test.length + (i - test.length) := by omega
        have ht' : t ∈ schnittSprungZiele b (test.length + (i - test.length)) := by
          rw [← iEq]
          exact ht
        have hge : test.length ≤ t := schnittSprungZiele_ge back ht'
        have ht0 : t - test.length ∈ schnittSprungZiele b (i - test.length) := by
          apply schnittSprungZiele_verschoben_zurueck back
          rw [Nat.add_sub_of_le hge]
          exact ht'
        have le0 := bound (t - test.length) ht0
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero] at *
        omega
      · have iEq : i = test.length + (i - test.length) := by omega
        rw [iEq]
        exact schnittRueckDistanz_add back test.length
  simpa only [narrowCode, Fragment.anhaengen, Fragment.einzel, test, fb, bind,
    List.append_assoc] using hfull

theorem szgRufe (name : Identifier) (args : List (Ty .value)) (bind : Option (Ty .value)) :
    schnittZieleBeschraenkt [Befehl.rufe name args bind] := by
  intro i cmd lookup
  cases i with
  | zero =>
      have eq : Befehl.rufe name args bind = cmd := Option.some.inj (by simpa using lookup)
      subst cmd
      constructor
      · intro t ht
        simp only [schnittSprungZiele, List.mem_singleton] at ht
        subst t
        simp only [List.length_cons, List.length_nil, Nat.add_zero]
        omega
      · simp only [schnittRueckDistanz]
  | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at lookup

theorem szgCall (call : DirectCall scope) (bind : Option (Ty .value)) :
    schnittZieleBeschraenkt (callCode call bind).code := by
  simp only [callCode, Fragment.anhaengen]
  exact szgAppend (szgArgs 0 call.args) (szgRufe _ _ _)

theorem szgRelease (channel source : Nat) (secret : Bool) (projection : ReleaseProjektion) :
    schnittZieleBeschraenkt (releaseFragment channel source secret projection).code := by
  simp only [releaseFragment, Fragment.einzel]
  apply szgOhneZiel
  simp only [schnittSprungZiele, List.not_mem_nil]

theorem szgExprPositiv (slot : Nat) (e : Expr scope type) : 0 < (expr slot e).code.length := by
  cases e <;> simp only [expr, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
    List.length_append, List.length_cons, List.length_nil] <;> omega

theorem szgRelativ {a full : List Befehl} {off : Nat}
    (h : off + a.length ≤ full.length) (ha : schnittZieleBeschraenkt a) :
    ∀ i cmd, a[i]? = some cmd →
      (∀ t ∈ schnittSprungZiele cmd (off + i), t ≤ full.length) ∧
        schnittRueckDistanz cmd (off + i) := by
  intro i cmd lookup
  obtain ⟨bound, back⟩ := ha i cmd lookup
  constructor
  · intro t ht
    have ht' : t ∈ schnittSprungZiele cmd (off + i) := ht
    have hge : off ≤ t := schnittSprungZiele_ge back ht'
    have ht0 : t - off ∈ schnittSprungZiele cmd i := by
      apply schnittSprungZiele_verschoben_zurueck back
      rw [Nat.add_sub_of_le hge]
      exact ht'
    have le0 := bound (t - off) ht0
    omega
  · exact schnittRueckDistanz_add back off

theorem szgDrei {a c : List Befehl} {b : Befehl}
    (ha : ∀ i cmd, a[i]? = some cmd →
      (∀ t ∈ schnittSprungZiele cmd i, t ≤ (a ++ [b] ++ c).length) ∧ schnittRueckDistanz cmd i)
    (hb : (∀ t ∈ schnittSprungZiele b a.length, t ≤ (a ++ [b] ++ c).length) ∧
      schnittRueckDistanz b a.length)
    (hc : ∀ j cmd, c[j]? = some cmd →
      (∀ t ∈ schnittSprungZiele cmd (a.length + 1 + j), t ≤ (a ++ [b] ++ c).length) ∧
        schnittRueckDistanz cmd (a.length + 1 + j)) :
    schnittZieleBeschraenkt (a ++ [b] ++ c) := by
  intro i cmd lookup
  by_cases hL : i < a.length
  · exact ha i cmd ((List.getElem?_append_left hL).symm.trans
      (by simpa only [List.append_assoc] using lookup))
  · by_cases hEq : i = a.length
    · subst i
      have eqcmd : b = cmd := Option.some.inj (by
        have lookup1 : (a ++ ([b] ++ c))[a.length]? = some cmd := by
          simpa only [List.append_assoc] using lookup
        rw [List.getElem?_append_right (Nat.le_refl a.length)] at lookup1
        simpa only [Nat.sub_self, List.cons_append, List.getElem?_cons_zero] using lookup1)
      subst cmd
      exact hb
    · have hiGe : a.length + 1 ≤ i := by omega
      let j := i - (a.length + 1)
      have inC : c[j]? = some cmd := by
        have hiGe' : (a ++ [b]).length ≤ i := by
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
          omega
        rw [List.getElem?_append_right hiGe'] at lookup
        simpa only [j, List.length_append, List.length_cons, List.length_nil, Nat.add_zero] using lookup
      have iEq : i = a.length + 1 + j := by omega
      rw [iEq]
      exact hc j cmd inC

theorem szgArmsBranches {result scope allowed labels payloads}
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


theorem szgRelativ {a full : List Befehl} {off : Nat}
    (h : off + a.length ≤ full.length) (ha : schnittZieleBeschraenkt a) :
    ∀ i cmd, a[i]? = some cmd →
      (∀ t ∈ schnittSprungZiele cmd (off + i), t ≤ full.length) ∧
        schnittRueckDistanz cmd (off + i) := by
  intro i cmd lookup
  obtain ⟨bound, back⟩ := ha i cmd lookup
  constructor
  · intro t ht
    have ht' : t ∈ schnittSprungZiele cmd (off + i) := ht
    have hge : off ≤ t := schnittSprungZiele_ge back ht'
    have ht0 : t - off ∈ schnittSprungZiele cmd i := by
      apply schnittSprungZiele_verschoben_zurueck back
      rw [Nat.add_sub_of_le hge]
      exact ht'
    have le0 := bound (t - off) ht0
    omega
  · exact schnittRueckDistanz_add back off

theorem szgDrei {a c : List Befehl} {b : Befehl}
    (ha : ∀ i cmd, a[i]? = some cmd →
      (∀ t ∈ schnittSprungZiele cmd i, t ≤ (a ++ [b] ++ c).length) ∧ schnittRueckDistanz cmd i)
    (hb : (∀ t ∈ schnittSprungZiele b a.length, t ≤ (a ++ [b] ++ c).length) ∧
      schnittRueckDistanz b a.length)
    (hc : ∀ j cmd, c[j]? = some cmd →
      (∀ t ∈ schnittSprungZiele cmd (a.length + 1 + j), t ≤ (a ++ [b] ++ c).length) ∧
        schnittRueckDistanz cmd (a.length + 1 + j)) :
    schnittZieleBeschraenkt (a ++ [b] ++ c) := by
  intro i cmd lookup
  by_cases hL : i < a.length
  · exact ha i cmd ((List.getElem?_append_left hL).symm.trans
      (by simpa only [List.append_assoc] using lookup))
  · by_cases hEq : i = a.length
    · subst i
      have eqcmd : b = cmd := Option.some.inj (by
        have lookup1 : (a ++ ([b] ++ c))[a.length]? = some cmd := by
          simpa only [List.append_assoc] using lookup
        rw [List.getElem?_append_right (Nat.le_refl a.length)] at lookup1
        simpa only [Nat.sub_self, List.cons_append, List.getElem?_cons_zero] using lookup1)
      subst cmd
      exact hb
    · have hiGe : a.length + 1 ≤ i := by omega
      let j := i - (a.length + 1)
      have inC : c[j]? = some cmd := by
        have hiGe' : (a ++ [b]).length ≤ i := by
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
          omega
        rw [List.getElem?_append_right hiGe'] at lookup
        simpa only [j, List.length_append, List.length_cons, List.length_nil, Nat.add_zero] using lookup
      have iEq : i = a.length + 1 + j := by omega
      rw [iEq]
      exact hc j cmd inC

mutual

theorem szgStmt {result before after} (tree : Stmt result before after) :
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
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      let cond := (expr 0 condition).code
      let yesCode := (bracedBlock yes).code
      let noCode := (bracedBlock no).code
      let sw := Befehl.springeWenn 0 false (yesCode.length + 2)
      let sp := Befehl.springe (noCode.length + 1)
      let full := cond ++ [sw] ++ yesCode ++ [sp] ++ noCode
      have hcond := szgExpr 0 condition
      have hyes : schnittZieleBeschraenkt yesCode := by dsimp only [yesCode]; exact szgBraced yes
      have hno : schnittZieleBeschraenkt noCode := by dsimp only [noCode]; exact szgBraced no
      have hcondRel : ∀ i cmd, cond[i]? = some cmd →
          (∀ t ∈ schnittSprungZiele cmd i, t ≤ full.length) ∧ schnittRueckDistanz cmd i :=
        by simpa only [Nat.zero_add] using
          (szgRelativ (a := cond) (full := full) (off := 0) (by
            dsimp only [full]
            simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
            omega) hcond)
      have hsw : (∀ t ∈ schnittSprungZiele sw cond.length, t ≤ full.length) ∧
          schnittRueckDistanz sw cond.length := by
        constructor
        · intro t ht
          dsimp only [sw] at ht
          simp only [schnittSprungZiele, List.mem_singleton] at ht
          subst t
          dsimp only [full, cond, yesCode, noCode, sw, sp]
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
          omega
        · dsimp only [sw]
          simp only [schnittRueckDistanz]
      have hc1 : ∀ j cmd, (yesCode ++ [sp] ++ noCode)[j]? = some cmd →
          (∀ t ∈ schnittSprungZiele cmd (cond.length + 1 + j), t ≤ full.length) ∧
            schnittRueckDistanz cmd (cond.length + 1 + j) := by
        intro j cmd lk
        by_cases hj : j < yesCode.length
        · have inY : yesCode[j]? = some cmd :=
            (List.getElem?_append_left hj).symm.trans (by simpa only [List.append_assoc] using lk)
          exact szgRelativ (a := yesCode) (full := full) (off := cond.length + 1) (by
            dsimp only [full]
            simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
            omega) hyes j cmd inY
        · by_cases hj1 : j = yesCode.length
          · subst j
            have hltYes : yesCode.length < (yesCode ++ [sp]).length := by
              simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
              omega
            have lk1 := lk
            rw [List.getElem?_append_left hltYes] at lk1
            rw [List.getElem?_append_right (Nat.le_refl yesCode.length)] at lk1
            have eqcmd : sp = cmd := Option.some.inj (by
              simpa only [Nat.sub_self, List.cons_append, List.getElem?_cons_zero] using lk1)
            subst cmd
            constructor
            · intro t ht
              dsimp only [sp] at ht
              simp only [schnittSprungZiele, List.mem_singleton] at ht
              subst t
              dsimp only [full, cond, yesCode, noCode, sp]
              simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
              omega
            · dsimp only [sp]
              simp only [schnittRueckDistanz]
          · have hlen := (List.getElem?_eq_some_iff.mp lk).1
            have hj2 : j = yesCode.length + 1 + (j - (yesCode.length + 1)) := by omega
            have inN : noCode[j - (yesCode.length + 1)]? = some cmd := by
              have hle : (yesCode ++ [sp]).length ≤ j := by
                simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
                omega
              rw [List.getElem?_append_right hle] at lk
              have hlenEq : (yesCode ++ [sp]).length = yesCode.length + 1 := by
                simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
              rw [hlenEq] at lk
              exact lk
            have hnoRel := szgRelativ (a := noCode) (full := full) (off := cond.length + 1 + (yesCode.length + 1)) (by
              dsimp only [full]
              simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
              omega) hno (j - (yesCode.length + 1)) cmd inN
            have hidxEq : cond.length + 1 + j =
                cond.length + 1 + (yesCode.length + 1) + (j - (yesCode.length + 1)) := by
              rw [hj2]
              omega
            rw [hidxEq]
            exact hnoRel
      have htail := szgDrei (a := cond) (b := sw) (c := yesCode ++ [sp] ++ noCode)
        (by simpa only [full, List.append_assoc] using hcondRel)
        (by simpa only [full, List.append_assoc] using hsw)
        (by simpa only [full, List.append_assoc] using hc1)
      simpa only [full, cond, yesCode, noCode, sw, sp, List.append_assoc] using htail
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
      let set := Befehl.setzePasszahl 0 (test.length + 1)
      let wt := Befehl.whileTest 0 (bodyCode.length + 2) handler
      let back := test.length + bodyCode.length + 1
      let p := boundCode ++ [set] ++ test
      let full := p ++ [wt] ++ bodyCode ++ [Befehl.zurueckSprung back]
      have hb := szgExpr 0 bound
      have hset : schnittZieleBeschraenkt [set] := by
        dsimp only [set]; apply szgOhneZiel
        simp only [schnittSprungZiele, List.not_mem_nil]
      have ht := szgExpr 0 condition
      have hp0 : schnittZieleBeschraenkt p := by
        dsimp only [p]
        exact szgAppend (szgAppend hb hset) ht
      have hp : ∀ i cmd, p[i]? = some cmd →
          (∀ t ∈ schnittSprungZiele cmd i, t ≤ full.length) ∧ schnittRueckDistanz cmd i :=
        by simpa only [Nat.zero_add] using
          (szgRelativ (a := p) (full := full) (off := 0) (by
            dsimp only [full]
            simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
            omega) hp0)
      have hwt : (∀ t ∈ schnittSprungZiele wt p.length, t ≤ full.length) ∧
          schnittRueckDistanz wt p.length := by
        constructor
        · intro t htm
          dsimp only [wt] at htm
          simp only [schnittSprungZiele, List.mem_singleton] at htm
          subst t
          dsimp only [wt, p, full, boundCode, test, bodyCode, set]
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
          omega
        · dsimp only [wt]
          simp only [schnittRueckDistanz]
      have hbody0 : schnittZieleBeschraenkt bodyCode := by dsimp only [bodyCode]; exact szgBraced body
      have hle : back ≤ p.length + 1 + bodyCode.length := by
        dsimp only [back, p, set]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
      have hteq : p.length + 1 + bodyCode.length - back = boundCode.length + 1 := by
        apply (Nat.sub_eq_iff_eq_add hle).mpr
        dsimp only [back, p, set]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
      have hback : (∀ t ∈ schnittSprungZiele (Befehl.zurueckSprung back)
          (p.length + 1 + bodyCode.length), t ≤ full.length) ∧
          schnittRueckDistanz (Befehl.zurueckSprung back) (p.length + 1 + bodyCode.length) := by
        constructor
        · intro t htm
          simp only [schnittSprungZiele, List.mem_singleton] at htm
          subst t
          rw [hteq]
          dsimp only [full]
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
          omega
        · exact hle
      have hc : ∀ j cmd, (bodyCode ++ [Befehl.zurueckSprung back])[j]? = some cmd →
          (∀ t ∈ schnittSprungZiele cmd (p.length + 1 + j), t ≤ full.length) ∧
            schnittRueckDistanz cmd (p.length + 1 + j) := by
        intro j cmd lk
        by_cases hj : j < bodyCode.length
        · have inB : bodyCode[j]? = some cmd := (List.getElem?_append_left hj).symm.trans lk
          exact szgRelativ (a := bodyCode) (full := full) (off := p.length + 1) (by
            dsimp only [full]
            simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
            omega) hbody0 j cmd inB
        · have hlen := (List.getElem?_eq_some_iff.mp lk).1
          have hjEq : j = bodyCode.length := by
            simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero] at hlen
            omega
          subst j
          have eqcmd : Befehl.zurueckSprung back = cmd := Option.some.inj (by
            have lk1 : (bodyCode ++ [Befehl.zurueckSprung back])[bodyCode.length]? = some cmd := lk
            rw [List.getElem?_append_right (Nat.le_refl bodyCode.length)] at lk1
            simpa only [Nat.sub_self, List.cons_append, List.getElem?_cons_zero] using lk1)
          subst cmd
          exact hback
      have hres := szgDrei (a := p) (b := wt) (c := bodyCode ++ [Befehl.zurueckSprung back])
        (by simpa only [full, List.append_assoc] using hp)
        (by simpa only [full, List.append_assoc] using hwt)
        (by simpa only [full, List.append_assoc] using hc)
      simpa only [full, p, wt, back, boundCode, test, bodyCode, set, List.append_assoc] using hres
  | @Stmt.forRange _ _ low _ _ hi name _ lo hiE _ overflow body => by
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel, forInstruction]
      let bodyCode := (bracedBlock body).code
      let endpoints := (expr 0 lo).code ++ (expr 1 hiE).code
      let fn := Befehl.forNaechster (bodyCode.length + 1) (rangeBinding name low hi).type
      let fa := Befehl.forAnfang 0 1 (rangeBinding name low hi).type (bodyCode.length + 4)
        (BracedBlock.rangeUses name body).1 ((BracedBlock.rangeUses name body).2 && overflow.isNone)
      let ft := Befehl.forTest (bodyCode.length + 2) overflow
      let p := endpoints ++ [fa]
      let full := p ++ [ft] ++ bodyCode ++ [fn] ++ [Befehl.blockEnde 1]
      have hend : schnittZieleBeschraenkt endpoints := by
        dsimp only [endpoints]
        exact szgAppend (szgExpr 0 lo) (szgExpr 1 hiE)
      have hfa : schnittZieleBeschraenkt [fa] := by
        dsimp only [fa]; apply szgOhneZiel
        simp only [schnittSprungZiele, List.not_mem_nil]
      have hp0 : schnittZieleBeschraenkt p := by dsimp only [p]; exact szgAppend hend hfa
      have hp : ∀ i cmd, p[i]? = some cmd →
          (∀ t ∈ schnittSprungZiele cmd i, t ≤ full.length) ∧ schnittRueckDistanz cmd i :=
        by simpa only [Nat.zero_add] using
          (szgRelativ (a := p) (full := full) (off := 0) (by
            dsimp only [full]
            simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
            omega) hp0)
      have hft : (∀ t ∈ schnittSprungZiele ft p.length, t ≤ full.length) ∧
          schnittRueckDistanz ft p.length := by
        constructor
        · intro t htm
          dsimp only [ft] at htm
          simp only [schnittSprungZiele, List.mem_singleton] at htm
          subst t
          dsimp only [ft, p, full, endpoints, bodyCode, fa, fn]
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
          omega
        · dsimp only [ft]
          simp only [schnittRueckDistanz]
      have hbody0 : schnittZieleBeschraenkt bodyCode := by dsimp only [bodyCode]; exact szgBraced body
      have hle : (bodyCode.length + 1) ≤ p.length + 1 + bodyCode.length := by omega
      have hteq : p.length + 1 + bodyCode.length - (bodyCode.length + 1) = endpoints.length + 1 := by
        apply (Nat.sub_eq_iff_eq_add hle).mpr
        dsimp only [p, endpoints, fa]
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
      have hfn : (∀ t ∈ schnittSprungZiele fn (p.length + 1 + bodyCode.length), t ≤ full.length) ∧
          schnittRueckDistanz fn (p.length + 1 + bodyCode.length) := by
        constructor
        · intro t htm
          dsimp only [fn] at htm
          simp only [schnittSprungZiele, List.mem_singleton] at htm
          subst t
          rw [hteq]
          dsimp only [full]
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
          omega
        · dsimp only [fn]
          simp only [schnittRueckDistanz]
          exact hle
      have hc : ∀ j cmd, (bodyCode ++ [fn] ++ [Befehl.blockEnde 1])[j]? = some cmd →
          (∀ t ∈ schnittSprungZiele cmd (p.length + 1 + j), t ≤ full.length) ∧
            schnittRueckDistanz cmd (p.length + 1 + j) := by
        intro j cmd lk
        by_cases hj : j < bodyCode.length
        · have inB : bodyCode[j]? = some cmd :=
            (List.getElem?_append_left (by simpa only [List.length_append] using hj)).symm.trans
              (by simpa only [List.append_assoc] using lk)
          exact szgRelativ (a := bodyCode) (full := full) (off := p.length + 1) (by
            dsimp only [full]
            simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
            omega) hbody0 j cmd inB
        · have hlen := (List.getElem?_eq_some_iff.mp lk).1
          have hjEq : j = bodyCode.length ∨ j = bodyCode.length + 1 := by
            simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero] at hlen
            omega
          rcases hjEq with rfl | rfl
          · have lk1 := lk
            rw [List.getElem?_append_left (by
              simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
              omega : bodyCode.length < (bodyCode ++ [fn]).length)] at lk1
            rw [List.getElem?_append_right (Nat.le_refl bodyCode.length)] at lk1
            have eqcmd : fn = cmd := Option.some.inj (by
              simpa only [Nat.sub_self, List.cons_append, List.getElem?_cons_zero] using lk1)
            subst cmd
            exact hfn
          · have lk1 := lk
            have hlenFn : (bodyCode ++ [fn]).length ≤ bodyCode.length + 1 := by
              simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
              omega
            rw [List.getElem?_append_right hlenFn] at lk1
            have hidx : bodyCode.length + 1 - (bodyCode ++ [fn]).length = 0 := by
              simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
              omega
            rw [hidx] at lk1
            have eqcmd : Befehl.blockEnde 1 = cmd := Option.some.inj (by
              simpa only [List.cons_append, List.getElem?_cons_zero] using lk1)
            subst cmd
            constructor
            · intro t ht
              cases ht
            · trivial
      have hres := szgDrei (a := p) (b := ft) (c := bodyCode ++ [fn] ++ [Befehl.blockEnde 1])
        (by simpa only [full, List.append_assoc] using hp)
        (by simpa only [full, List.append_assoc] using hft)
        (by simpa only [full, List.append_assoc] using hc)
      simpa only [full, p, ft, fa, fn, endpoints, bodyCode, List.append_assoc,
        List.cons_append, List.nil_append] using hres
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

theorem szgBlock {result before after} (tree : Block result before after) :
    schnittZieleBeschraenkt (block tree).code :=
  match tree with
  | .done => by simp only [block, Fragment.leer]; exact szgNil
  | .step first rest => by
      simpa only [block, Fragment.anhaengen] using szgAppend (szgStmt first) (szgBlock rest)

theorem szgBraced {result before} (tree : BracedBlock result before) :
    schnittZieleBeschraenkt (bracedBlock tree).code :=
  match tree with
  | @BracedBlock.braces _ _ after body => by
      simp only [bracedBlock, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact szgAppend (szgBlock body)
        (szgOhneZiel (Befehl.blockEnde (after.length - before.length))
          (by simp only [schnittSprungZiele, List.not_mem_nil]))

theorem szgArms {result scope allowed labels payloads}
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

end Gabbro.Core.Ast.InternalState
