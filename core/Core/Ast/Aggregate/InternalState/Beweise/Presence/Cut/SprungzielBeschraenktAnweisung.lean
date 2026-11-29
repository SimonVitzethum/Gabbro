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

end Gabbro.Core.Ast.InternalState
