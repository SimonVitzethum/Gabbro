/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/SprungzielBeschraenktAnweisung.lean
  Subject:   Static jump targets of statement, block, braced-block and arm code.
              Every target stays inside the emitting code and every back edge is
              valid at its own position; targets are positive. No definition,
              model or pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SprungzielBeschraenktProgramm
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- Bounded targets, valid back edges, and positive targets. -/
def szGut (code : List Befehl) : Prop :=
  schnittZieleBeschraenkt code ∧
    ∀ i b, code[i]? = some b → ∀ t ∈ schnittSprungZiele b i, 0 < t

private theorem szgNil : szGut [] := by
  constructor
  · exact schnittZieleBeschraenkt.nil
  · intro i b lookup
    simp only [List.getElem?_nil, reduceCtorEq] at lookup

private theorem szgOhneZiel (b : Befehl) (h : schnittSprungZiele b 0 = []) : szGut [b] := by
  constructor
  · exact schnittZieleBeschraenkt.ohneZiel b h
  · intro i cmd lookup t ht
    cases i with
    | zero =>
        have eq : b = cmd := Option.some.inj (by simpa using lookup)
        subst cmd
        rw [h] at ht
        cases ht
    | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at lookup

private theorem szgAppend {a b : List Befehl} (ha : szGut a) (hb : szGut b) : szGut (a ++ b) := by
  constructor
  · exact schnittZieleBeschraenkt.append ha.1 hb.1
  · intro i cmd lookup t ht
    by_cases inside : i < a.length
    · exact ha.2 i cmd ((List.getElem?_append_left inside).symm.trans lookup) t ht
    · have inB : b[i - a.length]? = some cmd := by
        rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at lookup
        exact lookup
      have hback := (hb.1 (i - a.length) cmd inB).2
      have iEq : i = a.length + (i - a.length) := by omega
      have hge : a.length ≤ t := schnittSprungZiele_ge hback (iEq ▸ ht)
      by_cases hposA : 0 < a.length
      · omega
      · have aNil : a = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hposA)
        subst a
        simpa only [List.nil_append, Nat.zero_sub] using hb.2 (i - 0) cmd inB t ht

/-- One command with a jump inside a non-empty surrounding prefix. -/
private theorem szgKontext {a c : List Befehl} {b : Befehl}
    (ha : szGut a) (haPos : 0 < a.length) (hc : szGut c)
    (hziele : ∀ t ∈ schnittSprungZiele b a.length, t ≤ (a ++ [b] ++ c).length)
    (hback : schnittRueckDistanz b a.length) : szGut (a ++ [b] ++ c) := by
  constructor
  · intro i cmd lookup
    by_cases hL : i < a.length
    · have inA : a[i]? = some cmd := by
        have lookup' : (a ++ ([b] ++ c))[i]? = some cmd := by
          simpa only [List.append_assoc] using lookup
        exact (List.getElem?_append_left hL).symm.trans lookup'
      obtain ⟨boundA, backA⟩ := ha.1 i cmd inA
      refine ⟨?_, backA⟩
      intro t ht
      have le := boundA t ht
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
      omega
    · have hiGe : a.length ≤ i := Nat.le_of_not_gt hL
      by_cases hEq : i = a.length
      · subst i
        have eqcmd : cmd = b := Option.some.inj (by
          simpa only [List.append_assoc, List.length_append, List.length_cons,
            List.length_nil, Nat.add_zero] using lookup)
        subst cmd
        exact ⟨hziele, hback⟩
      · have hiGe' : a.length + 1 ≤ i := by omega
        let j := i - (a.length + 1)
        have inC : c[j]? = some cmd := by
          rw [List.getElem?_append_right hiGe'] at lookup
          simpa only [j, List.length_append, List.length_cons, List.length_nil, Nat.add_zero] using lookup
        obtain ⟨boundC, backC⟩ := hc.1 j cmd inC
        have iEq : i = a.length + 1 + j := by omega
        have backCombined : schnittRueckDistanz cmd i := by
          rw [iEq]
          exact schnittRueckDistanz_add backC (a.length + 1)
        refine ⟨?_, backCombined⟩
        intro t ht
        have ht' : t ∈ schnittSprungZiele cmd (a.length + 1 + j) := iEq ▸ ht
        have hge : a.length + 1 ≤ t :=
          schnittSprungZiele_ge (schnittRueckDistanz_add backC (a.length + 1)) ht'
        have ht0 : t - (a.length + 1) ∈ schnittSprungZiele cmd j := by
          apply schnittSprungZiele_verschoben_zurueck backC
          rw [Nat.add_sub_of_le hge]
          exact ht'
        have le0 := boundC (t - (a.length + 1)) ht0
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
        omega
  · intro i cmd lookup t ht
    by_cases hL : i < a.length
    · exact ha.2 i cmd ((List.getElem?_append_left hL).symm.trans
        (by simpa only [List.append_assoc] using lookup)) t ht
    · have hiGe : a.length ≤ i := Nat.le_of_not_gt hL
      by_cases hEq : i = a.length
      · subst i
        have eqcmd : cmd = b := Option.some.inj (by
          simpa only [List.append_assoc, List.length_append, List.length_cons,
            List.length_nil, Nat.add_zero] using lookup)
        subst cmd
        have hge : a.length ≤ t := schnittSprungZiele_ge hback ht
        omega
      · have hiGe' : a.length + 1 ≤ i := by omega
        let j := i - (a.length + 1)
        have inC : c[j]? = some cmd := by
          rw [List.getElem?_append_right hiGe'] at lookup
          simpa only [j, List.length_append, List.length_cons, List.length_nil, Nat.add_zero] using lookup
        have hback := (hc.1 j cmd inC).2
        have iEq : i = a.length + 1 + j := by omega
        have ht' : t ∈ schnittSprungZiele cmd (a.length + 1 + j) := iEq ▸ ht
        have hge : a.length + 1 ≤ t :=
          schnittSprungZiele_ge (schnittRueckDistanz_add hback (a.length + 1)) ht'
        omega

private theorem szgExprPositiv (slot : Nat) (e : Expr scope type) : 0 < (expr slot e).code.length := by
  cases e <;> simp only [expr, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
    List.length_append, List.length_cons, List.length_nil] <;> omega

private theorem szgExpr (slot : Nat) (e : Expr scope type) : szGut (expr slot e).code := by
  constructor
  · exact expr_zieleBeschraenkt slot e
  · intro i b lookup t ht
    obtain ⟨before, after, S, τ, e', slot', layout, eq⟩ :=
      expr_endetAnGrenze slot e i b lookup t ht
    rw [eq]
    have hpos := szgExprPositiv slot' e'
    simp only [List.length_append]
    omega

private theorem szgArgs (slot : Nat) (args : List (TypedExpr scope)) :
    szGut (argsCode slot args).code := by
  induction args generalizing slot with
  | nil => simpa only [argsCode, Fragment.leer] using szgNil
  | cons arg args ih =>
      simp only [argsCode, Fragment.anhaengen]
      exact szgAppend (szgExpr slot arg.2) (ih (slot + 1))

private theorem szgOptionOperand (slot : Nat) (value : OptionInitializer scope count) :
    szGut (optionOperand slot value).code := by
  cases value with
  | absent => simpa only [optionOperand, Fragment.leer] using szgNil
  | present value _ => simpa only [optionOperand] using szgExpr slot value

private theorem szgOptionInstruction (slot : Nat) (value : OptionInitializer scope count) :
    szGut [optionInstruction slot value] := by
  apply szgOhneZiel
  cases value <;>
    simp only [optionInstruction, schnittSprungZiele, List.not_mem_nil]

private theorem szgOption (slot : Nat) (value : OptionInitializer scope count) :
    szGut (optionCode slot value).code := by
  simp only [optionCode, Fragment.anhaengen]
  exact szgAppend (szgOptionOperand slot value) (szgOptionInstruction slot value)

private theorem szgAccess (form : Access before after) : szGut (accessCode form).code := by
  cases form <;>
    simp only [accessCode, Fragment.anhaengen, Fragment.einzel]
  all_goals
    repeat' first
      | exact szgNil
      | exact szgExpr _ _
      | apply szgAppend
      | apply szgOhneZiel
        simp only [schnittSprungZiele, List.not_mem_nil]

private theorem szgNarrowFailure (failure : NarrowFailure result scope) :
    szGut (narrowFailureCode failure).code := by
  cases failure with
  | void _ => simpa only [narrowFailureCode, Fragment.einzel] using
      szgOhneZiel Befehl.rueckVoid (by simp only [schnittSprungZiele, List.not_mem_nil])
  | value payload _ =>
      simp only [narrowFailureCode, Fragment.anhaengen, Fragment.einzel]
      exact szgAppend (szgExpr 0 payload)
        (szgOhneZiel (Befehl.zurueck 0 _) (by simp only [schnittSprungZiele, List.not_mem_nil]))

private theorem szgLesen (source : Nat) : szGut [Befehl.lesen 2 source] := by
  apply szgOhneZiel
  simp only [schnittSprungZiele, List.not_mem_nil]

private theorem szgSigned (value : Int) : szGut [signedLiteral 1 value] := by
  cases value <;> simp only [signedLiteral] <;>
    apply szgOhneZiel <;> simp only [schnittSprungZiele, List.not_mem_nil]

private theorem szgVergleichen (op : Compare) : szGut [Befehl.vergleichen op 1] := by
  apply szgOhneZiel
  simp only [schnittSprungZiele, List.not_mem_nil]

private theorem szgNarrowTest (source : Nat) (lower upper : Int) (failureLength : Nat) :
    szGut (narrowTest source lower upper failureLength) := by
  let a1 : List Befehl := [Befehl.lesen 2 source]
  let a2 : List Befehl := a1 ++ [signedLiteral 1 lower]
  let a3 : List Befehl := a2 ++ [Befehl.vergleichen .le 1]
  let a4 : List Befehl := a3 ++ [Befehl.springeWenn 1 false 5]
  let a5 : List Befehl := a4 ++ [signedLiteral 1 upper]
  let a6 : List Befehl := a5 ++ [Befehl.vergleichen .lt 1]
  let a7 : List Befehl := a6 ++ [Befehl.springeWenn 1 true 2]
  let a8 : List Befehl := a7 ++ [Befehl.springe (failureLength + 1)]
  have h1 : szGut a1 := by dsimp only [a1]; exact szgLesen
  have h2 : szGut a2 := by dsimp only [a2]; exact szgAppend h1 (szgSigned lower)
  have h3 : szGut a3 := by dsimp only [a3]; exact szgAppend h2 (szgVergleichen .le)
  have h4 : szGut a4 := by
    dsimp only [a4]
    apply szgKontext h3 (by dsimp only [a3, a2, a1]; simp only [List.length_append,
      List.length_cons, List.length_nil, Nat.add_zero]; omega) szgNil
    · intro t ht
      simp only [schnittSprungZiele, List.mem_singleton] at ht
      subst t
      dsimp only [a3, a2, a1]
      simp only [List.length_append, List.length_cons, List.length_nil,
        Nat.add_zero]
      omega
    · simp only [schnittRueckDistanz]
  have h5 : szGut a5 := by dsimp only [a5]; exact szgAppend h4 (szgSigned upper)
  have h6 : szGut a6 := by dsimp only [a6]; exact szgAppend h5 (szgVergleichen .lt)
  have h7 : szGut a7 := by
    dsimp only [a7]
    apply szgKontext h6 (by dsimp only [a6, a5, a4, a3, a2, a1]; simp only
      [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]; omega) szgNil
    · intro t ht
      simp only [schnittSprungZiele, List.mem_singleton] at ht
      subst t
      dsimp only [a6, a5, a4, a3, a2, a1]
      simp only [List.length_append, List.length_cons, List.length_nil,
        Nat.add_zero]
      omega
    · simp only [schnittRueckDistanz]
  have h8 : szGut a8 := by
    dsimp only [a8]
    apply szgKontext h7 (by dsimp only [a7, a6, a5, a4, a3, a2, a1]; simp only
      [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]; omega) szgNil
    · intro t ht
      simp only [schnittSprungZiele, List.mem_singleton] at ht
      subst t
      dsimp only [a7, a6, a5, a4, a3, a2, a1]
      simp only [List.length_append, List.length_cons, List.length_nil,
        Nat.add_zero]
      omega
    · simp only [schnittRueckDistanz]
  simpa only [a8, a7, a6, a5, a4, a3, a2, a1, narrowTest] using h8

private theorem szgNarrow (source lower upper failure) :
    szGut (narrowCode source lower upper failure).code := by
  dsimp only [narrowCode]
  let fb := (narrowFailureCode failure).code
  have ht : szGut (narrowTest source lower upper fb.length) := szgNarrowTest _ _ _ _
  have htf : szGut ((narrowTest source lower upper fb.length) ++ fb) :=
    szgAppend ht (szgNarrowFailure failure)
  simpa only [Fragment.anhaengen, Fragment.einzel] using
    szgAppend htf (szgOhneZiel (Befehl.bindeWert 2 _ false)
      (by simp only [schnittSprungZiele, List.not_mem_nil]))

private theorem szgRelease (channel source : Nat) (secret : Bool) (projection : ReleaseProjektion) :
    szGut (releaseFragment channel source secret projection).code := by
  simp only [releaseFragment, Fragment.einzel]
  apply szgOhneZiel
  simp only [schnittSprungZiele, List.not_mem_nil]

end Gabbro.Core.Ast.InternalState
