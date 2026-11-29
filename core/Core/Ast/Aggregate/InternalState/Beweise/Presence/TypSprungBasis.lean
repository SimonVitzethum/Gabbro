/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/TypSprungBasis.lean
  Subject:   Static target scopes of local-free jumps in an elaborated fragment:
             the per-command target list, the scope predicate with an explicit exit
             fallback, and its composition under appending and scope wrapping.
             No definition, model statement or pinned statement is changed here.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.ScopeSpans
public import Core.Ast.Semantik.Elaborierung
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- The executable targets of a command at position `i`, as absolute positions. A
    conditional jump includes its fall-through, and a loop test includes its continue
    edge. Calls, returns and variant selection are not local-free jumps. -/
def typSprungZiele (b : Befehl) (i : Nat) : List Nat :=
  match b with
  | .springe distance => [i + distance]
  | .springeWenn _ _ distance => [i + distance, i + 1]
  | .zurueckSprung distance => [i - distance]
  | .whileTest _ exit _ => [i + exit, i + 1]
  | .forTest exit _ => [i + exit, i + 1]
  | .forNaechster back _ => [i - back]
  | _ => []

/-- The backward-distance condition that makes a target shift with its source. -/
def typRueckDistanz (b : Befehl) (i : Nat) : Prop :=
  match b with
  | .zurueckSprung back => back ≤ i
  | .forNaechster back _ => back ≤ i
  | _ => True

/-- A target list commutes with shifting the source position. -/
theorem typSprungZiele_verschoben {b : Befehl} {i n ziel : Nat}
    (hback : typRueckDistanz b i) (hz : ziel ∈ typSprungZiele b i) :
    n + ziel ∈ typSprungZiele b (n + i) := by
  cases b with
  | springe distance =>
      simp only [typSprungZiele, List.mem_singleton] at hz ⊢
      omega
  | springeWenn src when distance =>
      simp only [typSprungZiele, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hz ⊢
      rcases hz with rfl | rfl <;> omega
  | zurueckSprung distance =>
      simp only [typSprungZiele, List.mem_singleton] at hz ⊢
      subst ziel
      simp only [typRueckDistanz] at hback
      omega
  | whileTest src exit handler =>
      simp only [typSprungZiele, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hz ⊢
      rcases hz with rfl | rfl <;> omega
  | forTest exit handler =>
      simp only [typSprungZiele, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hz ⊢
      rcases hz with rfl | rfl <;> omega
  | forNaechster back index =>
      simp only [typSprungZiele, List.mem_singleton] at hz ⊢
      subst ziel
      simp only [typRueckDistanz] at hback
      omega
  | _ => simp only [typSprungZiele, List.not_mem_nil] at hz

/-- The inverse shift recovers the unshifted target. -/
theorem typSprungZiele_verschoben_zurueck {b : Befehl} {i n ziel : Nat}
    (hback : typRueckDistanz b i) (hz : n + ziel ∈ typSprungZiele b (n + i)) :
    ziel ∈ typSprungZiele b i := by
  cases b with
  | springe distance =>
      simp only [typSprungZiele, List.mem_singleton] at hz ⊢
      omega
  | springeWenn src when distance =>
      simp only [typSprungZiele, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hz ⊢
      rcases hz with h | h <;> omega
  | zurueckSprung distance =>
      simp only [typSprungZiele, List.mem_singleton] at hz ⊢
      simp only [typRueckDistanz] at hback
      rw [Nat.add_sub_assoc hback n] at hz
      exact Nat.add_left_cancel hz
  | whileTest src exit handler =>
      simp only [typSprungZiele, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hz ⊢
      rcases hz with h | h <;> omega
  | forTest exit handler =>
      simp only [typSprungZiele, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hz ⊢
      rcases hz with h | h <;> omega
  | forNaechster back index =>
      simp only [typSprungZiele, List.mem_singleton] at hz ⊢
      simp only [typRueckDistanz] at hback
      rw [Nat.add_sub_assoc hback n] at hz
      exact Nat.add_left_cancel hz
  | _ => simp only [typSprungZiele, List.not_mem_nil] at hz

/-- A shifted target never lies before the shift. -/
theorem typSprungZiele_ge {b : Befehl} {i n ziel : Nat}
    (hback : typRueckDistanz b i) (hz : ziel ∈ typSprungZiele b (n + i)) :
    n ≤ ziel := by
  cases b with
  | springe distance =>
      simp only [typSprungZiele, List.mem_singleton] at hz
      omega
  | springeWenn src when distance =>
      simp only [typSprungZiele, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hz
      rcases hz with h | h <;> omega
  | zurueckSprung distance =>
      simp only [typSprungZiele, List.mem_singleton] at hz
      simp only [typRueckDistanz] at hback
      rw [Nat.add_sub_assoc hback n] at hz
      omega
  | whileTest src exit handler =>
      simp only [typSprungZiele, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hz
      rcases hz with h | h <;> omega
  | forTest exit handler =>
      simp only [typSprungZiele, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hz
      rcases hz with h | h <;> omega
  | forNaechster back index =>
      simp only [typSprungZiele, List.mem_singleton] at hz
      simp only [typRueckDistanz] at hback
      rw [Nat.add_sub_assoc hback n] at hz
      omega
  | _ => simp only [typSprungZiele, List.not_mem_nil] at hz

/-- A jump target carries a scope while the jump itself is inside the fragment. At
    the fragment's end the caller's `exit` stands in for the following scope. -/
def typSprungOKBei (p : Fragment) (exit : Option Scope) : Prop :=
  ∀ i b, p.code[i]? = some b → ∀ ziel ∈ typSprungZiele b i,
    (p.quellScopeAt ziel).or exit = (p.quellScopeAt i).or exit

/-- A fragment whose positions are either all unscoped or all scoped. This is what
    makes the exit fallback of a scope predicate independent of the fragment it is
    composed with: expression code has no scopes at all, a wrapped statement has a
    scope at every instruction. -/
def typSprungKlar (p : Fragment) : Prop := p.quellScopes = [] ∨ ScopesComplete p

theorem typSprungKlar_leer : typSprungKlar Fragment.leer := by
  left
  rfl

theorem typSprungKlar_mitScope (p : Fragment) (scope : Scope) :
    typSprungKlar (p.mitScope scope) := by
  right
  intro j hj
  refine ⟨scope, ?_⟩
  rw [quellScopeAt_mitScope hj]
  rfl

theorem typSprungKlar_anhaengen {a b : Fragment}
    (ha : typSprungKlar a) (hb : typSprungKlar b)
    (hac : ScopesComplete a) (hbc : ScopesComplete b)
    (haBounded : ScopesBounded a) (hbBounded : ScopesBounded b)
    (haEmpty : a.code.length ≠ 0) (hbEmpty : b.code.length ≠ 0) :
    typSprungKlar (a.anhaengen b) := by
  right
  exact scopesComplete_anhaengen hac hbc haBounded hbBounded haEmpty hbEmpty


/-- The property in the whole program: the exit fallback is irrelevant because no
    jump of an elaborated program targets its last position. -/
def typSprungOK (p : Fragment) : Prop := typSprungOKBei p none

/-- Every target stays inside the fragment, and backward jumps do not cross its
    start. -/
def typSprungIntern (p : Fragment) : Prop :=
  ∀ i b, p.code[i]? = some b →
    (∀ ziel ∈ typSprungZiele b i, ziel ≤ p.code.length) ∧ typRueckDistanz b i

/-- No span reaches the position one past the code. -/
theorem quellScopeAt_laenge (p : Fragment) (hp : ScopesBounded p) :
    p.quellScopeAt p.code.length = none := by
  unfold Fragment.quellScopeAt
  cases hfind : p.quellScopes.find?
      (fun (first, past, _) => first ≤ p.code.length && p.code.length < past) with
  | none => simp only [hfind, Option.map_none]
  | some row =>
      have member : row ∈ p.quellScopes := List.mem_of_find?_eq_some hfind
      have bound := hp row member
      have pred := List.find?_some hfind
      have hlt : p.code.length < row.2.1 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at pred
        exact pred.2
      omega

/-- Wrapping fills every uncovered position with the outer scope. -/
theorem quellScopeAt_mitScope {p : Fragment} {scope : Scope} {j : Nat}
    (hj : j < p.code.length) :
    (p.mitScope scope).quellScopeAt j = (p.quellScopeAt j).or (some scope) := by
  let pred := fun (row : Nat × Nat × Scope) => decide (row.1 ≤ j) && decide (j < row.2.1)
  have hpred : pred (0, p.code.length, scope) = true := by
    simp only [pred, Nat.zero_le, hj, decide_true, Bool.and_true]
  unfold Fragment.quellScopeAt
  simp only [Fragment.mitScope]
  change (((p.quellScopes ++ [(0, p.code.length, scope)]).find? pred).map
      (fun row : Nat × Nat × Scope => row.2.2)) =
    (((p.quellScopes.find? pred).map (fun row : Nat × Nat × Scope => row.2.2)).or
      (some scope))
  rw [List.find?_append]
  cases hfind : p.quellScopes.find? pred with
  | none =>
      simp only [Option.none_or, List.find?_cons, hpred, List.find?_nil,
        Option.map_none, Option.map_some]
  | some row =>
      simp only [Option.map_some, Option.some_or]

/-- Appending preserves the scope predicate when the left part's jumps stay in it
    and the right part carries the scope at the boundary. -/
theorem typSprungOKBei_anhaengen {a b : Fragment} {exit : Option Scope}
    (ha : typSprungOKBei a (b.quellScopeAt 0))
    (hb : typSprungOKBei b exit)
    (haint : typSprungIntern a) (hbint : typSprungIntern b)
    (haBounded : ScopesBounded a) (hbBounded : ScopesBounded b)
    (hbne : b.code.length ≠ 0) :
    typSprungOKBei (a.anhaengen b) exit := by
  intro i cmd hmem ziel hz
  have hlen : (a.anhaengen b).code.length = a.code.length + b.code.length := by
    simp only [Fragment.anhaengen, List.length_append]
  by_cases left : i < a.code.length
  · have hmemA : a.code[i]? = some cmd := by
      simpa only [Fragment.anhaengen, List.getElem?_append_left left] using hmem
    obtain ⟨S, hS, hzScope, hzEq⟩ := ha i cmd hmemA ziel hz
    have hzBound := (haint i cmd hmemA).1 ziel hz
    have hqI : (a.anhaengen b).quellScopeAt i = some S := by
      rw [quellScopeAt_anhaengen_links hbBounded left]
      exact hS
    by_cases inside : ziel < a.code.length
    · have hqZ : (a.anhaengen b).quellScopeAt ziel = some S := by
        rw [quellScopeAt_anhaengen_links hbBounded inside]
        rcases hzScope with hzEnd | ⟨T, hT⟩
        · omega
        · rw [hT] at hzEq
          simp only [Option.some_or] at hzEq
          rw [hT]
          exact hzEq
      refine ⟨S, hqI, ?_, ?_⟩
      · right; exact ⟨S, hqZ⟩
      · rw [hqZ]
        rfl
    · have hzEnd : ziel = a.code.length := by omega
      have haLenNone : a.quellScopeAt a.code.length = none := quellScopeAt_laenge a haBounded
      have hbStart : b.quellScopeAt 0 = some S := by
        rw [hzEnd, haLenNone, Option.none_or] at hzEq
        exact hzEq
      have eqs : (a.anhaengen b).quellScopeAt a.code.length = b.quellScopeAt 0 := by
        rw [show a.code.length = a.code.length + 0 by omega]
        exact quellScopeAt_anhaengen_rechts haBounded (by
          simpa only using Nat.zero_lt_of_ne_zero hbne)
      have hqZ : (a.anhaengen b).quellScopeAt ziel = some S := by
        rw [hzEnd, eqs]
        exact hbStart
      refine ⟨S, hqI, ?_, ?_⟩
      · right; exact ⟨S, hqZ⟩
      · rw [hqZ]
        rfl
  · have hge : a.code.length ≤ i := by omega
    let i' := i - a.code.length
    have hiEq : i = a.code.length + i' := by omega
    have hi'lt : i' < b.code.length := by
      have hlenmem := (List.getElem?_eq_some_iff.mp hmem).1
      rw [hlen] at hlenmem
      omega
    have hmemB : b.code[i']? = some cmd := by
      rw [hiEq] at hmem
      have hge' : a.code.length ≤ a.code.length + i' := by omega
      simpa only [i', Fragment.anhaengen, Nat.add_sub_cancel_left,
        List.getElem?_append_right hge'] using hmem
    have hback := (hbint i' cmd hmemB).2
    have hzShifted : ziel ∈ typSprungZiele cmd (a.code.length + i') := by
      simpa only [hiEq] using hz
    have hnle : a.code.length ≤ ziel := typSprungZiele_ge hback hzShifted
    let ziel0 := ziel - a.code.length
    have hz0 : ziel0 ∈ typSprungZiele cmd i' := by
      apply typSprungZiele_verschoben_zurueck hback
      rw [show a.code.length + ziel0 = ziel by exact Nat.add_sub_of_le hnle]
      exact hzShifted
    have hzielEq : ziel = a.code.length + ziel0 := (Nat.add_sub_of_le hnle).symm
    have hqI : (a.anhaengen b).quellScopeAt i = b.quellScopeAt i' := by
      rw [hiEq]
      exact quellScopeAt_anhaengen_rechts haBounded hi'lt
    obtain ⟨S, hS, hzScope, hzEq⟩ := hb i' cmd hmemB ziel0 hz0
    have hqIS : (a.anhaengen b).quellScopeAt i = some S := by rw [hqI]; exact hS
    by_cases inside : ziel0 < b.code.length
    · have hqZ : (a.anhaengen b).quellScopeAt ziel = some S := by
        rw [hzielEq]
        rw [quellScopeAt_anhaengen_rechts haBounded inside]
        rcases hzScope with hzEnd | ⟨T, hT⟩
        · omega
        · rw [hT] at hzEq
          simp only [Option.some_or] at hzEq
          rw [hT]
          exact hzEq
      refine ⟨S, hqIS, ?_, ?_⟩
      · right; exact ⟨S, hqZ⟩
      · rw [hqZ]
        rfl
    · have hzEnd : ziel0 = b.code.length := by
        have bound := (hbint i' cmd hmemB).1 ziel0 hz0
        omega
      have hbLenNone : b.quellScopeAt b.code.length = none := quellScopeAt_laenge b hbBounded
      have hbEndNone : b.quellScopeAt ziel0 = none := by
        rw [hzEnd]
        exact hbLenNone
      have hexit : exit = some S := by
        rw [hbEndNone, Option.none_or] at hzEq
        exact hzEq
      have hcombinedNone :
          (a.anhaengen b).quellScopeAt (a.code.length + b.code.length) = none := by
        rw [← hlen]
        exact quellScopeAt_laenge (a.anhaengen b) (scopesBounded_anhaengen haBounded hbBounded)
      refine ⟨S, hqIS, ?_, ?_⟩
      · left
        rw [hzielEq, hzEnd, hlen]
      · rw [hzielEq, hzEnd, hcombinedNone, Option.none_or]
        exact hexit

/-- Backward-distance and target bounds survive appending. -/
theorem typSprungIntern_anhaengen {a b : Fragment}
    (ha : typSprungIntern a) (hb : typSprungIntern b) : typSprungIntern (a.anhaengen b) := by
  intro i cmd hmem
  by_cases left : i < a.code.length
  · have hmemA : a.code[i]? = some cmd := by
      simpa only [Fragment.anhaengen, List.getElem?_append_left left] using hmem
    obtain ⟨hzBound, hback⟩ := ha i cmd hmemA
    refine ⟨?_, hback⟩
    intro ziel hz
    have bound := hzBound ziel hz
    simp only [Fragment.anhaengen, List.length_append]
    exact Nat.le_trans bound (Nat.le_add_right _ _)
  · have hge : a.code.length ≤ i := by omega
    let i' := i - a.code.length
    have hiEq : i = a.code.length + i' := by omega
    have hmemB : b.code[i']? = some cmd := by
      rw [hiEq] at hmem
      have hge' : a.code.length ≤ a.code.length + i' := by omega
      simpa only [i', Fragment.anhaengen, Nat.add_sub_cancel_left,
        List.getElem?_append_right hge'] using hmem
    obtain ⟨hzBound, hback⟩ := hb i' cmd hmemB
    refine ⟨?_, ?_⟩
    · intro ziel hz
      have hzShifted : ziel ∈ typSprungZiele cmd (a.code.length + i') := by
        simpa only [hiEq] using hz
      have hnle : a.code.length ≤ ziel := typSprungZiele_ge hback hzShifted
      let ziel0 := ziel - a.code.length
      have hz0 : ziel0 ∈ typSprungZiele cmd i' := by
        apply typSprungZiele_verschoben_zurueck hback
        rw [show a.code.length + ziel0 = ziel by exact Nat.add_sub_of_le hnle]
        exact hzShifted
      have bound := hzBound ziel0 hz0
      simp only [Fragment.anhaengen, List.length_append]
      omega
    · cases cmd with
      | zurueckSprung back =>
          simp only [typRueckDistanz] at hback ⊢
          omega
      | forNaechster back index =>
          simp only [typRueckDistanz] at hback ⊢
          omega
      | _ => exact hback

/-- Wrapping a fragment in an outer scope preserves the predicate when the caller
    supplies that scope as the exit fallback. -/
theorem typSprungOKBei_mitScope {p : Fragment} {scope : Scope}
    (hp : typSprungOKBei p (some scope)) (haint : typSprungIntern p)
    (hpBounded : ScopesBounded p) :
    typSprungOKBei (p.mitScope scope) (some scope) := by
  intro i cmd hmem ziel hz
  simp only [Fragment.mitScope_code] at hmem
  obtain ⟨S, hS, hzScope, hzEq⟩ := hp i cmd hmem ziel hz
  have hzBound := (haint i cmd hmem).1 ziel hz
  have hiLt : i < p.code.length := (List.getElem?_eq_some_iff.mp hmem).1
  have hqI : (p.mitScope scope).quellScopeAt i = some S := by
    rw [quellScopeAt_mitScope hiLt]
    rw [hS]
    rfl
  by_cases inside : ziel < p.code.length
  · have hqZ : (p.mitScope scope).quellScopeAt ziel = some S := by
      rw [quellScopeAt_mitScope inside]
      rcases hzScope with hzEnd | ⟨T, hT⟩
      · omega
      · rw [hT] at hzEq
        simp only [Option.some_or] at hzEq
        rw [hT]
        simp only [Option.some_or]
        exact hzEq
    refine ⟨S, hqI, ?_, ?_⟩
    · right; exact ⟨S, hqZ⟩
    · rw [hqZ]
      rfl
  · have hzEnd : ziel = p.code.length := by omega
    have hlenNone : p.quellScopeAt p.code.length = none := quellScopeAt_laenge p hpBounded
    rw [hzEnd, hlenNone, Option.none_or] at hzEq
    refine ⟨S, hqI, ?_, ?_⟩
    · left
      rw [hzEnd]
      simp only [Fragment.mitScope_code]
    · rw [hzEnd]
      rw [← show (p.mitScope scope).code.length = p.code.length by
        simp only [Fragment.mitScope_code]]
      rw [quellScopeAt_laenge (p.mitScope scope) (scopesBounded_mitScope p scope hpBounded)]
      exact hzEq

/-- `mitGrenzen` only adds an outer scope and changes bookkeeping fields. -/
theorem typSprungOKBei_mitGrenzen {p : Fragment} {before after : Scope}
    (hp : typSprungOKBei p (some before)) (haint : typSprungIntern p)
    (hpBounded : ScopesBounded p) :
    typSprungOKBei (p.mitGrenzen before after) (some before) := by
  unfold Fragment.mitGrenzen
  exact typSprungOKBei_mitScope hp haint hpBounded

theorem typSprungIntern_mitScope {p : Fragment} {scope : Scope} (hp : typSprungIntern p) :
    typSprungIntern (p.mitScope scope) := by
  intro i cmd hmem
  apply hp i cmd
  simpa only [Fragment.mitScope_code] using hmem

theorem typSprungIntern_mitGrenzen {p : Fragment} {before after : Scope}
    (hp : typSprungIntern p) : typSprungIntern (p.mitGrenzen before after) := by
  intro i cmd hmem
  apply hp i cmd
  simpa only [Fragment.mitGrenzen_code] using hmem

/-- Reassociation changes neither code nor source scopes. -/
theorem quellScopes_anhaengen_assoc (a b c : Fragment) :
    ((a.anhaengen b).anhaengen c).quellScopes =
      (a.anhaengen (b.anhaengen c)).quellScopes := by
  simp only [Fragment.anhaengen, List.length_append, List.append_assoc, List.map_append,
    List.map_map, Function.comp_def, Nat.add_assoc]

theorem code_anhaengen_assoc (a b c : Fragment) :
    ((a.anhaengen b).anhaengen c).code.length =
      (a.anhaengen (b.anhaengen c)).code.length := by
  simp only [Fragment.anhaengen, List.length_append, List.append_assoc]

theorem quellScopeAt_anhaengen_assoc (a b c : Fragment) (j : Nat) :
    ((a.anhaengen b).anhaengen c).quellScopeAt j =
      (a.anhaengen (b.anhaengen c)).quellScopeAt j := by
  unfold Fragment.quellScopeAt
  rw [quellScopes_anhaengen_assoc]

/-- The scope predicate is invariant under reassociation of appends. -/
theorem typSprungOKBei_anhaengen_assoc {a b c : Fragment} {exit : Option Scope}
    (h : typSprungOKBei (a.anhaengen (b.anhaengen c)) exit) :
    typSprungOKBei ((a.anhaengen b).anhaengen c) exit := by
  intro i cmd hmem ziel hz
  have hmem' : (a.anhaengen (b.anhaengen c)).code[i]? = some cmd := by
    simpa only [Fragment.anhaengen, List.append_assoc] using hmem
  obtain ⟨S, hS, hzScope, hzEq⟩ := h i cmd hmem' ziel hz
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [quellScopeAt_anhaengen_assoc]
    exact hS
  · rcases hzScope with hzEnd | ⟨T, hT⟩
    · left
      rw [code_anhaengen_assoc]
      exact hzEnd
    · right
      refine ⟨T, ?_⟩
      rw [quellScopeAt_anhaengen_assoc]
      exact hT
  · rw [quellScopeAt_anhaengen_assoc a b c ziel]
    exact hzEq

theorem typSprungIntern_anhaengen_assoc {a b c : Fragment}
    (h : typSprungIntern (a.anhaengen (b.anhaengen c))) :
    typSprungIntern ((a.anhaengen b).anhaengen c) := by
  intro i cmd hmem
  obtain ⟨hzBound, hback⟩ := h i cmd (by
    simpa only [Fragment.anhaengen, List.append_assoc] using hmem)
  refine ⟨?_, hback⟩
  intro ziel hz
  rw [code_anhaengen_assoc]
  exact hzBound ziel hz

end Gabbro.Core.Ast.InternalState
