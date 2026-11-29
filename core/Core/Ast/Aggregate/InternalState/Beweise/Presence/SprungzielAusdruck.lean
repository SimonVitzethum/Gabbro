/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/SprungzielAusdruck.lean
  Subject:   Static jump targets of emitted code. Every jump instruction of an
             expression's code targets the end of some expression span, never a
             strictly interior position; `.logic` is its internal forward jump.
             No definition, model or pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypHerkunftCode
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- The executable targets of a command at position `i`, as absolute positions.
    A conditional jump includes its fall-through and a loop test its continue
    edge; a call contributes its return position. -/
def schnittSprungZiele (b : Befehl) (i : Nat) : List Nat :=
  match b with
  | .springe distance => [i + distance]
  | .springeWenn _ _ distance => [i + distance, i + 1]
  | .zurueckSprung distance => [i - distance]
  | .whileTest _ exit _ => [i + exit, i + 1]
  | .forTest exit _ => [i + exit, i + 1]
  | .forNaechster back _ => [i - back]
  | .waehleVariante _ _ _ _ branches => branches.map (fun (offset, _) => i + offset)
  | .rufe .. => [i + 1]
  | _ => []

/-- The backward-distance condition that lets a target shift with its source. -/
def schnittRueckDistanz (b : Befehl) (i : Nat) : Prop :=
  match b with
  | .zurueckSprung back => back ≤ i
  | .forNaechster back _ => back ≤ i
  | _ => True

/-- A shifted target never lies before the shift. -/
theorem schnittSprungZiele_ge {b : Befehl} {i n t : Nat}
    (hback : schnittRueckDistanz b i) (ht : t ∈ schnittSprungZiele b (n + i)) :
    n ≤ t := by
  cases b
  case springe distance =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht
      omega
  case springeWenn src when distance =>
      simp only [schnittSprungZiele, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at ht
      rcases ht with h | h <;> omega
  case zurueckSprung distance =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht
      simp only [schnittRueckDistanz] at hback
      rw [Nat.add_sub_assoc hback n] at ht
      omega
  case whileTest src exit handler =>
      simp only [schnittSprungZiele, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at ht
      rcases ht with h | h <;> omega
  case forTest exit handler =>
      simp only [schnittSprungZiele, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at ht
      rcases ht with h | h <;> omega
  case forNaechster back index =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht
      simp only [schnittRueckDistanz] at hback
      rw [Nat.add_sub_assoc hback n] at ht
      omega
  case waehleVariante src name labels cs branches =>
      simp only [schnittSprungZiele, List.mem_map] at ht
      obtain ⟨⟨offset, bind⟩, mem, eq⟩ := ht
      omega
  case rufe name args bind =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht
      omega
  all_goals simp only [schnittSprungZiele, List.not_mem_nil] at ht

/-- A target list commutes with shifting the source position. -/
theorem schnittSprungZiele_verschoben {b : Befehl} {i n t : Nat}
    (hback : schnittRueckDistanz b i) (ht : t ∈ schnittSprungZiele b i) :
    n + t ∈ schnittSprungZiele b (n + i) := by
  cases b
  case springe distance =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      omega
  case springeWenn src when distance =>
      simp only [schnittSprungZiele, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at ht ⊢
      rcases ht with rfl | rfl <;> omega
  case zurueckSprung distance =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      subst t
      simp only [schnittRueckDistanz] at hback
      omega
  case whileTest src exit handler =>
      simp only [schnittSprungZiele, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at ht ⊢
      rcases ht with rfl | rfl <;> omega
  case forTest exit handler =>
      simp only [schnittSprungZiele, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at ht ⊢
      rcases ht with rfl | rfl <;> omega
  case forNaechster back index =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      subst t
      simp only [schnittRueckDistanz] at hback
      omega
  case waehleVariante src name labels cs branches =>
      simp only [schnittSprungZiele, List.mem_map] at ht ⊢
      obtain ⟨⟨offset, bind⟩, mem, rfl⟩ := ht
      exact ⟨⟨offset, bind⟩, mem, by omega⟩
  case rufe name args bind =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      omega
  all_goals simp only [schnittSprungZiele, List.not_mem_nil] at ht

/-- The inverse shift recovers the unshifted target. -/
theorem schnittSprungZiele_verschoben_zurueck {b : Befehl} {i n t : Nat}
    (hback : schnittRueckDistanz b i) (ht : n + t ∈ schnittSprungZiele b (n + i)) :
    t ∈ schnittSprungZiele b i := by
  cases b
  case springe distance =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      omega
  case springeWenn src when distance =>
      simp only [schnittSprungZiele, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at ht ⊢
      rcases ht with h | h <;> omega
  case zurueckSprung distance =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      simp only [schnittRueckDistanz] at hback
      rw [Nat.add_sub_assoc hback n] at ht
      exact Nat.add_left_cancel ht
  case whileTest src exit handler =>
      simp only [schnittSprungZiele, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at ht ⊢
      rcases ht with h | h <;> omega
  case forTest exit handler =>
      simp only [schnittSprungZiele, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at ht ⊢
      rcases ht with h | h <;> omega
  case forNaechster back index =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      simp only [schnittRueckDistanz] at hback
      rw [Nat.add_sub_assoc hback n] at ht
      exact Nat.add_left_cancel ht
  case waehleVariante src name labels cs branches =>
      simp only [schnittSprungZiele, List.mem_map] at ht ⊢
      obtain ⟨⟨offset, bind⟩, mem, eq⟩ := ht
      exact ⟨(offset, bind), mem, Nat.add_left_cancel eq⟩
  case rufe name args bind =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      omega
  all_goals simp only [schnittSprungZiele, List.not_mem_nil] at ht

/-- A valid back edge stays valid after its source is shifted right. -/
theorem schnittRueckDistanz_add (h : schnittRueckDistanz b i) (n : Nat) :
    schnittRueckDistanz b (n + i) := by
  cases b
  case zurueckSprung back =>
      simp only [schnittRueckDistanz] at h ⊢
      omega
  case forNaechster back index =>
      simp only [schnittRueckDistanz] at h ⊢
      omega
  all_goals simp only [schnittRueckDistanz]

/-- Every target stays inside the code and every back edge is valid. -/
def schnittZieleBeschraenkt (code : List Befehl) : Prop :=
  ∀ i b, code[i]? = some b →
    (∀ t ∈ schnittSprungZiele b i, t ≤ code.length) ∧ schnittRueckDistanz b i

/-- Every jump target of an expression's code is the end of an expression span. -/
def schnittEndetAnGrenze (code : List Befehl) : Prop :=
  ∀ i b, code[i]? = some b → ∀ t ∈ schnittSprungZiele b i,
    ∃ (before after : List Befehl) (S : Scope) (τ : Ty .value) (e : Expr S τ) (slot : Nat),
      code = before ++ (expr slot e).code ++ after ∧
      t = before.length + (expr slot e).code.length

/-- The two local properties of expression code, carried together. -/
def schnittAusdruckGut (code : List Befehl) : Prop :=
  schnittZieleBeschraenkt code ∧ schnittEndetAnGrenze code

theorem schnittAusdruckGut.leer : schnittAusdruckGut [] := by
  constructor
  · intro i b lookup
    simp only [List.getElem?_nil, reduceCtorEq] at lookup
  · intro i b lookup
    simp only [List.getElem?_nil, reduceCtorEq] at lookup

private theorem schnittAusdruckGut.ohneZiel (b : Befehl)
    (h : schnittSprungZiele b 0 = []) : schnittAusdruckGut [b] := by
  constructor
  · intro j cmd lookup t ht
    cases j with
    | zero =>
        have eq : b = cmd := Option.some.inj (by simpa using lookup)
        subst cmd
        rw [h] at ht
        cases ht
    | succ j => simp only [List.getElem?_cons_succ, List.getElem?_nil,
        reduceCtorEq] at lookup
  · intro j cmd lookup t ht
    cases j with
    | zero =>
        have eq : b = cmd := Option.some.inj (by simpa using lookup)
        subst cmd
        rw [h] at ht
        cases ht
    | succ j => simp only [List.getElem?_cons_succ, List.getElem?_nil,
        reduceCtorEq] at lookup

theorem schnittAusdruckGut.append {a b : List Befehl}
    (ha : schnittAusdruckGut a) (hb : schnittAusdruckGut b) :
    schnittAusdruckGut (a ++ b) := by
  rcases ha with ⟨haBound, haEnd⟩
  rcases hb with ⟨hbBound, hbEnd⟩
  constructor
  · intro i cmd lookup
    by_cases left : i < a.length
    · have inA : a[i]? = some cmd := (List.getElem?_append_left left).symm.trans lookup
      obtain ⟨boundA, backA⟩ := haBound i cmd inA
      refine ⟨?_, backA⟩
      intro t ht
      have le := boundA t ht
      simp only [List.length_append]
      omega
    · have iEq : i = a.length + (i - a.length) := by omega
      have inB : b[i - a.length]? = some cmd := by
        rw [List.getElem?_append_right (Nat.le_of_not_gt left)] at lookup
        exact lookup
      obtain ⟨boundB, backB⟩ := hbBound (i - a.length) cmd inB
      have backCombined : schnittRueckDistanz cmd i := by
        simpa only [iEq] using schnittRueckDistanz_add backB a.length
      refine ⟨?_, backCombined⟩
      intro t ht
      have hge : a.length ≤ t := by
        apply schnittSprungZiele_ge backB
        (iEq ▸ ht)
      have ht0 : t - a.length ∈ schnittSprungZiele cmd (i - a.length) := by
        apply schnittSprungZiele_verschoben_zurueck backB
        rw [Nat.add_sub_of_le hge]
        (iEq ▸ ht)
      have le0 := boundB (t - a.length) ht0
      have eqt : t = a.length + (t - a.length) := (Nat.add_sub_of_le hge).symm
      simp only [List.length_append]
      omega
  · intro i cmd lookup t ht
    by_cases left : i < a.length
    · have inA : a[i]? = some cmd := (List.getElem?_append_left left).symm.trans lookup
      obtain ⟨before, after, S, τ, e, slot, layout, eq⟩ := haEnd i cmd inA t ht
      refine ⟨before, after ++ b, S, τ, e, slot, ?_, eq⟩
      rw [layout]
      simp only [List.append_assoc]
    · have iEq : i = a.length + (i - a.length) := by omega
      have inB : b[i - a.length]? = some cmd := by
        rw [List.getElem?_append_right (Nat.le_of_not_gt left)] at lookup
        exact lookup
      have backB := (hbBound (i - a.length) cmd inB).2
      have hge : a.length ≤ t := by
        apply schnittSprungZiele_ge backB
        (iEq ▸ ht)
      have ht0 : t - a.length ∈ schnittSprungZiele cmd (i - a.length) := by
        apply schnittSprungZiele_verschoben_zurueck backB
        rw [Nat.add_sub_of_le hge]
        (iEq ▸ ht)
      obtain ⟨before, after, S, τ, e, slot, layout, eq⟩ :=
        hbEnd (i - a.length) cmd inB (t - a.length) ht0
      refine ⟨a ++ before, after, S, τ, e, slot, ?_, ?_⟩
      · rw [layout]
        simp only [List.append_assoc]
      · simp only [List.length_append]
        omega

/-- The one jump an expression emits: the short-circuit edge of `.logic`. Its
    taken target is the end of the whole expression, its fall-through the end of
    the left operand, both expression boundaries. -/
private theorem schnittAusdruckGut.logic (slot : Nat) (op : Logic)
    (left right : Expr scope .bool)
    (hl : schnittAusdruckGut (expr slot left).code)
    (hr : schnittAusdruckGut (expr slot right).code) :
    schnittAusdruckGut
      ((expr slot left).code ++
        [.springeWenn slot op.skips ((expr slot right).code.length + 1)] ++
        (expr slot right).code) := by
  let L := (expr slot left).code.length
  let R := (expr slot right).code.length
  let sw : Befehl := .springeWenn slot op.skips (R + 1)
  have hl' := hl
  have hr' := hr
  rcases hl' with ⟨hlBound, hlEnd⟩
  rcases hr' with ⟨hrBound, hrEnd⟩
  constructor
  · intro i b lookup
    by_cases hL : i < L
    · have inL : (expr slot left).code[i]? = some b := by
        simpa only [L, List.getElem?_append_left hL] using lookup
      obtain ⟨boundL, backL⟩ := hlBound i b inL
      refine ⟨?_, backL⟩
      intro t ht
      have le := boundL t ht
      simp only [List.length_append, List.length_cons, List.length_nil,
        Nat.zero_add, Nat.add_zero, L, R]
      omega
    · have hiL : L ≤ i := by omega
      by_cases hSw : i = L
      · subst i
        have eqb : b = sw := by
          simpa only [L, sw, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero] using lookup
        subst b
        refine ⟨?_, ?_⟩
        · intro t ht
          simp only [sw, schnittSprungZiele, List.mem_cons, List.mem_singleton,
            List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;>
            simp only [List.length_append, List.length_cons, List.length_nil,
              Nat.zero_add, Nat.add_zero, L, R] <;> omega
        · simp only [sw, schnittRueckDistanz]
      · have hiSw : L + 1 ≤ i := by omega
        have jEq : i = L + 1 + (i - (L + 1)) := by omega
        have inR : (expr slot right).code[i - (L + 1)]? = some b := by
          rw [jEq] at lookup
          simpa only [List.append_assoc, L, R, List.getElem?_append_right
            (Nat.le_add_right _ _), Nat.add_sub_cancel_left] using lookup
        obtain ⟨boundR, backR⟩ := hrBound (i - (L + 1)) b inR
        have backCombined : schnittRueckDistanz b i := by
          simpa only [jEq] using schnittRueckDistanz_add backR (L + 1)
        refine ⟨?_, backCombined⟩
        intro t ht
        have hge : L + 1 ≤ t := by
          apply schnittSprungZiele_ge backR
          simpa only [jEq] using ht
        have ht0 : t - (L + 1) ∈ schnittSprungZiele b (i - (L + 1)) := by
          apply schnittSprungZiele_verschoben_zurueck backR
          rw [Nat.add_sub_of_le hge]
          simpa only [jEq] using ht
        have le0 := boundR (t - (L + 1)) ht0
        simp only [List.length_append, List.length_cons, List.length_nil,
          Nat.zero_add, Nat.add_zero, L, R]
        omega
  · intro i b lookup t ht
    by_cases hL : i < L
    · have inL : (expr slot left).code[i]? = some b := by
        simpa only [L, List.getElem?_append_left hL] using lookup
      obtain ⟨before, after, S, τ, e, slot', layout, eq⟩ := hlEnd i b inL t ht
      refine ⟨before, after ++ [sw] ++ (expr slot right).code, S, τ, e, slot', ?_, eq⟩
      rw [layout]
      simp only [List.append_assoc]
    · have hiL : L ≤ i := by omega
      by_cases hSw : i = L
      · subst i
        have eqb : b = sw := by
          simpa only [L, sw, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero] using lookup
        subst b
        simp only [sw, schnittSprungZiele, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false] at ht
        rcases ht with ht | ht
        · subst t
          refine ⟨[], [], scope, .bool, Expr.logic op left right, slot, ?_, ?_⟩
          · simp only [expr, Fragment.anhaengen, Fragment.einzel, sw, L, R]
          · simp only [List.length_nil, Nat.zero_add, List.length_append,
              List.length_cons, List.length_nil, Nat.add_zero, L, R]
        · subst t
          refine ⟨[], [sw] ++ (expr slot right).code, scope, .bool, left, slot, ?_, ?_⟩
          · simp only [expr, Fragment.anhaengen, Fragment.einzel, sw, L]
          · simp only [List.length_nil, Nat.zero_add, L]
      · have hiSw : L + 1 ≤ i := by omega
        have jEq : i = L + 1 + (i - (L + 1)) := by omega
        have inR : (expr slot right).code[i - (L + 1)]? = some b := by
          rw [jEq] at lookup
          simpa only [List.append_assoc, L, R, List.getElem?_append_right
            (Nat.le_add_right _ _), Nat.add_sub_cancel_left] using lookup
        have backR := (hrBound (i - (L + 1)) b inR).2
        have hge : L + 1 ≤ t := by
          apply schnittSprungZiele_ge backR
          simpa only [jEq] using ht
        have ht0 : t - (L + 1) ∈ schnittSprungZiele b (i - (L + 1)) := by
          apply schnittSprungZiele_verschoben_zurueck backR
          rw [Nat.add_sub_of_le hge]
          simpa only [jEq] using ht
        obtain ⟨before, after, S, τ, e, slot', layout, eq⟩ :=
          hrEnd (i - (L + 1)) b inR (t - (L + 1)) ht0
        refine ⟨(expr slot left).code ++ [sw] ++ before, after, S, τ, e, slot', ?_, ?_⟩
        · rw [layout]
          simp only [List.append_assoc]
        · simp only [List.length_append, List.length_cons, List.length_nil,
            Nat.zero_add, Nat.add_zero, L]
          omega

theorem expr_ausdruckGut (slot : Nat) (tree : Expr scope type) :
    schnittAusdruckGut (expr slot tree).code := by
  refine @Expr.rec scope
    (fun _ t => ∀ slot, schnittAusdruckGut (expr slot t).code)
    (fun _ t => ∀ slot, schnittAusdruckGut (itemCode slot t).code)
    (fun _ _ t => ∀ slot, schnittAusdruckGut (labeledCode slot t).code)
    (fun _ t => ∀ slot, schnittAusdruckGut (caseCode slot t).code)
    ?lit ?binary ?trueLit ?falseLit ?variable ?negativeLit ?neg ?not ?div ?compare ?logic
    ?arrayValue ?arrayIndex ?tupleValue ?tupleField ?recordValue ?recordField ?variantValue
    ?textLiteral ?textConcat ?textIndex ?substring ?textLength ?optionIsSome
    ?itemsEmpty ?itemsNext ?labeledEmpty ?labeledNext ?payloadNullary ?payloadValue
    type tree slot
  all_goals
    intros
    try simp only [expr, itemCode, labeledCode, caseCode, Fragment.anhaengen,
      Fragment.einzel]
  all_goals
    first
    | exact schnittAusdruckGut.leer
    | apply schnittAusdruckGut.append
      first | assumption | solve_by_elim
    | apply schnittAusdruckGut.logic
      first | assumption | solve_by_elim
    | apply schnittAusdruckGut.ohneZiel
      simp only [schnittSprungZiele, List.not_mem_nil]

theorem expr_sprungziel_kein_ausdrucksinneres (slot : Nat) (tree : Expr scope type) :
    schnittEndetAnGrenze (expr slot tree).code :=
  (expr_ausdruckGut slot tree).2

end Gabbro.Core.Ast.InternalState
