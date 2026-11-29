/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/SprungzielGrenze.lean
  Subject:   Static expression interface: every jump target of an emitted
             expression's code is the end of an expression span. The short-circuit
             jump of `.logic` is the only jump an expression emits; it targets
             the end of the whole expression. No definition, model or pinned
             statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.SprungzielAusdruck
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- Every jump target of a code list is the end of an expression span of that
    code: the target never sits at a strictly interior position of a span that
    the code emits. -/
def schnittEndetAnGrenze (code : List Befehl) : Prop :=
  ∀ i b, code[i]? = some b → ∀ t ∈ schnittSprungZiele b i,
    ∃ (before after : List Befehl) (S : Scope) (τ : Ty .value) (e : Expr S τ) (slot : Nat),
      code = before ++ (expr slot e).code ++ after ∧
      t = before.length + (expr slot e).code.length

theorem schnittEndetAnGrenze.nil : schnittEndetAnGrenze [] := by
  intro i b lookup
  simp only [List.getElem?_nil, reduceCtorEq] at lookup

private theorem grenze_ohneZiel (b : Befehl) (h : schnittSprungZiele b 0 = []) :
    schnittEndetAnGrenze [b] := by
  intro i cmd lookup t ht
  cases i with
  | zero =>
      have eq : b = cmd := Option.some.inj (by simpa using lookup)
      subst cmd
      rw [h] at ht
      cases ht
  | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil,
      reduceCtorEq] at lookup

theorem schnittEndetAnGrenze.append {a b : List Befehl}
    (haB : schnittZieleBeschraenkt a) (ha : schnittEndetAnGrenze a)
    (hbB : schnittZieleBeschraenkt b) (hb : schnittEndetAnGrenze b) :
    schnittEndetAnGrenze (a ++ b) := by
  intro i cmd lookup t ht
  by_cases left : i < a.length
  · have inA : a[i]? = some cmd := (List.getElem?_append_left left).symm.trans lookup
    obtain ⟨before, after, S, τ, e, slot, layout, eq⟩ := ha i cmd inA t ht
    refine ⟨before, after ++ b, S, τ, e, slot, ?_, eq⟩
    rw [layout]
    simp only [List.append_assoc]
  · have iEq : i = a.length + (i - a.length) := by omega
    have inB : b[i - a.length]? = some cmd := by
      rw [List.getElem?_append_right (Nat.le_of_not_gt left)] at lookup
      exact lookup
    have hge : a.length ≤ t := schnittSprungZiele_ge
      (hbB (i - a.length) cmd inB).2 (iEq ▸ ht)
    have ht0 : t - a.length ∈ schnittSprungZiele cmd (i - a.length) := by
      apply schnittSprungZiele_verschoben_zurueck (hbB (i - a.length) cmd inB).2
      rw [Nat.add_sub_of_le hge]
      exact iEq ▸ ht
    obtain ⟨before, after, S, τ, e, slot, layout, eq⟩ :=
      hb (i - a.length) cmd inB (t - a.length) ht0
    refine ⟨a ++ before, after, S, τ, e, slot, ?_, ?_⟩
    · rw [layout]
      simp only [List.append_assoc]
    · simp only [List.length_append]
      omega

/-- The short-circuit jump: its taken target is the end of the whole expression,
    its fall-through the end of the left operand. -/
private theorem grenze_logic (slot : Nat) (op : Logic)
    (left right : Expr scope .bool)
    (hlB : schnittZieleBeschraenkt (expr slot left).code)
    (hl : schnittEndetAnGrenze (expr slot left).code)
    (hrB : schnittZieleBeschraenkt (expr slot right).code)
    (hr : schnittEndetAnGrenze (expr slot right).code) :
    schnittEndetAnGrenze
      (((expr slot left).code ++
        [Befehl.springeWenn slot op.skips ((expr slot right).code.length + 1)]) ++
        (expr slot right).code) := by
  intro i b lookup t ht
  by_cases hL : i < (expr slot left).code.length
  · have outer : i < ((expr slot left).code ++
        [Befehl.springeWenn slot op.skips ((expr slot right).code.length + 1)]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
      omega
    have h1 := lookup
    rw [List.getElem?_append_left outer] at h1
    have inL : (expr slot left).code[i]? = some b := by
      simpa only [List.getElem?_append_left hL] using h1
    obtain ⟨before, after, S, τ, e, slot', layout, eq⟩ := hl i b inL t ht
    refine ⟨before, after ++ [Befehl.springeWenn slot op.skips
      ((expr slot right).code.length + 1)] ++ (expr slot right).code,
      S, τ, e, slot', ?_, eq⟩
    rw [layout]
    simp only [List.append_assoc]
  · have hiL : (expr slot left).code.length ≤ i := by omega
    by_cases hSw : i = (expr slot left).code.length
    · subst i
      have eqb : b = Befehl.springeWenn slot op.skips
          ((expr slot right).code.length + 1) := by
        have here : ((expr slot left).code ++
            [Befehl.springeWenn slot op.skips ((expr slot right).code.length + 1)])[
              (expr slot left).code.length]? =
            some (Befehl.springeWenn slot op.skips
              ((expr slot right).code.length + 1)) := by
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero]
        have outer : (expr slot left).code.length < ((expr slot left).code ++
            [Befehl.springeWenn slot op.skips ((expr slot right).code.length + 1)]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
          omega
        have h1 := lookup
        rw [List.getElem?_append_left outer] at h1
        exact Option.some.inj (h1.symm.trans here)
      subst b
      simp only [schnittSprungZiele, List.mem_singleton] at ht
      subst t
      refine ⟨[], [], scope, .bool, Expr.logic op left right, slot, ?_, ?_⟩
      · simp only [expr, Fragment.anhaengen, Fragment.einzel, List.nil_append,
          List.append_nil]
      · simp only [expr, Fragment.anhaengen, Fragment.einzel, List.length_nil,
          Nat.zero_add, List.length_append, List.length_cons, Nat.add_zero]
        omega
    · have hiSw : (expr slot left).code.length + 1 ≤ i := by omega
      let j := i - ((expr slot left).code.length + 1)
      have outerLe : ((expr slot left).code ++
          [Befehl.springeWenn slot op.skips ((expr slot right).code.length + 1)]).length ≤ i := by
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
        omega
      have h1 := lookup
      rw [List.getElem?_append_right outerLe] at h1
      have inR : (expr slot right).code[j]? = some b := by
        simpa only [j, List.length_append, List.length_cons, List.length_nil,
          Nat.zero_add] using h1
      have hback := (hrB j b inR).2
      have jEq : i = (expr slot left).code.length + 1 + j := by omega
      have hge : (expr slot left).code.length + 1 ≤ t := by
        apply schnittSprungZiele_ge hback
        exact jEq ▸ ht
      have ht0 : t - ((expr slot left).code.length + 1) ∈ schnittSprungZiele b j := by
        apply schnittSprungZiele_verschoben_zurueck hback
        rw [Nat.add_sub_of_le hge]
        exact jEq ▸ ht
      obtain ⟨before, after, S, τ, e, slot', layout, eq⟩ :=
        hr j b inR (t - ((expr slot left).code.length + 1)) ht0
      refine ⟨(expr slot left).code ++ [Befehl.springeWenn slot op.skips
        ((expr slot right).code.length + 1)] ++ before, after, S, τ, e, slot', ?_, ?_⟩
      · rw [layout]
        simp only [List.append_assoc]
      · simp only [List.length_append, List.length_cons, List.length_nil,
          Nat.zero_add, Nat.add_zero]
        omega

private theorem grenze_bound_of {c : List Befehl}
    (h : schnittZieleBeschraenkt c ∧ schnittEndetAnGrenze c) : schnittZieleBeschraenkt c := h.1

private theorem grenze_end_of {c : List Befehl}
    (h : schnittZieleBeschraenkt c ∧ schnittEndetAnGrenze c) : schnittEndetAnGrenze c := h.2

private theorem gut_nil : schnittZieleBeschraenkt [] ∧ schnittEndetAnGrenze [] :=
  ⟨schnittZieleBeschraenkt.nil, schnittEndetAnGrenze.nil⟩

private theorem gut_ohneZiel (b : Befehl) (h : schnittSprungZiele b 0 = []) :
    schnittZieleBeschraenkt [b] ∧ schnittEndetAnGrenze [b] :=
  ⟨schnittZieleBeschraenkt.ohneZiel b h, grenze_ohneZiel b h⟩

private theorem gut_append {a b : List Befehl}
    (ha : schnittZieleBeschraenkt a ∧ schnittEndetAnGrenze a)
    (hb : schnittZieleBeschraenkt b ∧ schnittEndetAnGrenze b) :
    schnittZieleBeschraenkt (a ++ b) ∧ schnittEndetAnGrenze (a ++ b) :=
  ⟨schnittZieleBeschraenkt.append ha.1 hb.1,
    schnittEndetAnGrenze.append ha.1 ha.2 hb.1 hb.2⟩

private theorem ausdruck_gut (slot : Nat) (tree : Expr scope type) :
    schnittZieleBeschraenkt (expr slot tree).code ∧
    schnittEndetAnGrenze (expr slot tree).code := by
  refine @Expr.rec scope
    (fun _ t => ∀ slot, schnittZieleBeschraenkt (expr slot t).code ∧
      schnittEndetAnGrenze (expr slot t).code)
    (fun _ t => ∀ slot, schnittZieleBeschraenkt (itemCode slot t).code ∧
      schnittEndetAnGrenze (itemCode slot t).code)
    (fun _ _ t => ∀ slot, schnittZieleBeschraenkt (labeledCode slot t).code ∧
      schnittEndetAnGrenze (labeledCode slot t).code)
    (fun _ t => ∀ slot, schnittZieleBeschraenkt (caseCode slot t).code ∧
      schnittEndetAnGrenze (caseCode slot t).code)
    ?lit ?binary ?trueLit ?falseLit ?«variable» ?negativeLit ?neg ?not ?div ?compare ?logic
    ?arrayValue ?arrayIndex ?tupleValue ?tupleField ?recordValue ?recordField ?variantValue
    ?textLiteral ?textConcat ?textIndex ?substring ?textLength ?optionIsSome
    ?itemsEmpty ?itemsNext ?labeledEmpty ?labeledNext ?payloadNullary ?payloadValue
    type tree slot
  case lit => intros; simp only [expr, Fragment.einzel]; exact gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil])
  case trueLit => intros; simp only [expr, Fragment.einzel]; exact gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil])
  case falseLit => intros; simp only [expr, Fragment.einzel]; exact gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil])
  case «variable» =>
    intros
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil])
  case negativeLit => intros; simp only [expr, Fragment.einzel]; exact gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil])
  case textLiteral => intros; simp only [expr, Fragment.einzel]; exact gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil])
  case optionIsSome =>
    intros
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact gut_append (gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
      (gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
  case binary =>
    intros; rename_i op left right leftIH rightIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact gut_append (gut_append (leftIH slot) (rightIH (slot + 1)))
      (gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
  case div =>
    intros; rename_i left right nonzero leftIH rightIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact gut_append (gut_append (leftIH slot) (rightIH (slot + 1)))
      (gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
  case compare =>
    intros; rename_i op left right leftIH rightIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact gut_append (gut_append (leftIH slot) (rightIH (slot + 1)))
      (gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
  case textConcat =>
    intros; rename_i a b left right leftIH rightIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact gut_append (gut_append (leftIH slot) (rightIH (slot + 1)))
      (gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
  case logic =>
    intros; rename_i op left right leftIH rightIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    constructor
    · simpa only [expr, Fragment.anhaengen, Fragment.einzel] using
        expr_zieleBeschraenkt slot (Expr.logic op left right)
    · exact grenze_logic slot op left right (leftIH slot).1 (leftIH slot).2
        (rightIH slot).1 (rightIH slot).2
  case neg =>
    intros; rename_i operand ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact gut_append (ih slot) (gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
  case not =>
    intros; rename_i operand ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact gut_append (ih slot) (gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
  case arrayValue =>
    intros; rename_i principal fits items ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact gut_append (ih slot) (gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
  case arrayIndex =>
    intros; rename_i base index lower upper baseIH indexIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact gut_append (gut_append (baseIH slot) (indexIH (slot + 1)))
      (gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
  case tupleValue =>
    intros; rename_i firstIH secondIH tailIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact gut_append (gut_append (gut_append (firstIH slot) (secondIH (slot + 1)))
      (tailIH (slot + 2))) (gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
  case tupleField =>
    intros; rename_i base index ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact gut_append (ih slot) (gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
  case recordValue =>
    intros; rename_i ref items fields fits ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact gut_append (ih slot) (gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
  case recordField =>
    intros; rename_i base field index written ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact gut_append (ih slot) (gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
  case variantValue =>
    intros; rename_i ref label index written ordinary available payload ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact gut_append (ih slot) (gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
  case textIndex =>
    intros; rename_i base offset baseIH offsetIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact gut_append (gut_append (baseIH slot) (offsetIH (slot + 1)))
      (gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
  case substring =>
    intros; rename_i base first last baseIH firstIH lastIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact gut_append (gut_append (gut_append (baseIH slot) (firstIH (slot + 1)))
      (lastIH (slot + 2))) (gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
  case textLength =>
    intros; rename_i base ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact gut_append (ih slot) (gut_ohneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))
  case itemsEmpty => intros; simp only [itemCode]; exact gut_nil
  case itemsNext =>
    intros; rename_i head tail headIH tailIH slot
    simp only [itemCode, Fragment.anhaengen]
    exact gut_append (headIH slot) (tailIH (slot + 1))
  case labeledEmpty => intros; simp only [labeledCode]; exact gut_nil
  case labeledNext =>
    intros; rename_i label head tail headIH tailIH slot
    simp only [labeledCode, Fragment.anhaengen]
    exact gut_append (headIH slot) (tailIH (slot + 1))
  case payloadNullary => intros; simp only [caseCode]; exact gut_nil
  case payloadValue =>
    intros; rename_i payload ih slot
    simpa only [caseCode] using ih slot

theorem expr_endetAnGrenze (slot : Nat) (tree : Expr scope type) :
    schnittEndetAnGrenze (expr slot tree).code := (ausdruck_gut slot tree).2

/-- Static expression interface: a jump inside an expression's code never lands
    at a strictly interior position of the expression that emits it; it targets
    the end of an expression span. -/
def sprungzielKeinAusdrucksinneresAussage : Prop :=
  ∀ (S : Scope) (τ : Ty .value) (tree : Expr S τ) (slot i : Nat) (b : Befehl),
    (expr slot tree).code[i]? = some b →
    ∀ t ∈ schnittSprungZiele b i,
      ∃ (before after : List Befehl) (S' : Scope) (τ' : Ty .value)
        (e : Expr S' τ') (slot' : Nat),
        (expr slot tree).code = before ++ (expr slot' e).code ++ after ∧
        t = before.length + (expr slot' e).code.length

theorem sprungziel_kein_ausdrucksinneres : sprungzielKeinAusdrucksinneresAussage := by
  intro S τ tree slot i b lookup t ht
  exact expr_endetAnGrenze slot tree i b lookup t ht

end Gabbro.Core.Ast.InternalState
