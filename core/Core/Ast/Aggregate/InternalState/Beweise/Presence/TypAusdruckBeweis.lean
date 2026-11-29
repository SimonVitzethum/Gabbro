/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/TypAusdruckBeweis.lean
  Subject:   The typed expression walk for every source expression form. Guards that
             the elaborated type carries are discharged from that type; the two text
             index forms consume the explicit checker bounds. No definition, model or
             pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypAusdruck

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog ExpressionAggregates

variable {scope : Scope} {env : Umgebung scope} {slot : Nat}

private theorem textReadback (capacity : Nat) (text : TextValue capacity) :
    wertAls (.text capacity) ⟨.text capacity, text⟩ = some text := by
  cases text with
  | mk bytes bound =>
    simp only [wertAls, dif_pos bound]
    rfl

private theorem typ_readTuple {frame : Rahmen} {values : Wert (tupleType types)}
    (placed : TupleTemps slot types values frame) :
    liesTupel frame.temp slot types = some values := by
  induction types generalizing slot with
  | nil =>
    cases values
    rfl
  | cons type tail ih =>
    rcases values with ⟨head, rest⟩
    have first : frame.temp slot = some ⟨type, head⟩ := placed 0
    have restPlaced : TupleTemps (slot + 1) tail rest frame := by
      intro i
      have h := placed i.succ
      change TemporaryValue (slot + i.val.succ) (tupleGet tail i rest) frame at h
      have shifted : slot + i.val.succ = slot + 1 + i.val := by omega
      simpa only [shifted] using h
    have next := ih restPlaced
    simp only [liesTupel, first, Option.bind_some, wertAls_selbst head, next, bind, Option.bind, pure]

theorem typ_literal (value : Nat) : TypAusdruck env slot (.lit value) :=
  TypBewachter.wert ((Expr.lit value).wert env) (fun _ _ _ _ _ _ _ => rfl)

theorem typ_negativeLit (value : Nat) : TypAusdruck env slot (.negativeLit value) :=
  TypBewachter.wert ((Expr.negativeLit value).wert env) (fun _ _ _ _ _ _ _ => rfl)

theorem typ_trueLit : TypAusdruck env slot (.trueLit (scope := scope)) :=
  TypBewachter.wert ((Expr.trueLit (scope := scope)).wert env) (fun _ _ _ _ _ _ _ => rfl)

theorem typ_falseLit : TypAusdruck env slot (.falseLit (scope := scope)) :=
  TypBewachter.wert ((Expr.falseLit (scope := scope)).wert env) (fun _ _ _ _ _ _ _ => rfl)

theorem typ_variable (ref : Local scope type) (visible : ref.visible)
    (ordinary : ordinaryLocal ref.binding.name) :
    TypAusdruck env slot (.variable ref visible ordinary) := by
  refine TypBewachter.wert (env ref) ?_
  intro pre post frame position active loaded _
  have found : frame.lokale[ref.index]? = some (some (⟨type, env ref⟩ : Dynamisch)) :=
    loaded ref.index ⟨type, env ref⟩ (by
      simp only [Expr.LeseAnforderungen, List.mem_singleton])
  simp only [Expr.wert, Befehl.auswerten, Rahmen.schreibe, found,
    Option.join, Option.bind_some, id_eq]

theorem typ_neg (operand : TypAusdruck env slot tree) : TypAusdruck env slot (.neg tree) := by
  refine TypBewachter.einOperand operand ((Expr.neg tree).wert env) ?_
  intro pre post frame position active loaded entry
  simp only [TemporaryValue] at entry
  simp only [Expr.wert, Befehl.auswerten, Rahmen.zahl, entry, Option.bind_some,
    alsGanzzahl, Option.map_some, Ganzzahl.pack]

theorem typ_not (operand : TypAusdruck env slot tree) : TypAusdruck env slot (.not tree) := by
  refine TypBewachter.einOperand operand ((Expr.not tree).wert env) ?_
  intro pre post frame position active loaded entry
  simp only [TemporaryValue] at entry
  simp only [Expr.wert, Befehl.auswerten, entry, Option.bind_some, alsBoolean, Option.map_some]
  rfl

theorem typ_arithmetic (op : Arith) (left : TypAusdruck env slot a)
    (right : TypAusdruck env (slot + 1) b) : TypAusdruck env slot (.binary op a b) := by
  refine TypBewachter.zweiOperandenWert left right ((Expr.binary op a b).wert env) ?_
  intro pre post frame position active loaded entry
  rcases entry with ⟨first, second⟩
  simp only [TemporaryValue] at first second
  simp only [Expr.wert, Befehl.auswerten, Rahmen.zahl, first, second, Option.bind_some,
    alsGanzzahl, bind, Option.bind, pure, Ganzzahl.pack]
  rfl

theorem typ_div (left : TypAusdruck env slot a)
    (right : TypAusdruck env (slot + 1) (b : Expr scope (.int lo hi)))
    (nonzero : Divisor lo hi) : TypAusdruck env slot (.div a b nonzero) := by
  refine TypBewachter.zweiOperandenWert left right ((Expr.div a b nonzero).wert env) ?_
  intro pre post frame position active loaded entry
  rcases entry with ⟨first, second⟩
  simp only [TemporaryValue] at first second
  have admitted : 1 ≤ lo ∨ hi ≤ -1 := nonzero
  simp only [Expr.wert, Befehl.auswerten, Rahmen.zahl, first, second, Option.bind_some,
    alsGanzzahl, bind, Option.bind, pure, dif_pos admitted]

theorem typ_compare (op : Compare) (left : TypAusdruck env slot a)
    (right : TypAusdruck env (slot + 1) b) : TypAusdruck env slot (.compare op a b) := by
  refine TypBewachter.zweiOperandenWert left right ((Expr.compare op a b).wert env) ?_
  intro pre post frame position active loaded entry
  rcases entry with ⟨first, second⟩
  simp only [TemporaryValue] at first second
  simp only [Expr.wert, Befehl.auswerten, Rahmen.zahl, first, second, Option.bind_some,
    alsGanzzahl, bind, Option.bind, pure]

theorem typ_textLiteral (decoded : List Char) : TypAusdruck env slot (.textLiteral decoded) :=
  TypBewachter.wert ((Expr.textLiteral decoded).wert env) (fun _ _ _ _ _ _ _ => rfl)

theorem typ_textConcat (left : TypAusdruck env slot a)
    (right : TypAusdruck env (slot + 1) b) : TypAusdruck env slot (.textConcat a b) := by
  refine TypBewachter.zweiOperandenWert left right ((Expr.textConcat a b).wert env) ?_
  intro pre post frame position active loaded entry
  rcases entry with ⟨first, second⟩
  simp only [TemporaryValue] at first second
  simp only [Expr.wert, Befehl.auswerten, first, second, Option.bind_some,
    textReadback _ (a.wert env), textReadback _ (b.wert env), bind, Option.bind, pure]

theorem typ_textLength (operand : TypAusdruck env slot tree) :
    TypAusdruck env slot (.textLength tree) := by
  refine TypBewachter.einOperand operand ((Expr.textLength tree).wert env) ?_
  intro pre post frame position active loaded entry
  simp only [TemporaryValue] at entry
  simp only [Expr.wert, Befehl.auswerten, entry, Option.bind_some,
    textReadback _ (tree.wert env), Option.map_some]
  rfl

theorem typ_textIndex {base : Expr scope (.text capacity)} {offset : Expr scope (.int lo hi)}
    (baseFree : base.WaechterFrei env) (offsetFree : offset.WaechterFrei env)
    (bound : (if (offset.wert env).wert < 0 then (base.wert env).bytes.size
      else (offset.wert env).wert.toNat) < (base.wert env).bytes.size)
    (baseTyp : TypAusdruck env slot base) (offsetTyp : TypAusdruck env (slot + 1) offset) :
    TypAusdruck env slot (.textIndex base offset) := by
  refine TypBewachter.zweiOperandenWert baseTyp offsetTyp ((Expr.textIndex base offset).wert env) ?_
  intro pre post frame position active loaded entry
  rcases entry with ⟨first, second⟩
  simp only [TemporaryValue] at first second
  let text := base.wert env
  let index := (offset.wert env).wert
  have nonnegative : ¬ index < 0 := by
    intro negative
    have negative' : (offset.wert env).wert < 0 := by simpa only [index] using negative
    have impossible : (base.wert env).bytes.size < (base.wert env).bytes.size := by
      simpa only [if_pos negative'] using bound
    exact (Nat.lt_irrefl _ impossible)
  have fits : index.toNat < text.bytes.size := by
    simpa only [if_neg nonnegative, text, index] using bound
  have read : text.bytes[index.toNat]? = some (text.bytes[index.toNat]'fits) :=
    getElem?_pos text.bytes index.toNat fits
  dsimp only [index, text] at nonnegative read
  simp only [Befehl.auswerten, Id.run, Rahmen.zahl, first, second, Option.bind_some,
    textReadback _ (base.wert env), alsGanzzahl, Expr.wert, if_neg nonnegative, read,
    Option.getD_some]
  rfl

theorem typ_substring {base : Expr scope (.text capacity)}
    {first : Expr scope (.int lo₁ hi₁)} {last : Expr scope (.int lo₂ hi₂)}
    (bound : 0 ≤ (first.wert env).wert ∧ (first.wert env).wert ≤ (last.wert env).wert ∧
      (last.wert env).wert ≤ ((base.wert env).bytes.size : Int))
    (baseTyp : TypAusdruck env slot base) (firstTyp : TypAusdruck env (slot + 1) first)
    (lastTyp : TypAusdruck env (slot + 2) last) :
    TypAusdruck env slot (.substring base first last) := by
  let left := (expr slot base).code ++ (expr (slot + 1) first).code
  let middle := (expr (slot + 2) last).code
  let observedBase := TemporaryValue slot (base.wert env)
  let observedFirst := TemporaryValue (slot + 1) (first.wert env)
  let observedLast := TemporaryValue (slot + 2) (last.wert env)
  have operands : TypBewachter slot (left ++ middle)
      (base.LeseAnforderungen env ++ first.LeseAnforderungen env ++ last.LeseAnforderungen env)
      (fun _ => True)
      (fun frame => observedBase frame ∧ observedFirst frame ∧ observedLast frame) := by
    have combined : TypBewachter slot ((expr slot base).code ++ (expr (slot + 1) first).code)
        (base.LeseAnforderungen env ++ first.LeseAnforderungen env) (fun _ => True)
        (fun frame => TemporaryValue slot (base.wert env) frame ∧
          TemporaryValue (slot + 1) (first.wert env) frame) :=
      TypBewachter.zweiOperanden baseTyp firstTyp
    have lastReady : TypBewachter (slot + 2) middle (last.LeseAnforderungen env)
        (fun frame => TemporaryValue slot (base.wert env) frame ∧
          TemporaryValue (slot + 1) (first.wert env) frame)
        (observedLast) := by
      refine TypBewachter.eingang lastTyp (fun _ _ => ?_)
      exact trivial
    refine TypBewachter.anhaengen combined lastReady ?_ ?_ (by omega) ?_
    · intro frame h i v mem
      exact h i v (by
        have split : (i, v) ∈ base.LeseAnforderungen env ∨ (i, v) ∈ first.LeseAnforderungen env := by
          simpa only [List.mem_append] using mem
        simp only [List.mem_append]
        exact split.elim Or.inl (fun hf => Or.inr (Or.inl hf)))
    · intro frame h i v mem
      exact h i v (by
        simp only [List.mem_append]
        exact Or.inr (Or.inr mem))
    · intro previous after values final preserve
      exact ⟨(preserve slot (by omega)).trans values.1,
        (preserve (slot + 1) (by omega)).trans values.2, final⟩
  refine TypBewachter.anhaengen operands
    (TypBewachter.wert ((Expr.substring base first last).wert env) ?_)
    (fun _ h => h) (fun _ h => h) (Nat.le_refl _) (fun _ _ _ found _ => found)
  intro pre post frame position active loaded entry
  rcases entry with ⟨baseValue, firstValue, lastValue⟩
  simp only [observedBase, observedFirst, observedLast, TemporaryValue] at baseValue firstValue lastValue
  let text := base.wert env
  let lower := (first.wert env).wert
  let upper := (last.wert env).wert
  have allowed : 0 ≤ (first.wert env).wert ∧ (first.wert env).wert ≤ (last.wert env).wert ∧
      (last.wert env).wert ≤ ((base.wert env).bytes.size : Int) := by
    simpa only [lower, upper, text] using bound
  simp only [Befehl.auswerten, Id.run, Rahmen.zahl, baseValue, firstValue, lastValue,
    Option.bind_some, textReadback _ (base.wert env), alsGanzzahl, Expr.wert, if_pos allowed]
  rfl

theorem typ_optionIsSome (ref : Local scope (indexOptionType count)) (visible : ref.visible)
    (ordinary : ordinaryLocal ref.binding.name) :
    TypAusdruck env slot (.optionIsSome ref visible ordinary) := by
  refine TypBewachter.einOperand (typ_variable ref visible ordinary)
    ((Expr.optionIsSome ref visible ordinary).wert env) ?_
  intro pre post frame position active loaded entry
  simp only [TemporaryValue, Expr.wert] at entry
  simp only [Expr.wert, Befehl.auswerten, entry, Option.bind_some, indexOptionType,
    wertAls, dif_pos rfl, bind, Option.bind, pure, dif_pos trivial]

theorem typ_arrayIndex {element : Ty .value} {count : Nat} {lo hi : Int}
    {base : Expr scope (.array element count)} {index : Expr scope (.int lo hi)}
    (lower : 0 ≤ lo) (upper : hi < (count : Int))
    (baseTyp : TypAusdruck env slot base) (indexTyp : TypAusdruck env (slot + 1) index) :
    TypAusdruck env slot (Expr.arrayIndex (count := count) (lo := lo) (hi := hi) base index lower upper) := by
  refine TypBewachter.zweiOperandenWert baseTyp indexTyp
    ((Expr.arrayIndex (count := count) (lo := lo) (hi := hi) base index lower upper).wert env) ?_
  intro pre post frame position active loaded entry
  rcases entry with ⟨baseValue, indexValue⟩
  simp only [TemporaryValue] at baseValue indexValue
  have nonnegative : ¬ (index.wert env).wert < 0 :=
    Int.not_lt_of_ge (Int.le_trans lower (index.wert env).unten)
  let position := indexPosition (index.wert env) lower upper
  have inside : (index.wert env).wert.toNat < count := position.isLt
  simp only [Befehl.auswerten, Rahmen.zahl, baseValue, indexValue, Option.bind_some,
    wertAls_selbst (base.wert env), alsGanzzahl, if_neg nonnegative, dif_pos inside,
    Expr.wert, indexPosition, bind, Option.bind, pure]

theorem typ_arrayValue {items : ExprItems scope types} (principal : arrayElement types = some element)
    (fits : ∀ i : Fin types.length, Fits (types.get i) element)
    (read : TypBewachter slot (itemCode slot items).code (items.LeseAnforderungen env)
      (fun _ => True) (TupleTemps slot types (items.wert env))) :
    TypAusdruck env slot (.arrayValue items principal fits) := by
  refine TypBewachter.anhaengen read
    (TypBewachter.wert ((Expr.arrayValue items principal fits).wert env) ?_)
    (fun _ h => h) (fun _ h => h) (Nat.le_refl _) (fun _ _ _ found _ => found)
  intro pre post frame position active loaded placed
  let values := items.wert env
  let widened (i : Fin types.length) :=
    Wert.widen (types.get i) element (fits i) (tupleGet types i values)
  have allRead : (fun i : Fin types.length => (frame.temp (slot + i.val)).bind (wertAls element)) =
      fun i => some (widened i) := by
    funext i
    have known := placed i
    simp only [TemporaryValue] at known
    rw [known, Option.bind_some, wertAls_widen _ _ (fits i)]
  have arrayRead : Vector.ofFnM
      (fun i : Fin types.length => (frame.temp (slot + i.val)).bind (wertAls element)) =
      some (Vector.ofFn widened) := by
    rw [allRead]
    exact Vector.ofFnM_pure
  simp only [Befehl.auswerten, Expr.wert]
  rw [arrayRead]
  rfl

theorem typ_tupleField (read : TypAusdruck env slot
    (base : Expr scope (tupleType (first :: second :: types))))
    (index : Fin (first :: second :: types).length) :
    TypAusdruck env slot (.tupleField base index) := by
  refine TypBewachter.einOperand read ((Expr.tupleField base index).wert env) ?_
  intro pre post frame position active loaded ready
  simp only [TemporaryValue] at ready
  simp only [Befehl.auswerten, ready, Option.bind_some, wertAls_selbst (base.wert env), Expr.wert,
    bind, Option.bind, pure]

theorem typ_recordField (read : TypAusdruck env slot
    (base : Expr scope (recordValueType name labels types)))
    (field : Identifier) (index : Fin types.length) (written : RecordFieldAt labels field index.val) :
    TypAusdruck env slot (.recordField base field index written) := by
  refine TypBewachter.einOperand read ((Expr.recordField base field index written).wert env) ?_
  intro pre post frame position active loaded ready
  simp only [TemporaryValue] at ready
  simp only [Befehl.auswerten, ready, Option.bind_some, wertAls_selbst (base.wert env), Expr.wert,
    bind, Option.bind, pure]

theorem typ_itemsEmpty : TypBewachter slot (itemCode slot (ExprItems.empty (scope := scope))).code
    (ExprItems.empty.LeseAnforderungen env) (fun _ => True)
    (TupleTemps slot [] PUnit.unit) :=
  TypBewachter.leer (fun _ _ i => Fin.elim0 i)

theorem typ_itemsNext {ts : ExprItems scope types} (head : TypAusdruck env slot h) (tail : TypBewachter (slot + 1)
    (itemCode (slot + 1) ts).code (ts.LeseAnforderungen env) (fun _ => True)
    (TupleTemps (slot + 1) types (ts.wert env))) :
    TypBewachter slot (itemCode slot (ExprItems.next h ts)).code
      ((h.LeseAnforderungen env ++ ts.LeseAnforderungen env)) (fun _ => True)
      (TupleTemps slot (_ :: _) ((ExprItems.next h ts).wert env)) := by
  refine TypBewachter.anhaengen head (TypBewachter.eingang tail (fun _ _ => trivial)) ?_ ?_ (Nat.le_succ _) ?_
  · intro frame loaded i v mem
    exact loaded i v (List.mem_append_left _ mem)
  · intro frame loaded i v mem
    exact loaded i v (List.mem_append_right _ mem)
  · intro middle after first second preserve
    exact .cons ((preserve slot (Nat.lt_succ_self _)).trans first) second

theorem typ_labeledEmpty :
    TypBewachter slot (labeledCode slot (LabeledItems.empty (scope := scope))).code
      (LabeledItems.empty.LeseAnforderungen env) (fun _ => True)
      (TupleTemps slot [] PUnit.unit) :=
  TypBewachter.leer (fun _ _ i => Fin.elim0 i)

theorem typ_labeledNext {ts : LabeledItems scope labels types} (label : Identifier)
    (head : TypAusdruck env slot h)
    (tail : TypBewachter (slot + 1) (labeledCode (slot + 1) ts).code
      (ts.LeseAnforderungen env) (fun _ => True) (TupleTemps (slot + 1) types (ts.wert env))) :
    TypBewachter slot (labeledCode slot (LabeledItems.next label h ts)).code
      (h.LeseAnforderungen env ++ ts.LeseAnforderungen env) (fun _ => True)
      (TupleTemps slot (_ :: _) ((LabeledItems.next label h ts).wert env)) := by
  refine TypBewachter.anhaengen head (TypBewachter.eingang tail (fun _ _ => trivial)) ?_ ?_ (Nat.le_succ _) ?_
  · intro frame loaded i v mem
    exact loaded i v (List.mem_append_left _ mem)
  · intro frame loaded i v mem
    exact loaded i v (List.mem_append_right _ mem)
  · intro middle after first second preserve
    exact .cons ((preserve slot (Nat.lt_succ_self _)).trans first) second

theorem typ_payloadNullary (parens : Bool) :
    TypBewachter slot (caseCode slot (CasePayload.nullary (scope := scope) parens)).code
      ((CasePayload.nullary (scope := scope) parens).LeseAnforderungen env) (fun _ => True)
      (CaseTemp (type := none) slot PUnit.unit) :=
  TypBewachter.leer (fun _ _ => rfl)

theorem typ_payloadValue (read : TypAusdruck env slot value) :
    TypBewachter slot (caseCode slot (CasePayload.value value)).code
      ((CasePayload.value value).LeseAnforderungen env) (fun _ => True)
      (CaseTemp (type := some _) slot (value.wert env)) := by
  intro pre post before position active loaded input
  obtain ⟨after, trace, known⟩ := read pre post before position active loaded input
  refine ⟨after, trace, ?_⟩
  simp only [TemporaryValue] at known
  simp only [CaseTemp, variantActual, known, Option.bind_some]
  exact wertAls_selbst (value.wert env)

theorem typ_recordValue (ref : RecordRef scope labels types) (args : LabeledItems scope actualLabels actualTypes)
    (fields : RecordArguments labels types actualLabels actualTypes)
    (fits : ∀ i, Fits (actualTypes.get (fields.slot i)) (types.get i))
    (read : TypBewachter slot (labeledCode slot args).code (args.LeseAnforderungen env)
      (fun _ => True) (TupleTemps slot actualTypes (args.wert env))) :
    TypAusdruck env slot (.recordValue ref args fields fits) := by
  refine TypBewachter.anhaengen read
    (TypBewachter.wert ((Expr.recordValue ref args fields fits).wert env) ?_)
    (fun _ h => h) (fun _ h => h) (Nat.le_refl _) (fun _ _ _ found _ => found)
  intro pre post frame position active loaded ready
  let values := args.wert env
  let sources (i : Fin types.length) := slot + (fields.slot i).val
  let widened (i : Fin types.length) :=
    Wert.widen (actualTypes.get (fields.slot i)) (types.get i) (fits i)
      (tupleGet actualTypes (fields.slot i) values)
  have placed : ∀ i, (frame.temp (sources i)).bind (wertAls (types.get i)) = some (widened i) := by
    intro i
    have actual := ready (fields.slot i)
    simp only [TemporaryValue] at actual
    simp only [sources, actual, Option.bind_some, widened, values, wertAls_widen _ _ (fits i)]
  simp only [Befehl.auswerten, readRecord frame types sources widened placed,
    Option.map_some, Expr.wert, widened, values, sources] <;> rfl

theorem typ_variantValue (ref : VariantRef scope labels payloads) (label : Identifier)
    (index : Fin payloads.length) (written : labels[index.val]? = some label)
    (ordinary : ordinaryLocal label) (available : availableCase scope label)
    (payload : CasePayload scope (payloads.get index))
    (read : TypBewachter slot (caseCode slot payload).code (payload.LeseAnforderungen env)
      (fun _ => True) (CaseTemp (type := payloads.get index) slot (payload.wert env))) :
    TypAusdruck env slot (.variantValue ref label index written ordinary available payload) := by
  refine TypBewachter.anhaengen read
    (TypBewachter.wert ((Expr.variantValue ref label index written ordinary available payload).wert env) ?_)
    (fun _ h => h) (fun _ h => h) (Nat.le_refl _) (fun _ _ _ found _ => found)
  intro pre post frame position active loaded ready
  simp only [CaseTemp] at ready
  simp only [Befehl.auswerten, ready, Expr.wert, bind, Option.bind, pure]

theorem typ_tupleValue {ts : ExprItems scope types} (first : TypAusdruck env slot a)
    (second : TypAusdruck env (slot + 1) b)
    (tail : TypBewachter (slot + 2) (itemCode (slot + 2) ts).code (ts.LeseAnforderungen env)
      (fun _ => True) (TupleTemps (slot + 2) types (ts.wert env))) :
    TypAusdruck env slot (.tupleValue a b ts) := by
  have placed : TypBewachter slot
      (((expr slot a).code ++ (expr (slot + 1) b).code) ++ (itemCode (slot + 2) ts).code)
      (a.LeseAnforderungen env ++ b.LeseAnforderungen env ++ ts.LeseAnforderungen env)
      (fun _ => True) (TupleTemps slot (_ :: _ :: types) ((Expr.tupleValue a b ts).wert env)) := by
    have combined := TypBewachter.zweiOperanden first second
    refine TypBewachter.anhaengen combined
      (TypBewachter.eingang tail (fun _ _ => trivial)) ?_ ?_ (by omega) ?_
    · intro frame loaded i v mem
      exact loaded i v (List.mem_append_left _ mem)
    · intro frame loaded i v mem
      rcases List.mem_append.mp mem with htail | hrest
      · exact loaded i v (List.mem_append_right _ (List.mem_append_right _ htail))
      · rcases List.mem_append.mp hrest with hb | ha
        · exact loaded i v (List.mem_append_right _ (List.mem_append_left _ hb))
        · exact loaded i v (List.mem_append_left _ ha)
    · intro previous after operands suffix keep
      refine .cons ((keep slot (by omega)).trans operands.1) ?_
      exact .cons ((keep (slot + 1) (by omega)).trans operands.2) suffix
  refine TypBewachter.anhaengen placed
    (TypBewachter.wert ((Expr.tupleValue a b ts).wert env) ?_)
    (fun _ h => h) (fun _ h => h) (Nat.le_refl _) (fun _ _ _ found _ => found)
  intro pre post frame position active loaded ready
  simp only [Befehl.auswerten, typ_readTuple ready, Option.map_some]

theorem typ_logic (op : Logic) (leftRead : TypAusdruck env slot left)
    (rightRead : TypAusdruck env slot right) : TypAusdruck env slot (.logic op left right) := by
  intro pre post frame position active loaded _
  let lhs := (expr slot left).code
  let rhs := (expr slot right).code
  let branch := Befehl.springeWenn slot op.skips (rhs.length + 1)
  let full := pre ++ (lhs ++ [branch] ++ rhs) ++ post
  have loadedLeft : frame.laedt (left.LeseAnforderungen env) := fun i v mem =>
    loaded i v (List.mem_append_left _ mem)
  obtain ⟨middle, lhsTrace, value⟩ :=
    leftRead pre (branch :: rhs ++ post) frame position active loadedLeft trivial
  have lhsFull : Ausdrucksabschnitt full (pre.length + lhs.length) slot frame middle := by
    simpa only [full, lhs, List.append_assoc, List.singleton_append] using lhsTrace
  have branchLookup : full[middle.pc]? = some branch := by
    have atBranch : middle.pc = (pre ++ lhs).length := by
      simpa only [List.length_append, lhs] using lhsTrace.position
    simpa only [full, List.append_assoc] using
      (codeLookup_instruction (pre := pre ++ lhs) (post := rhs ++ post) (instruction := branch) atBranch)
  let afterBranch := branch.auswerten middle
  let bit : Bool := left.wert env
  have valueAtSlot : middle.temp slot = some ⟨.bool, bit⟩ := value
  have branchShape : afterBranch =
      { middle with pc := middle.pc + (if bit = op.skips then rhs.length + 1 else 1) } := by
    by_cases same : bit = op.skips
    · have matchBit : some bit = some op.skips := congrArg some same
      simp only [afterBranch, branch, Befehl.auswerten, valueAtSlot, Option.bind_some, alsBoolean,
        if_pos matchBit, if_pos same]
    · have matchBit : some bit ≠ some op.skips := fun eq => same (Option.some.inj eq)
      simp only [afterBranch, branch, Befehl.auswerten, valueAtSlot, Option.bind_some, alsBoolean,
        if_neg matchBit, if_neg same]
  have midActive := lhsFull.aktiv active
  have branchStep : Rahmen.Schritt full middle afterBranch :=
    ⟨branch, midActive.1, midActive.2, branchLookup, rfl⟩
  have branchSame : afterBranch = { middle with pc := afterBranch.pc, temp := afterBranch.temp } := by
    rw [branchShape]
  have preserves : ∀ i, afterBranch.temp i = middle.temp i := by
    intro i
    rw [branchShape]
  by_cases taken : bit = op.skips
  · have atEnd : afterBranch.pc = pre.length + (lhs ++ [branch] ++ rhs).length := by
      simp only [branchShape, if_pos taken, List.length_append, List.length_cons, List.length_nil,
        lhsFull.position]
      omega
    have branchTrace : Ausdrucksabschnitt full _ slot middle afterBranch :=
      ⟨.schritt .start branchStep, atEnd, branchSame, fun i _ => preserves i⟩
    have trace := lhsFull.trans branchTrace (Nat.le_refl _)
    refine ⟨afterBranch, ?_, ?_⟩
    · simpa only [full, lhs, rhs, branch, expr, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using trace
    · change TemporaryValue (type := .bool) slot (if bit = op.skips then bit else right.wert env) afterBranch
      rw [if_pos taken]
      exact (preserves slot).trans valueAtSlot
  · have afterPC : afterBranch.pc = (pre ++ lhs ++ [branch]).length := by
      simp only [branchShape, if_neg taken, List.length_append, List.length_cons, List.length_nil,
        lhsFull.position]
    have branchTrace : Ausdrucksabschnitt full _ slot middle afterBranch :=
      ⟨.schritt .start branchStep, afterPC, branchSame, fun i _ => preserves i⟩
    have prefixTrace : Ausdrucksabschnitt full _ slot frame afterBranch :=
      lhsFull.trans branchTrace (Nat.le_refl _)
    have loadedRight : afterBranch.laedt (right.LeseAnforderungen env) := fun i v mem =>
      (prefixTrace.laedt loaded) i v (List.mem_append_right _ mem)
    obtain ⟨out, rhsTrace, result⟩ := rightRead (pre ++ lhs ++ [branch]) post afterBranch afterPC
      (prefixTrace.aktiv active) loadedRight trivial
    have rhsFull : Ausdrucksabschnitt full (pre.length + (lhs ++ [branch] ++ rhs).length) slot afterBranch out := by
      simpa only [full, rhs, List.append_assoc, List.length_append, Nat.add_assoc] using rhsTrace
    refine ⟨out, ?_, ?_⟩
    · simpa only [full, lhs, rhs, branch, expr, Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        prefixTrace.trans rhsFull (Nat.le_refl _)
    · change TemporaryValue (type := .bool) slot (if bit = op.skips then bit else right.wert env) out
      rw [if_neg taken]
      exact result

theorem typ_expr (env : Umgebung scope) (slot : Nat) (tree : Expr scope type)
    (frei : tree.WaechterFrei env) : TypAusdruck env slot tree := by
  refine @Expr.rec scope
    (fun _ tree => ∀ (slot : Nat) (frei : tree.WaechterFrei env), TypAusdruck env slot tree)
    (fun types items => ∀ slot (frei : items.WaechterFrei env),
      TypBewachter slot (itemCode slot items).code (items.LeseAnforderungen env) (fun _ => True)
        (TupleTemps slot types (items.wert env)))
    (fun _ types items => ∀ slot (frei : items.WaechterFrei env),
      TypBewachter slot (labeledCode slot items).code (items.LeseAnforderungen env) (fun _ => True)
        (TupleTemps slot types (items.wert env)))
    (fun type payload => ∀ slot (frei : payload.WaechterFrei env),
      TypBewachter slot (caseCode slot payload).code (payload.LeseAnforderungen env) (fun _ => True)
        (CaseTemp (type := type) slot (payload.wert env)))
    ?lit ?binary ?trueLit ?falseLit ?«variable» ?negativeLit ?neg ?not ?div ?compare ?logic
    ?arrayValue ?arrayIndex ?tupleValue ?tupleField ?recordValue ?recordField ?variantValue
    ?textLiteral ?textConcat ?textIndex ?substring ?textLength ?optionIsSome
    ?itemsEmpty ?itemsNext ?labeledEmpty ?labeledNext ?payloadNullary ?payloadValue
    type tree slot frei
  case lit => intro value slot frei; exact typ_literal value
  case binary =>
    intros
    rename_i op left right leftIH rightIH slot frei
    exact typ_arithmetic op (leftIH slot frei.1) (rightIH (slot + 1) frei.2)
  case trueLit => intros; rename_i slot frei; exact typ_trueLit
  case falseLit => intros; rename_i slot frei; exact typ_falseLit
  case «variable» =>
    intros
    rename_i ref visible ordinary slot frei
    exact typ_variable ref visible ordinary
  case negativeLit => intro value slot frei; exact typ_negativeLit value
  case neg =>
    intros
    rename_i operand ih slot frei
    exact typ_neg (ih slot frei)
  case not =>
    intros
    rename_i operand ih slot frei
    exact typ_not (ih slot frei)
  case div =>
    intros
    rename_i left right nonzero leftIH rightIH slot frei
    exact typ_div (leftIH slot frei.1) (rightIH (slot + 1) frei.2) nonzero
  case compare =>
    intros
    rename_i op left right leftIH rightIH slot frei
    exact typ_compare op (leftIH slot frei.1) (rightIH (slot + 1) frei.2)
  case logic =>
    intros
    rename_i op left right leftIH rightIH slot frei
    exact typ_logic op (leftIH slot frei.1) (rightIH slot frei.2)
  case arrayValue =>
    intros
    rename_i principal fits ih slot frei
    exact typ_arrayValue principal fits (ih slot frei)
  case arrayIndex =>
    intros
    rename_i base index lower upper baseIH indexIH slot frei
    exact typ_arrayIndex lower upper (baseIH slot frei.1) (indexIH (slot + 1) frei.2)
  case tupleValue =>
    intros
    rename_i firstIH secondIH tailIH slot frei
    exact typ_tupleValue (firstIH slot frei.1) (secondIH (slot + 1) frei.2.1)
      (tailIH (slot + 2) frei.2.2)
  case tupleField =>
    intros
    rename_i index ih slot frei
    exact typ_tupleField (ih slot frei) index
  case recordValue =>
    intros
    rename_i ref items fields fits ih slot frei
    exact typ_recordValue ref items fields fits (ih slot frei)
  case recordField =>
    intros
    rename_i field index written ih slot frei
    exact typ_recordField (ih slot frei) field index written
  case variantValue =>
    intros
    rename_i ref label index written ordinary available payload ih slot frei
    exact typ_variantValue ref label index written ordinary available payload (ih slot frei)
  case textLiteral => intro decoded slot frei; exact typ_textLiteral decoded
  case textConcat =>
    intros
    rename_i left right leftIH rightIH slot frei
    exact typ_textConcat (leftIH slot frei.1) (rightIH (slot + 1) frei.2)
  case textIndex =>
    intros
    rename_i base offset baseIH offsetIH slot frei
    rcases frei with ⟨baseFree, offsetFree, bound⟩
    exact typ_textIndex baseFree offsetFree bound (baseIH slot baseFree) (offsetIH (slot + 1) offsetFree)
  case substring =>
    intros
    rename_i base first last baseIH firstIH lastIH slot frei
    rcases frei with ⟨baseFree, firstFree, lastFree, bound⟩
    exact typ_substring bound (baseIH slot baseFree) (firstIH (slot + 1) firstFree)
      (lastIH (slot + 2) lastFree)
  case textLength =>
    intros
    rename_i ih slot frei
    exact typ_textLength (ih slot frei)
  case optionIsSome =>
    intros
    rename_i ref visible ordinary slot frei
    exact typ_optionIsSome ref visible ordinary
  case itemsEmpty => intros; rename_i slot frei; exact typ_itemsEmpty
  case itemsNext =>
    intros
    rename_i head tail headIH tailIH slot frei
    exact typ_itemsNext (headIH slot frei.1) (tailIH (slot + 1) frei.2)
  case labeledEmpty => intros; rename_i slot frei; exact typ_labeledEmpty
  case labeledNext =>
    intros
    rename_i label head tail headIH tailIH slot frei
    exact typ_labeledNext label (headIH slot frei.1) (tailIH (slot + 1) frei.2)
  case payloadNullary => intros; rename_i parens slot frei; exact typ_payloadNullary parens
  case payloadValue =>
    intros
    rename_i ih slot frei
    exact typ_payloadValue (ih slot frei)

/-- A typed expression evaluation whose guard obligations come only from the expression
    type and the required typed locals, plus the two explicit text checker bounds. -/
theorem expr_ergebnis_typ_ohneWaechter (slot : Nat) (tree : Expr scope type)
    (env : Umgebung scope) (frame : Rahmen) (loaded : frame.laedt (tree.LeseAnforderungen env))
    (active : frame.Aktiv) (pre post : List Befehl) (entry : frame.pc = pre.length)
    (frei : tree.WaechterFrei env) :
    ∃ out, Ausdrucksabschnitt (pre ++ (expr slot tree).code ++ post)
      (pre.length + (expr slot tree).code.length) slot frame out ∧
      out.temp slot = some ⟨type, tree.wert env⟩ :=
  typ_expr env slot tree frei pre post frame entry active loaded trivial

end Gabbro.Core.Ast.InternalState
