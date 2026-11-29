/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/TypAusdruckAggregate.lean
  Subject:   The aggregate and control forms of the guard-free typed expression walk.
             No definition, model or pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypAusdruckBeweis

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog ExpressionAggregates

variable {scope : Scope} {env : Umgebung scope} {slot : Nat}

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
      exact loaded i v (by
        simp only [List.mem_append]
        exact Or.inl (by simpa only [List.mem_append] using mem))
    · intro frame loaded i v mem
      exact loaded i v (by
        simp only [List.mem_append]
        exact Or.inr mem)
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

end Gabbro.Core.Ast.InternalState
