/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/EintrittKern.lean
  Subject:   A definition header in the installed program either belongs to a
             synchronous function declaration or registers the cold frame of an
             asynchronous one. A successful entry therefore names a kernel.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.KernInvariante
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.FunktionenHerkunft
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.LaderZaehlungBasis
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.LaderZaehlungStatik

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A definition header emitted by one declaration is either the header of a
    synchronous function, or the cold-frame header of an asynchronous function. -/
private theorem definiere_decl_art {before after : Scope} (d : Decl before after)
    {i : Nat} {name : Identifier} {ps : List (Ty .value)} {res : Option (Ty .value)}
    {g skip : Nat} {m : Bool} {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (inside : i < (LaderDeclCode d).length)
    (lookup : (decl d).code[i]? = some (.definiere name ps res g skip m calls eff)) :
    (∃ kern, findeKern (.step d (UnitBody.done : UnitBody after after)) name = some kern) ∨
      (∃ params : List (Ty .value),
        ps = [(AsyncColdCall.ofParameters name params).layout.type]) := by
  obtain ⟨hi0, _⟩ := LaderDeclCode.definiere_skip d (m := 0) inside lookup
  subst i
  cases d with
  | function fn ordinary parameters result valid measure body distinct returns effects vertrag =>
      left
      have headLookup : (decl (Decl.function fn ordinary parameters result valid measure body
          distinct returns effects vertrag : Decl before before)).code[0]? =
          some (functionInstruction before fn parameters result measure.isSome
            (functionCode result measure body) (declaredEffects effects)) := by
        simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.cons_append, List.getElem?_cons_zero]
      have bEq : functionInstruction before fn parameters result measure.isSome
          (functionCode result measure body) (declaredEffects effects) =
          .definiere name ps res g skip m calls eff :=
        Option.some.inj (headLookup.symm.trans lookup)
      have fnVal : fn.val = name.val := by
        have := congrArg Befehl.funktionsname bEq
        simp only [functionInstruction, Fragment.functionHeader, Befehl.funktionsname] at this
        exact Option.some.inj this
      have fnEq : fn = name := Subtype.ext fnVal
      subst fn
      refine ⟨⟨⟨_, _, body⟩, measure⟩, ?_⟩
      simp only [findeKern, beq_self_eq_true, if_true]
  | asyncFunction args =>
      right
      have headLookup : (decl (Decl.asyncFunction args : Decl before before)).code[0]? =
          some (asyncFunctionHeader args.1.name
            (args.1.parameters.map fun p => (Parameter.written p).type)
            (writtenResult args.1.result) before.length (declaredEffects args.1.effects)
            (asyncPollBody args.1.name
              (args.1.parameters.map fun p => (Parameter.written p).type)
              (functionCode args.1.result none args.1.body))) := by
        simp only [decl, Fragment.mitScope_code, asyncFunctionFragment,
          Fragment.anhaengen, Fragment.einzel, List.cons_append, List.getElem?_cons_zero]
      have bEq : asyncFunctionHeader args.1.name
          (args.1.parameters.map fun p => (Parameter.written p).type)
          (writtenResult args.1.result) before.length (declaredEffects args.1.effects)
          (asyncPollBody args.1.name
            (args.1.parameters.map fun p => (Parameter.written p).type)
            (functionCode args.1.result none args.1.body)) =
          .definiere name ps res g skip m calls eff :=
        Option.some.inj (headLookup.symm.trans lookup)
      have nameVal : name.val = args.1.name.val := by
        have := congrArg Befehl.funktionsname bEq
        simp only [asyncFunctionHeader, Fragment.functionHeader, Befehl.funktionsname] at this
        exact (Option.some.inj this).symm
      have nameEq : name = args.1.name := Subtype.ext nameVal
      subst name
      dsimp only [asyncFunctionHeader, Fragment.functionHeader] at bEq
      cases bEq
      exact ⟨args.1.parameters.map fun p => (Parameter.written p).type, rfl⟩
  | constant cn ordinary written valid value static fits =>
      exfalso
      have headLookup : (expr 0 value).code[0]? =
          some (.definiere name ps res g skip m calls eff) := by
        have headDecl : ((expr 0 value).code ++
            [Befehl.bindeWert 0 written.type true])[0]? =
            some (.definiere name ps res g skip m calls eff) := by
          simpa only [decl, Fragment.mitScope_code, Fragment.anhaengen,
            Fragment.einzel] using lookup
        have within : 0 < (expr 0 value).code.length := by
          cases value <;> simp only [expr, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
            List.length_append, List.length_cons, List.length_nil] <;> omega
        rw [List.getElem?_append_left within] at headDecl
        exact headDecl
      exact Ausdruckscode.keinDefiniere (expr_ausdruckscode 0 value) 0
        (.definiere name ps res g skip m calls eff) headLookup name ps res g skip m calls eff rfl
  | record exported cn fields valid distinct =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code,
        List.getElem?_cons_zero, Option.some.injEq] at lookup
      cases lookup
  | tagged exported cn first tail valid distinct =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code,
        List.getElem?_cons_zero, Option.some.injEq] at lookup
      cases lookup
  | table item =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, tableInstruction,
        List.getElem?_cons_zero, Option.some.injEq] at lookup
      cases lookup
  | effectGroup item =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code,
        List.getElem?_cons_zero, Option.some.injEq] at lookup
      cases lookup
  | environment cn abi row secret =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code,
        List.getElem?_cons_zero, Option.some.injEq] at lookup
      cases lookup

private theorem findeKern_step_of_step_done {before middle after} (first : Decl before middle)
    (rest : UnitBody middle after) {name : Identifier} {kern : FunktionsKern}
    (found : findeKern (.step first (UnitBody.done : UnitBody middle middle)) name = some kern) :
    ∃ kern', findeKern (.step first rest) name = some kern' := by
  cases first with
  | function fn ordinary parameters result valid measure body distinct returns effects vertrag =>
      simp only [findeKern] at found
      split at found
      · rename_i eqn
        cases found
        simp only [findeKern, eqn, if_true]
        exact ⟨⟨⟨_, _, body⟩, measure⟩, rfl⟩
      · cases found
  | _ =>
      simp only [findeKern] at found
      cases found

private theorem findeKern_of_rest {before middle after} (first : Decl before middle)
    (rest : UnitBody middle after) {name : Identifier} {kern : FunktionsKern}
    (found : findeKern rest name = some kern) :
    ∃ kern', findeKern (.step first rest) name = some kern' := by
  cases first with
  | function fn ordinary parameters result valid measure body distinct returns effects vertrag =>
      by_cases same : fn.val == name.val
      · simp only [findeKern, same, if_true]
        exact ⟨⟨⟨_, _, body⟩, measure⟩, rfl⟩
      · simpa only [findeKern, same, if_false] using ⟨kern, found⟩
  | _ => simpa only [findeKern] using ⟨kern, found⟩

/-- A definition header in the installed program either belongs to a synchronous
    function declaration or registers the cold frame of an asynchronous one. -/
private theorem definiere_imUnit_art :
    ∀ {before after : Scope} (tree : UnitBody before after) (off : Nat)
      (pre : List Befehl), pre.length = off →
      ∀ (pc : Nat) (name : Identifier) (ps : List (Ty .value)) (res : Option (Ty .value))
        (g skip : Nat) (m : Bool) (calls : List Rufstelle) (eff : Option (List CarrierEffect)),
      (pre ++ (unitBody tree).code ++ [Befehl.starte mainName, Befehl.ende])[pc]? =
          some (Befehl.definiere name ps res g skip m calls eff) →
      (∃ sp ∈ LaderSpans tree off, sp.1 ≤ pc ∧ pc < sp.2) →
      (∃ kern, findeKern tree name = some kern) ∨
        (∃ params : List (Ty .value),
          ps = [(AsyncColdCall.ofParameters name params).layout.type]) := by
  intro before after tree
  induction tree with
  | done =>
      intro off pre hlen pc name ps res g skip m calls eff lookup here
      simp only [unitBody, Fragment.leer, List.nil_append, List.append_nil] at lookup
      rcases here with ⟨sp, spMem, lo, hi⟩
      simp only [LaderSpans, List.mem_cons, List.not_mem_nil, or_false] at spMem
      rcases spMem with rfl | rfl
      · have pcEq : pc = off := by omega
        subst pc
        have lk : [Befehl.starte mainName, Befehl.ende][0]? =
            some (Befehl.definiere name ps res g skip m calls eff) := by
          rw [List.getElem?_append_right (by omega : pre.length ≤ off)] at lookup
          have idx : off - pre.length = 0 := by omega
          rw [idx] at lookup
          exact lookup
        simp only [List.getElem?_cons_zero, Option.some.injEq] at lk
        cases lk
      · have pcEq : pc = off + 1 := by omega
        subst pc
        rw [List.getElem?_append_right (by omega : pre.length ≤ off + 1)] at lookup
        have idx : off + 1 - pre.length = 1 := by omega
        rw [idx] at lookup
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at lookup
        cases lookup
  | @step before middle after first rest ih =>
      intro off pre hlen pc name ps res g skip m calls eff lookup here
      rcases here with ⟨sp, spMem, lo, hi⟩
      simp only [LaderSpans, List.mem_append, List.mem_singleton] at spMem
      rcases spMem with spFirst | spRest
      · subst sp
        have bandLe : (LaderDeclCode first).length ≤ (decl first).code.length :=
          LaderDeclCode.laenge_le first
        have iEq : pc - off < (LaderDeclCode first).length := by omega
        have declLookup : (decl first).code[pc - off]? =
            some (Befehl.definiere name ps res g skip m calls eff) := by
          have lookup1 : ((pre ++ (decl first).code) ++
              ((unitBody rest).code ++ [Befehl.starte mainName, Befehl.ende]))[pc]? =
              some (Befehl.definiere name ps res g skip m calls eff) := by
            simpa only [unitBody, Fragment.anhaengen, List.append_assoc] using lookup
          have hle2 : pc < off + (decl first).code.length := by omega
          rw [List.getElem?_append_left (by simp only [List.length_append]; omega)] at lookup1
          rw [List.getElem?_append_right (by omega : pre.length ≤ pc)] at lookup1
          simpa only [hlen, Nat.add_sub_cancel_left] using lookup1
        rcases definiere_decl_art first iEq declLookup with ⟨kern, found⟩ | ⟨params, cold⟩
        · left
          exact findeKern_step_of_step_done first rest found
        · right
          exact ⟨params, cold⟩
      · have ihHere : ∃ sp ∈ LaderSpans rest (off + (decl first).code.length),
            sp.1 ≤ pc ∧ pc < sp.2 := ⟨sp, spRest, lo, hi⟩
        have preLen : (pre ++ (decl first).code).length = off + (decl first).code.length := by
          rw [List.length_append, hlen]
        have lookup' : ((pre ++ (decl first).code) ++ (unitBody rest).code ++
            [Befehl.starte mainName, Befehl.ende])[pc]? =
              some (Befehl.definiere name ps res g skip m calls eff) := by
          simpa only [unitBody, Fragment.anhaengen, List.append_assoc] using lookup
        rcases ih (off + (decl first).code.length) (pre ++ (decl first).code) preLen
            pc name ps res g skip m calls eff lookup' ihHere with ⟨kern, found⟩ | ⟨params, cold⟩
        · left
          exact findeKern_of_rest first rest found
        · right
          exact ⟨params, cold⟩

/-- Every definition header in the installed program belongs either to a
    synchronous function declaration or to an asynchronous one. -/
theorem definiere_imProgramm_art (u : Ast.Unit) {pc : Nat} {name : Identifier}
    {ps : List (Ty .value)} {res : Option (Ty .value)} {g skip : Nat} {m : Bool}
    {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (lookup : (programm u).code[pc]? = some (Befehl.definiere name ps res g skip m calls eff)) :
    (∃ kern, findeKern u.2 name = some kern) ∨
      (∃ params : List (Ty .value),
        ps = [(AsyncColdCall.ofParameters name params).layout.type]) := by
  have here : LaderPcUnit u pc :=
    Gabbro.Core.Ast.InternalState.laderPcUnit_beiDefiniere u lookup
  have codeEq : (programm u).code = (unitBody u.2).code ++
      [Befehl.starte mainName, Befehl.ende] := by
    simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
      List.append_assoc, List.singleton_append]
  rw [codeEq] at lookup
  rcases here with ⟨sp, spMem, lo, hi⟩
  exact definiere_imUnit_art u.2 0 [] rfl pc name ps res g skip m calls eff lookup ⟨sp, spMem, lo, hi⟩

/-- The generated cold-frame parameter is never an entry parameter: it is a
    private variant, not an owned region, and the entry slot list is nonempty. -/
theorem eintrittArgumente_coldframe_none (r : Rahmen) (name : Identifier)
    (params : List (Ty .value)) :
    r.eintrittArgumente [(AsyncColdCall.ofParameters name params).layout.type] = none := by
  unfold Rahmen.eintrittArgumente
  have notEmpty : [(AsyncColdCall.ofParameters name params).layout.type] ≠ ([] : List (Ty .value)) := by
    exact List.cons_ne_nil _ _
  simp only [notEmpty, if_false]
  have notOwned :
      ((AsyncColdCall.ofParameters name params).layout.type == (Ty.ownedRegion : Ty .value)) = false := by
    apply beq_eq_false_iff_ne.mpr
    dsimp only [AsyncFrameLayout.type, variantValueType]
    intro same
    cases same
  simp only [List.all_cons, List.all_nil, Bool.true_and, notOwned, Bool.false_and,
    Bool.false_eq_true, if_false]

private theorem eintrittArgumente_felder {r entry : Rahmen} {types : List (Ty .value)}
    (prepared : r.eintrittArgumente types = some entry) :
    entry.funktion = r.funktion ∧ entry.fortsetzungen = r.fortsetzungen := by
  unfold Rahmen.eintrittArgumente at prepared
  by_cases empty : types = []
  · simp only [empty, if_true] at prepared
    cases prepared
    exact ⟨rfl, rfl⟩
  · simp only [empty, if_false] at prepared
    by_cases fits : types.all (fun ty => ty == .ownedRegion) &&
        types.length ≤ r.arrivalRegions.length
    · simp only [fits, if_true] at prepared
      cases prepared
      exact ⟨rfl, rfl⟩
    · simp only [fits, if_false] at prepared
      cases prepared

theorem lokalMitFeldern {u : Ast.Unit} {r r' : Rahmen}
    (h : KernInvariante u r)
    (funEq : r'.funktion = r.funktion) (stackEq : r'.fortsetzungen = r.fortsetzungen) :
    KernInvariante u r' := by
  constructor
  · intro name named
    exact h.1 name (funEq.symm.trans named)
  · intro k mem name named
    exact h.2 k (stackEq ▸ mem) name named

theorem lokalHalt {u : Ast.Unit} {r : Rahmen}
    (h : KernInvariante u r) (reason : Abschluss) :
    KernInvariante u (r.halt reason) :=
  lokalMitFeldern h (by rfl) (by rfl)

theorem lokalRufFelder (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value)) :
    ((r.ruf name args bind).funktion = r.funktion ∧
        (r.ruf name args bind).fortsetzungen = r.fortsetzungen) ∨
    ((r.ruf name args bind).funktion = some name ∧
        (r.ruf name args bind).fortsetzungen = InternalState.KontVonRuf r bind :: r.fortsetzungen) := by
  unfold Rahmen.ruf
  cases bind <;> simp only [Id.run]
  all_goals
    have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
    simp only [pureRahmen, InternalState.KontVonRuf]
    repeat' first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ | split

theorem lokalRuf {u : Ast.Unit} {r : Rahmen}
    (h : KernInvariante u r) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value))
    (target : ∃ kern, findeKern u.2 name = some kern) :
    KernInvariante u (r.ruf name args bind) := by
  rcases lokalRufFelder r name args bind with ⟨funEq, stackEq⟩ | ⟨funEq, stackEq⟩
  · exact lokalMitFeldern h funEq stackEq
  · constructor
    · intro nm named
      rw [funEq] at named
      cases named
      exact target
    · intro k mem nm named
      rw [stackEq] at mem
      rcases List.mem_cons.mp mem with head | tail
      · subst k
        simp only [InternalState.KontVonRuf] at named
        exact h.1 nm named
      · exact h.2 k tail nm named

/-- A successful `.starte name` entering a fresh function names a kernel. The
    invariant is transported directly so that a halting start keeps the old
    frame's invariant. -/
theorem KernInvariante.starteMitHerkunft {u : Ast.Unit} {r : Rahmen}
    (h : KernInvariante u r) (herkunft : FunktionenHerkunft u r) (name : Identifier) :
    KernInvariante u ((Befehl.starte name).auswerten r) := by
  unfold Befehl.auswerten
  simp only [Id.run]
  have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
  simp only [pureRahmen]
  repeat' first | exact lokalHalt h _ | split
  obtain ⟨funEq, stackEq⟩ := eintrittArgumente_felder (r := r) (by assumption)
  obtain ⟨target, entry, hfinde, hentry⟩ : ∃ (target : Funktion) (entry : Rahmen),
      Funktion.finde r.funktionen name = some target ∧
      r.eintrittArgumente target.parameter = some entry := by
    exact ⟨_, _, by assumption, by assumption⟩
  have targetMem : target ∈ r.funktionen := by
    unfold Funktion.finde at hfinde
    exact List.mem_of_find?_eq_some hfinde
  obtain ⟨d, skip, lookup, address⟩ := herkunft target targetMem
  have targetNameVal : target.name.val = name.val := by
    unfold Funktion.finde at hfinde
    exact beq_iff_eq.mp (List.find?_some
      (p := fun f : Funktion => f.name.val == name.val) hfinde)
  have targetNameEq : target.name = name := Subtype.ext targetNameVal
  have targetKernel : ∃ kern, findeKern u.2 name = some kern := by
    rcases definiere_imProgramm_art u lookup with ⟨kern, found⟩ | ⟨params, cold⟩
    · exact ⟨kern, by simpa only [targetNameEq] using found⟩
    · exfalso
      have parameterEq : target.parameter = [(AsyncColdCall.ofParameters name params).layout.type] := by
        rw [cold, targetNameEq]
      rw [parameterEq] at hentry
      rw [eintrittArgumente_coldframe_none] at hentry
      cases hentry
  exact lokalRuf (lokalMitFeldern h funEq stackEq) name _ _ targetKernel

end Gabbro.Core.Beobachtung
