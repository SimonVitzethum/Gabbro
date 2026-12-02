module

public import Core.Annahme.Klausel.Vertrag.Daten
public import Core.Annahme.Klausel.Vertrag.Vereinbarung
public import Core.Annahme.Klausel.Vc.Accept
public import Core.Ast.Declaration.UnitCalls
public import Core.Ast.Declaration.Vertrag.Klauseln
public import Core.Sicherheit.Base.Elab.Translation

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vertrag

open Gabbro.Core.Ast
open Gabbro.Core.Base
open Vc

/-- Decidable integer-precision of terms. -/
def intTermOkB : Term → Bool
  | .intLit _ => true
  | .intVar _ => true
  | .oldIntVar _ => false
  | .intAdd a b => intTermOkB a && intTermOkB b
  | .intNeg a => intTermOkB a
  | .intMulConst _ a => intTermOkB a
  | .boolLit _ => true
  | .boolVar _ => false
  | .bitLit _ _ => true
  | .bitVar _ => false
  | .bitAdd _ _ => false
  | .bitNot _ => false
  | .arrVar _ => false
  | .arrSelect _ _ => false
  | .arrStore _ _ _ => false
  | .ufApp _ _ _ => false
  | .setVar _ => false
  | .setEmpty => true
  | .setInsert _ _ => false
  | .setCard _ => false
  | .intMul a b => intTermOkB a && intTermOkB b

/-- Decidable integer-precision of formulas. -/
def intFormOkB : Form → Bool
  | .truth => true
  | .falsity => true
  | .notF f => intFormOkB f
  | .andF a b => intFormOkB a && intFormOkB b
  | .orF a b => intFormOkB a && intFormOkB b
  | .impF a b => intFormOkB a && intFormOkB b
  | .eqF a b => intTermOkB a && intTermOkB b
  | .leF a b => intTermOkB a && intTermOkB b
  | .ltF a b => intTermOkB a && intTermOkB b
  | .memF _ _ => false
  | .forallIntF _ _ _ _ => false
  | .forallIndexF _ _ _ => false
  | .forallSetF _ _ _ => false

theorem intTermOkB_korrekt (t : Term) : intTermOkB t = true ↔ intTermOk t := by
  induction t with
  | intLit _ => simp only [intTermOkB, intTermOk, Bool.false_eq_true] <;> decide
  | intVar _ => simp only [intTermOkB, intTermOk, Bool.false_eq_true] <;> decide
  | oldIntVar _ => simp only [intTermOkB, intTermOk, Bool.false_eq_true] <;> decide
  | intAdd a b iha ihb => simp only [intTermOkB, intTermOk, iha, ihb, Bool.and_eq_true]
  | intNeg a ih => simp only [intTermOkB, intTermOk, ih]
  | intMulConst _ a ih => simp only [intTermOkB, intTermOk, ih]
  | boolLit _ => simp only [intTermOkB, intTermOk, Bool.false_eq_true] <;> decide
  | boolVar _ => simp only [intTermOkB, intTermOk, Bool.false_eq_true] <;> decide
  | bitLit _ _ => simp only [intTermOkB, intTermOk, Bool.false_eq_true] <;> decide
  | bitVar _ => simp only [intTermOkB, intTermOk, Bool.false_eq_true] <;> decide
  | bitAdd _ _ => simp only [intTermOkB, intTermOk, Bool.false_eq_true] <;> decide
  | bitNot _ => simp only [intTermOkB, intTermOk, Bool.false_eq_true] <;> decide
  | arrVar _ => simp only [intTermOkB, intTermOk, Bool.false_eq_true] <;> decide
  | arrSelect _ _ _ => simp only [intTermOkB, intTermOk, Bool.false_eq_true] <;> decide
  | arrStore _ _ _ _ => simp only [intTermOkB, intTermOk, Bool.false_eq_true] <;> decide
  | ufApp _ _ _ => simp only [intTermOkB, intTermOk, Bool.false_eq_true] <;> decide
  | setVar _ => simp only [intTermOkB, intTermOk, Bool.false_eq_true] <;> decide
  | setEmpty => simp only [intTermOkB, intTermOk, Bool.false_eq_true] <;> decide
  | setInsert _ _ => simp only [intTermOkB, intTermOk, Bool.false_eq_true] <;> decide
  | setCard _ => simp only [intTermOkB, intTermOk, Bool.false_eq_true] <;> decide
  | intMul a b iha ihb => simp only [intTermOkB, intTermOk, iha, ihb, Bool.and_eq_true]

theorem intFormOkB_korrekt (f : Form) : intFormOkB f = true ↔ intFormOk f := by
  induction f with
  | truth => simp only [intFormOkB, intFormOk, Bool.false_eq_true] <;> decide
  | falsity => simp only [intFormOkB, intFormOk, Bool.false_eq_true] <;> decide
  | notF f ih => simp only [intFormOkB, intFormOk, ih]
  | andF a b iha ihb => simp only [intFormOkB, intFormOk, iha, ihb, Bool.and_eq_true]
  | orF a b iha ihb => simp only [intFormOkB, intFormOk, iha, ihb, Bool.and_eq_true]
  | impF a b iha ihb => simp only [intFormOkB, intFormOk, iha, ihb, Bool.and_eq_true]
  | eqF a b => simp only [intFormOkB, intFormOk, intTermOkB_korrekt, Bool.and_eq_true]
  | leF a b => simp only [intFormOkB, intFormOk, intTermOkB_korrekt, Bool.and_eq_true]
  | ltF a b => simp only [intFormOkB, intFormOk, intTermOkB_korrekt, Bool.and_eq_true]
  | memF _ _ => simp only [intFormOkB, intFormOk, Bool.false_eq_true] <;> decide
  | forallIntF _ _ _ _ => simp only [intFormOkB, intFormOk, Bool.false_eq_true] <;> decide
  | forallIndexF _ _ _ => simp only [intFormOkB, intFormOk, Bool.false_eq_true] <;> decide
  | forallSetF _ _ _ => simp only [intFormOkB, intFormOk, Bool.false_eq_true] <;> decide

/-- Written names of one access form in statement position. -/
def schreibtNamenZugriff : Access before after → List (List Char)
  | .store region _ _ _ _ _ => [region.binding.name.val]
  | .swap _ _ _ _ region _ _ _ _ _ => [region.binding.name.val]
  | .vergleicheTausche _ _ _ _ region _ _ _ _ _ _ => [region.binding.name.val]
  | .holeUndAddiere _ _ _ _ region _ _ _ _ _ => [region.binding.name.val]
  | .veroeffentliche region _ _ _ _ _ => [region.binding.name.val]
  | .load _ _ _ _ _ _ _ _ _ => []
  | .erwarte _ _ _ _ _ _ _ _ _ _ => []
  | .zaun _ => []

mutual

/-- Written names of a statement: assignment targets and written region owners. -/
def schreibtNamenAnweisung : Stmt result before after → List (List Char)
  | .assignVar ref _ _ _ _ => [ref.binding.name.val]
  | .assignField ref _ _ _ _ _ _ _ => [ref.binding.name.val]
  | .ite _ yes no => schreibtNamenRumpf yes ++ schreibtNamenRumpf no
  | .variantMatch _ arms => schreibtNamenArme arms
  | .whileBounded _ _ _ _ _ body => schreibtNamenRumpf body
  | .forRange _ _ _ _ _ _ body => schreibtNamenRumpf body
  | .forever _ body => schreibtNamenRumpf body
  | .access form => schreibtNamenZugriff form
  | _ => []

/-- Written names of a block. -/
def schreibtNamenBlock : Block result before after → List (List Char)
  | .done => []
  | .step first rest => schreibtNamenAnweisung first ++ schreibtNamenBlock rest

/-- Written names of a braced body. -/
def schreibtNamenRumpf : BracedBlock result before → List (List Char)
  | .braces body => schreibtNamenBlock body

/-- Written names of variant arms. -/
def schreibtNamenArme :
    VariantArms result scope allowed labels payloads → List (List Char)
  | .done => []
  | .nullary _ _ body rest => schreibtNamenRumpf body ++ schreibtNamenArme rest
  | .payload _ _ _ body rest => schreibtNamenRumpf body ++ schreibtNamenArme rest
  | .wildcard body _ _ => schreibtNamenRumpf body

end

/-- A kept name is retained when the body never writes it. -/
def haeltGeprueft (geschrieben : List (List Char)) (name : Identifier) : Bool :=
  !geschrieben.contains name.val

/-- Name-level call edges of a unit: caller to callee. -/
def ruftAufEinheit : UnitBody before after → List (List Char × List Char)
  | .done => []
  | .step (.function name _ _ _ _ _ body _ _ _ _) rest =>
      body.callSites.map (fun site => (name.val, site.call.name.val)) ++ ruftAufEinheit rest
  | .step (.asyncFunction args) rest =>
      args.1.body.callSites.map (fun site => (args.1.name.val, site.call.name.val)) ++ ruftAufEinheit rest
  | .step (.constant ..) rest | .step (.record ..) rest | .step (.tagged ..) rest
  | .step (.table ..) rest | .step (.effectGroup ..) rest | .step (.environment ..) rest =>
      ruftAufEinheit rest

/-- Bounded name-level reachability through the call graph. Zero fuel reaches
    nothing: a recursive cycle needs at least one edge. -/
def erreichbarNamen : Nat → List (List Char × List Char) → List Char → List Char → Bool
  | 0, _, _, _ => false
  | fuel + 1, kanten, ziel, name =>
      (kanten.filter (fun kante => kante.1 == name)).any (fun kante =>
        kante.2 == ziel || erreichbarNamen fuel kanten ziel kante.2)

/-- A function is recursive when it reaches itself along at least one edge. -/
def istRekursiv (kanten : List (List Char × List Char)) (name : List Char) : Bool :=
  erreichbarNamen (kanten.length + 1) kanten name name

/-- The declared measures of a unit, by function name. -/
def fnMass : UnitBody before after → List (Identifier × Bool)
  | .done => []
  | .step (.function name _ _ _ _ mass _ _ _ _ _) rest =>
      (name, mass.isSome) :: fnMass rest
  | .step (.asyncFunction args) rest =>
      (args.1.name, args.1.measure.isSome) :: fnMass rest
  | .step (.constant ..) rest | .step (.record ..) rest | .step (.tagged ..) rest
  | .step (.table ..) rest | .step (.effectGroup ..) rest | .step (.environment ..) rest =>
      fnMass rest

/-- Every call edge starts at a declared function. -/
theorem ruftAuf_quelle : ∀ (u : UnitBody before after) (n c : List Char),
    (n, c) ∈ ruftAufEinheit u → ∃ id : Identifier, ∃ m : Bool, id.val = n ∧ (id, m) ∈ fnMass u := by
  intro u
  induction u with
  | done =>
      intro n c mem
      exact (List.not_mem_nil mem).elim
  | step first rest ih =>
      intro n c mem
      cases first with
      | function name _ _ _ _ decreases _ _ _ _ _ =>
          simp only [ruftAufEinheit, List.mem_append, fnMass, List.mem_cons] at mem ⊢
          rcases mem with hmem | hmem
          · obtain ⟨site, _, heq⟩ := List.mem_map.mp hmem
            obtain ⟨rfl, _⟩ := heq
            exact ⟨name, _, rfl, Or.inl rfl⟩
          · obtain ⟨id, m, hname, hmem⟩ := ih n c hmem
            exact ⟨id, m, hname, Or.inr hmem⟩
      | asyncFunction args =>
          simp only [ruftAufEinheit, List.mem_append, fnMass, List.mem_cons] at mem ⊢
          rcases mem with hmem | hmem
          · obtain ⟨site, _, heq⟩ := List.mem_map.mp hmem
            obtain ⟨rfl, _⟩ := heq
            exact ⟨args.1.name, _, rfl, Or.inl rfl⟩
          · obtain ⟨id, m, hname, hmem⟩ := ih n c hmem
            exact ⟨id, m, hname, Or.inr hmem⟩
      | constant | record | tagged | table | effectGroup | environment =>
          simp only [ruftAufEinheit, fnMass] at mem ⊢
          exact ih n c mem

/-- A closed formula decides to valid. -/
def entscheidetGueltig (φ : Formula) : Bool :=
  match decide φ with
  | .valid => true
  | .counterexample _ => false

/-- The translated and integer-precise requires formula of a contract.
    Only parameter slots may occur. -/
def brauchtFormel {scope : Scope} (parameters : List (Parameter scope))
    (v : FnVertrag scope parameters) : Option Formula :=
  match v.braucht with
  | none => some ⟨⟨[], []⟩, .truth⟩
  | some e =>
      match bedingungFormel parameters e with
      | none => none
      | some φ =>
          if intFormOkB φ.body && (fVForm φ.body).all (· < parameters.length) then some φ
          else none

/-- The translated ensures formula of a contract, read from the entry snapshot.
    Only parameter slots may occur; the entry snapshot needs no substitution
    link, so non-integer shapes stay allowed here. -/
def gibtFormel {scope : Scope} (parameters : List (Parameter scope))
    (v : FnVertrag scope parameters) : Option Formula :=
  match v.gibt with
  | none => some ⟨⟨[], []⟩, .truth⟩
  | some e =>
      match bedingungFormel parameters e with
      | none => none
      | some φ =>
          let alt : Formula := ⟨φ.sig, shiftOldForm φ.body⟩
          if (fVForm alt.body).all (· < parameters.length) then some alt
          else none

/-- The clause sort of a caller scope, total: unsupported sorts map to a
    singleton dummy. Unread slots never affect a decided condition. -/
def sortOfTyTotal : Ty .value → ClauseSort
  | .int lo hi => .int lo hi
  | .bool => .bool
  | .array element count =>
      match sortOfTy element with
      | some elem => .array 0 ((count : Int) - 1) elem
      | none => .int 0 0
  | _ => .int 0 0

/-- The total signature over a scope. -/
def sigOfScopeTotal (scope : Scope) : Signature :=
  ⟨scope.map (fun b => sortOfTyTotal b.type), []⟩

/-- The requires VC at one call site: argument terms substituted into the
    shifted precondition, decided over caller and entry sorts. -/
def brauchtVCInstanz (m n : Nat) (argTerms : List Term) (φ : Formula)
    (callerSig entrySig : Signature) : Option VC :=
  if !(argTerms.all fun t => intTermOkB t) then none
  else if !(argTerms.all fun t => (fVT t).all (· < m)) then none
  else match ersetzeArgumente m n argTerms φ with
  | none => none
  | some ψ =>
      if intFormOkB ψ.body then
        some ⟨.requires, ⟨⟨callerSig.vars ++ entrySig.vars, []⟩, ψ.body⟩⟩
      else none

/-- Contract lookup by callee name. -/
def findeVertrag (eintraege : List VertragEintrag) (name : Identifier) : Option VertragEintrag :=
  eintraege.find? (fun e => e.name.val == name.val)

/-- The requires VCs of all contracted call sites of a unit. `none` refuses. -/
def brauchtVCs (u : Ast.Unit) : Option (List VC) :=
  let eintraege := u.2.vertraege
  u.2.callSites.foldl (fun acc site =>
    match acc with
    | none => none
    | some vcs =>
        match findeVertrag eintraege site.call.name with
        | none => some vcs
        | some e =>
            match brauchtFormel e.parameters e.vertrag with
            | none => none
            | some φ =>
                match site.call.args.mapM (fun arg => termOfExpr arg.2) with
                | none => none
                | some argTerms =>
                    let callerSig := sigOfScopeTotal site.scope
                    match sigOfScope (functionScope e.scope e.parameters) with
                    | none => none
                    | some entrySig =>
                        match brauchtVCInstanz callerSig.vars.length e.parameters.length
                            argTerms φ callerSig entrySig with
                        | none => none
                        | some vc => some (vc :: vcs)) (some [])

/-- The end-of-body scope length of a base block. -/
def bblockEndLen {result : Option (Ty .value)} {before after : Scope}
    (_ : BBlock result before after) : Nat :=
  after.length

/-- The end-of-body scope length of a base body. -/
def bracedEndLen {result : Option (Ty .value)} {before : Scope}
    (b : BBraced result before) : Nat :=
  match b with
  | .braces body => bblockEndLen body

/-- The ensures VC of one function: its body must establish the postcondition
    from the precondition. The generated precondition reads entry values
    through the old snapshot; unshifting it to the current snapshot keeps
    the check exact on the diagonal the run link uses. Call-free bodies
    only; nested contracts are open. -/
def gibtVC {scope : Scope} (parameters : List (Parameter scope))
    {result : Option WrittenType}
    (body : BracedBlock (writtenResult result) (functionScope scope parameters))
    (braucht gibt : Formula) : Option VC :=
  match body.callSites with
  | _ :: _ => none
  | [] =>
      let base := body.toBase
      let k := bracedEndLen base - (functionScope scope parameters).length
      let post := verschiebeFormula k ⟨gibt.sig, gibt.body⟩
      let ctx : SpecEnv := ⟨gibt, ⟨gibt.sig, .truth⟩, ⟨gibt.sig, .truth⟩⟩
      match base with
      | .braces block =>
          match wpBlock ctx block post with
          | none => none
          | some (pre, vcs) =>
              if vcs.all (fun vc => entscheidetGueltig vc.formula) then
                some ⟨.ensures, ⟨braucht.sig, .impF braucht.body (unshiftOldForm pre.body)⟩⟩
              else none

/-- A contract is empty when it constrains nothing. -/
def vertragLeer {scope : Scope} {parameters : List (Parameter scope)}
    (v : FnVertrag scope parameters) : Bool :=
  match v.braucht, v.gibt, v.haelt with
  | none, none, [] => true
  | _, _, _ => false

/-- The ensures VCs of all contracted functions, walked with their bodies. -/
def gibtVCsGehen : UnitBody before after → Option (List VC)
  | .done => some []
  | .step (.function _ _ parameters _ _ _ body _ _ _ vertrag) rest =>
      match gibtVCsGehen rest with
      | none => none
      | some vcs =>
          if vertragLeer vertrag then some vcs
          else
            match brauchtFormel parameters vertrag, gibtFormel parameters vertrag with
            | some braucht, some gibt =>
                match gibtVC parameters body braucht gibt with
                | none => none
                | some vc => some (vc :: vcs)
            | _, _ => none
  | .step (.asyncFunction args) rest =>
      match gibtVCsGehen rest with
      | none => none
      | some vcs =>
          if vertragLeer args.1.vertrag then some vcs
          else
            match brauchtFormel args.1.parameters args.1.vertrag,
                gibtFormel args.1.parameters args.1.vertrag with
            | some braucht, some gibt =>
                match gibtVC args.1.parameters args.1.body braucht gibt with
                | none => none
                | some vc => some (vc :: vcs)
            | _, _ => none
  | .step (.constant ..) rest | .step (.record ..) rest | .step (.tagged ..) rest
  | .step (.table ..) rest | .step (.effectGroup ..) rest | .step (.environment ..) rest =>
      gibtVCsGehen rest

/-- The ensures VCs of all contracted functions of a unit. -/
def gibtVCs (u : Ast.Unit) : Option (List VC) :=
  gibtVCsGehen u.2

/-- The frame check of all contracted functions, walked with their bodies. -/
def keepsGehen : UnitBody before after → Bool
  | .done => true
  | .step (.function _ _ _ _ _ _ body _ _ _ vertrag) rest =>
      vertrag.haelt.all (fun n => haeltGeprueft (schreibtNamenRumpf body) n.val) && keepsGehen rest
  | .step (.asyncFunction args) rest =>
      args.1.vertrag.haelt.all (fun n => haeltGeprueft (schreibtNamenRumpf args.1.body) n.val) &&
        keepsGehen rest
  | .step (.constant ..) rest | .step (.record ..) rest | .step (.tagged ..) rest
  | .step (.table ..) rest | .step (.effectGroup ..) rest | .step (.environment ..) rest =>
      keepsGehen rest

/-- The recursion check: every recursive function carries a measure. -/
def dropsGehen : UnitBody before after → List (List Char × List Char) → Bool
  | .done, _ => true
  | .step (.function name _ _ _ _ decreases _ _ _ _ _) rest, kanten =>
      (!istRekursiv kanten name.val || decreases.isSome) && dropsGehen rest kanten
  | .step (.asyncFunction args) rest, kanten =>
      (!istRekursiv kanten args.1.name.val) && dropsGehen rest kanten
  | .step (.constant ..) rest, kanten | .step (.record ..) rest, kanten
  | .step (.tagged ..) rest, kanten | .step (.table ..) rest, kanten
  | .step (.effectGroup ..) rest, kanten | .step (.environment ..) rest, kanten =>
      dropsGehen rest kanten

/-- Every declared function passes its own recursion check. -/
theorem dropsGehen_namen : ∀ (u : UnitBody before after)
    (kanten : List (List Char × List Char)),
    dropsGehen u kanten = true →
    ∀ (nm : Identifier) (m : Bool), (nm, m) ∈ fnMass u →
      ((!istRekursiv kanten nm.val || m) = true) := by
  intro u
  induction u with
  | done =>
      intro kanten h nm m mem
      exact (List.not_mem_nil mem).elim
  | step first rest ih =>
      intro kanten h nm m mem
      cases first with
      | function name _ _ _ _ decreases _ _ _ _ _ =>
          simp only [dropsGehen, fnMass] at h mem ⊢
          simp only [Bool.and_eq_true] at h
          obtain ⟨hhead, htail⟩ := h
          simp only [List.mem_cons] at mem ⊢
          rcases mem with hmem | mem
          · have hnm : nm = name := congrArg Prod.fst hmem
            have hm : m = decreases.isSome := congrArg Prod.snd hmem
            subst hnm; subst hm
            exact hhead
          · exact ih _ htail _ _ mem
      | asyncFunction args =>
          simp only [dropsGehen, fnMass] at h mem ⊢
          simp only [Bool.and_eq_true] at h
          obtain ⟨hhead, htail⟩ := h
          simp only [List.mem_cons] at mem ⊢
          rcases mem with hmem | mem
          · have hnm : nm = args.1.name := congrArg Prod.fst hmem
            have hm : m = args.1.measure.isSome := congrArg Prod.snd hmem
            subst hnm; subst hm
            rw [hhead, Bool.true_or]
          · exact ih _ htail _ _ mem
      | constant | record | tagged | table | effectGroup | environment =>
          simp only [dropsGehen, fnMass] at h mem ⊢
          exact ih _ h _ _ mem

/-- All recursion measures of a unit. -/
def pruefeDrops (u : Ast.Unit) : Bool :=
  dropsGehen u.2 (ruftAufEinheit u.2)

/-- Every contract closes its measures with the `nat` principle. -/
def pruefeFolge (u : Ast.Unit) : Bool :=
  u.2.vertraege.all (fun e => match e.vertrag.folge with | .nat => true | _ => false)

/-- All verification conditions of the contracts of a unit. -/
def sammleVCs (u : Ast.Unit) : Option (List VC) :=
  match brauchtVCs u, gibtVCs u with
  | some ns, some gs => some (ns ++ gs)
  | _, _ => none

/-- The contract checker: every VC decides valid and every side check passes. -/
def pruefeVertrag (u : Ast.Unit) : Bool :=
  pruefeFolge u &&
    (match sammleVCs u with
    | none => false
    | some vcs =>
        vcs.all (fun vc => entscheidetGueltig vc.formula) &&
          keepsGehen u.2 && pruefeDrops u)

/-- Every recursive function of a checked unit carries a measure. -/
theorem pruefeDrops_bedeutet (u : Ast.Unit) (h : pruefeDrops u = true)
    (name : Identifier) (hrec : istRekursiv (ruftAufEinheit u.2) name.val = true) :
    ∃ m : Bool, (∃ id : Identifier, id.val = name.val ∧ (id, m) ∈ fnMass u.2) ∧ m = true := by
  have hreach := hrec
  unfold istRekursiv at hreach
  simp only [← Nat.succ_eq_add_one, erreichbarNamen] at hreach
  obtain ⟨kante, hmem, -⟩ := List.any_eq_true.mp hreach
  obtain ⟨a, b⟩ := kante
  obtain ⟨hmem', hfilter⟩ := List.mem_filter.mp hmem
  have heq : a = name.val := beq_iff_eq.mp hfilter
  rw [heq] at hmem'
  obtain ⟨id, m, hid, hfnmass⟩ := ruftAuf_quelle u.2 name.val b hmem'
  refine ⟨m, ⟨id, hid, hfnmass⟩, ?_⟩
  have hdrop : dropsGehen u.2 (ruftAufEinheit u.2) = true := h
  have hcheck := dropsGehen_namen u.2 (ruftAufEinheit u.2) hdrop id m hfnmass
  rw [hid, hrec] at hcheck
  have h1 : ((!true : Bool) || m) = m := by cases m <;> rfl
  rw [h1] at hcheck
  exact hcheck

/-- The checker decision with refusal evidence. -/
def pruefeVertragEntscheidung (u : Ast.Unit) : Option ClauseDecision :=
  sammleVCs u |>.map acceptVcs

end Gabbro.Core.Annahme.Klausel.Vertrag
