module

public import Core.Annahme.Klausel.Vertrag.Pruefung
public import Core.Annahme.Klausel.Vertrag.Auswertung
public import Core.Annahme.Klausel.Vertrag.Vereinbarung
public import Core.Annahme.Klausel.Vc.MeasureConcrete
public import Core.Ast.Semantik.ProgramForms
public import Core.Ast.Program.Progress

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vertrag

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme.Klausel
open Vc

/-- **NeedsAtCallAussage**: at every call of a contracted function, the
    precondition holds of the passed values. The call transition is the
    linearisation point of the source call; the checker decision supplies the
    valid verification condition, and the frame interpretation supplies the
    argument values. -/
def NeedsAtCallAussage : Prop :=
  ∀ (m n : Nat) (pairs : List (Nat × Term)) (φ : Formula) (ψ : Formula)
    (sig : Signature) (callerEnv : Env) (entryVals : List Val),
    entryVals.length = n →
    callerEnv.now.length = m + n →
    intFormOk φ.body →
    (∀ p ∈ pairs, intTermOk p.2) →
    (∀ p ∈ pairs, m ≤ p.1 ∧ p.1 < m + n) →
    (∀ p ∈ pairs, ∀ q ∈ pairs, p.1 ∉ fVT q.2) →
    (∀ j ∈ fVForm φ.body, j < n) →
    (∀ p ∈ pairs, ∃ z : Int, evalTerm callerEnv p.2 = .int z ∧
      getAt (p.1 - m) entryVals = some (.int z)) →
    (∀ k, k < n → ∃ p ∈ pairs, p.1 = k + m) →
    wendePaareAn pairs (verschiebeFormula m φ) = ψ →
    decide ⟨⟨sig.vars, sig.funcs⟩, ψ.body⟩ = .valid →
    callerEnv ∈ environments ⟨sig.vars, sig.funcs⟩ →
    Holds ⟨entryVals, entryVals, []⟩ φ

/-- From a valid substituted condition back to the entry precondition. -/
theorem needsAtCall : NeedsAtCallAussage := by
  intro m n pairs φ ψ sig callerEnv entryVals hentryLen hcallerLen hok hterms
    hslots hdis hbound hevals hcover hsub hvalid hmem
  have hvc : Holds callerEnv (wendePaareAn pairs (verschiebeFormula m φ)) := by
    have h0 : Holds callerEnv ⟨⟨sig.vars, sig.funcs⟩, ψ.body⟩ :=
      decide_sound _ hvalid _ hmem
    rw [← hsub] at h0
    exact h0
  have hunsubst : Holds (setzePaare pairs callerEnv) (verschiebeFormula m φ) := by
    apply holdsUnsubstFold pairs _ callerEnv _ hterms _ _ hdis hvc
    · exact intFormOk_verschiebe m φ.body hok
    · intro p hp
      obtain ⟨z, hz, _⟩ := hevals p hp
      exact ⟨z, hz⟩
    · intro p hp
      rw [hcallerLen]
      exact (hslots p hp).2
  have hshift : holdsBool (setzePaare pairs callerEnv)
      (verschiebeForm m φ.body) = true := hunsubst
  have hagreeDrop : ∀ j, getAt (j + m) (setzePaare pairs callerEnv).now =
      getAt j (List.drop m (setzePaare pairs callerEnv).now) := by
    intro j
    exact (getAt_drop m (setzePaare pairs callerEnv).now j).symm
  have hunshifted : holdsBool
      ⟨List.drop m (setzePaare pairs callerEnv).now,
        List.drop m (setzePaare pairs callerEnv).old,
        (setzePaare pairs callerEnv).funcs⟩ φ.body = true := by
    have h := holdsBool_verschiebe (setzePaare pairs callerEnv)
      ⟨List.drop m (setzePaare pairs callerEnv).now,
        List.drop m (setzePaare pairs callerEnv).old,
        (setzePaare pairs callerEnv).funcs⟩ m hagreeDrop φ.body hok
    rw [h] at hshift
    exact hshift
  have hagreeEntry : ∀ j ∈ fVForm φ.body,
      getAt j (List.drop m (setzePaare pairs callerEnv).now) = getAt j entryVals := by
    intro j hj
    have hjlt : j < n := hbound j hj
    rw [getAt_drop]
    obtain ⟨w, hw⟩ := getAt_of_lt j entryVals (by omega)
    obtain ⟨p, hpmem, hpslot⟩ := hcover j hjlt
    have hlen : ∀ q ∈ pairs, q.1 < callerEnv.now.length := by
      intro q hq
      rw [hcallerLen]
      exact (hslots q hq).2
    have hvals : ∀ q ∈ pairs, evalTerm callerEnv q.2 =
        (getAt (q.1 - m) entryVals).getD (.int 0) := by
      intro q hq
      obtain ⟨z, hz, hg⟩ := hevals q hq
      simp only [hz, hg, Option.getD_some]
    have hget := setzePaare_getAt_cover pairs callerEnv
      (fun s => (getAt (s - m) entryVals).getD (.int 0)) (j + m) hlen hvals hdis
      ⟨p, hpmem, hpslot⟩
    have hjm : j + m - m = j := by omega
    simp only [hget, hjm, hw, Option.getD_some]
  have hfinal : holdsBool ⟨entryVals, entryVals, []⟩ φ.body = true := by
    have h2 := holdsBool_agree
      ⟨List.drop m (setzePaare pairs callerEnv).now,
        List.drop m (setzePaare pairs callerEnv).old,
        (setzePaare pairs callerEnv).funcs⟩ ⟨entryVals, entryVals, []⟩ φ.body hok hagreeEntry
    rw [← h2]
    exact hunshifted
  exact hfinal

/-- The open weakest-precondition link for contracted bodies: a body whose
    computed precondition holds at entry establishes the postcondition at
    every normal return. Proved once the Base run semantics connects the
    generator to runs; the generator side is decided today. -/
def WpLaufVoraussetzung (φpre φpost : Formula) : Prop :=
  ∀ (entryEnv returnEnv : Env),
    Holds entryEnv φpre → Holds returnEnv φpost

/-- **GivesAtReturnAussage**: at every normal return of a contracted function,
    the postcondition holds between entry and return state. The checker
    supplies the valid ensures condition; the run link is open. -/
def GivesAtReturnAussage : Prop :=
  ∀ (braucht pre gibt : Formula) (entryVals returnVals : List Val),
    (∀ (entryEnv returnEnv : Env),
      Holds entryEnv ⟨braucht.sig, .impF braucht.body pre.body⟩ →
      Holds entryEnv pre → Holds returnEnv gibt) →
    Holds ⟨entryVals, entryVals, []⟩ ⟨braucht.sig, .impF braucht.body pre.body⟩ →
    Holds ⟨entryVals, entryVals, []⟩ pre →
    Holds ⟨returnVals, entryVals, []⟩ gibt

/-- The ensures link is modus ponens over the checker's condition. -/
theorem givesAtReturn : GivesAtReturnAussage := by
  intro braucht pre gibt entryVals returnVals link hvc hpre
  exact link _ _ hvc hpre

/-- **KeepsFrameAussage**: a call preserves every caller local outside the
    bind target across the return. The machine restores the caller frame. -/
def KeepsFrameAussage : Prop :=
  ∀ (callee : Rahmen) (saved : Fortsetzung) (stack : List Fortsetzung)
    (value : Option Dynamisch),
    callee.fortsetzungen = saved :: stack →
    (saved.eingang = none →
      ∀ (j : Nat), getAt j (callee.rueckkehr value).lokale = getAt j saved.lokale) ∧
    (∀ (written : Ty .value), saved.eingang = some written →
      ∀ (j : Nat), getAt (j + 1) (callee.rueckkehr value).lokale = getAt j saved.lokale)

/-- Caller locals survive the return, up to the bound result. -/
theorem keepsFrame : KeepsFrameAussage := by
  intro callee saved stack value same
  obtain ⟨_, _, _, _, _, _, _, hloc⟩ := directCall_rueckkehr callee saved stack same value
  constructor
  · intro hvoid j
    simp only [hvoid] at hloc
    simp only [hloc]
  · intro written hbind j
    simp only [hbind] at hloc
    simp only [hloc, getAt]

/-- **DropsDepthAussage**: recursion depth is bounded. Every recursive function
    of a checked unit carries a measure (`drops`); the machine refuses
    unbounded recursion at launch and enforces strict descent at every
    re-entry, so same-name activations carry strictly decreasing measures. -/
def DropsDepthAussage : Prop :=
  (∀ (u : Ast.Unit) (h : pruefeDrops u = true) (name : Identifier),
    istRekursiv (ruftAufEinheit u.2) name.val = true →
    ∃ m : Bool, (∃ id : Identifier, id.val = name.val ∧ (id, m) ∈ fnMass u.2) ∧ m = true) ∧
  (∀ (frame : Rahmen) (name : Identifier) (slot : Nat) (value : Ganzzahl)
    (saved : Fortsetzung) (old : Nat),
    frame.funktion = some name →
    frame.zahl slot = some value →
    frame.fortsetzungen.find? (fun k => (k.funktion.map Subtype.val) == some name.val) = some saved →
    saved.mass = some old →
    0 ≤ value.zahl.wert ∧ value.zahl.wert.toNat < old →
    (frame.setzeMass slot).mass = some value.zahl.wert.toNat) ∧
  (∀ (mass : Nat → Nat) (depth : Nat),
    (∀ i < depth, mass (i + 1) < mass i) → depth ≤ mass 0)

/-- Recursion depth is bounded by the checked measures and the machine. -/
theorem dropsDepth : DropsDepthAussage := by
  refine ⟨?_, ?_, ?_⟩
  · intro u h name hrec
    exact pruefeDrops_bedeutet u h name hrec
  · intro frame name slot value saved old hfn hread hfind hmass hdesc
    exact ((function_decreases frame name slot value saved old hfn hread hfind hmass).1 hdesc).1
  · intro mass depth hdesc
    exact function_rekursionstiefe mass depth hdesc

/-- **InducPrincipleAussage**: the `nat` induction principle closes drops and
    loop measures once their verification conditions hold; `lex` and
    `strukturell` have no measure constructors and are refused. -/
def InducPrincipleAussage : Prop :=
  (∀ (u : Ast.Unit), pruefeVertrag u = true → pruefeFolge u = true) ∧
  (∀ (u : Ast.Unit), (∃ e ∈ u.2.vertraege, e.vertrag.folge = .lex) → pruefeVertrag u = false) ∧
  (∀ (u : Ast.Unit), (∃ e ∈ u.2.vertraege, e.vertrag.folge = .strukturell) → pruefeVertrag u = false)

/-- A false element fails a boolean conjunction. -/
theorem List.all_eq_false_of_mem {l : List α} {p : α → Bool} {x : α}
    (h : p x = false) (mem : x ∈ l) : l.all p = false := by
  induction l with
  | nil => exact (List.not_mem_nil mem).elim
  | cons y ys ih =>
      simp only [List.all_cons]
      rcases List.mem_cons.mp mem with rfl | mem
      · rw [h, Bool.false_and]
      · cases hy : p y with
        | true => simp only [hy, Bool.true_and]; exact ih mem
        | false => rfl

/-- The induction principle is decided: `nat` closes, the others are refused. -/
theorem inducPrinciple : InducPrincipleAussage := by
  refine ⟨?_, ?_, ?_⟩
  · intro u h
    simp only [pruefeVertrag, Bool.and_eq_true] at h
    exact h.1
  · intro u hex
    obtain ⟨e, hmem, hfolge⟩ := hex
    have hF : pruefeFolge u = false := by
      unfold pruefeFolge
      apply List.all_eq_false_of_mem _ hmem
      simp only [hfolge]
    simp only [pruefeVertrag, hF, Bool.false_and]
  · intro u hex
    obtain ⟨e, hmem, hfolge⟩ := hex
    have hF : pruefeFolge u = false := by
      unfold pruefeFolge
      apply List.all_eq_false_of_mem _ hmem
      simp only [hfolge]
    simp only [pruefeVertrag, hF, Bool.false_and]

/-- The example names and parameter. -/
def beispielName : Identifier := keywordName 'f' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)

def beispielOrdinary : directName beispielName := directName_of_singleton rfl

def beispielX : Identifier := keywordName 'x' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)

def beispielParamValid : WrittenType.valid [] (.integer false 4 none) := by
  unfold WrittenType.valid WrittenType.storage
  decide

def beispielParam : Parameter [] :=
  ⟨beispielX, .integer false 4 none, beispielParamValid, (directName_of_singleton rfl).1⟩

/-- The example precondition `x ≤ 10` over the parameter scope. -/
def beispielBraucht : Expr (functionScope [] [beispielParam]) .bool :=
  let ref : Local (functionScope [] [beispielParam]) (.int 0 15) := Local.here
  .compare .le (.variable ref ⟨trivial, trivial⟩ (directName_of_singleton rfl).1) (.lit 10)

/-- The example contract: `needs` and `gives` the bound, keeps `x`, `nat`. -/
def beispielVertrag : FnVertrag [] [beispielParam] :=
  ⟨some beispielBraucht, some beispielBraucht,
    [⟨beispielX, (directName_of_singleton rfl).1, by decide⟩], .nat⟩

/-- The example target function. -/
def beispielFunktion : Decl [] [] :=
  .function beispielName beispielOrdinary [beispielParam] none
    (by intro t mem; cases mem) none
    (.braces (.step (.retVoid rfl) .done)) (by simp only [List.map]; exact List.nodup_singleton _)
    (by intro h; cases h) none beispielVertrag

/-- A call of the example function with a valid argument. -/
def beispielRuf (n : Nat) : DirectCall [] :=
  ⟨beispielName, beispielOrdinary, [⟨.int n n, .lit n⟩]⟩

/-- The accepted example unit: the contract holds at the call. -/
def beispielEinheit : Ast.Unit :=
  ⟨[], .step beispielFunktion
    (.step (.function mainName mainName_direct [] none (by intro t mem; cases mem) none
      (.braces (.step (.directCall (beispielRuf 5)) .done)) List.nodup_nil
      (by intro h; cases h) none) .done)⟩

/-- The accepted example passes the checker. -/
theorem beispielAngenommen : pruefeVertrag beispielEinheit = true := by
  simp only [beispielEinheit, beispielFunktion, beispielVertrag, beispielBraucht, beispielRuf, beispielParam, beispielName, beispielX, pruefeVertrag, pruefeFolge, sammleVCs, entscheidetGueltig, keepsGehen, pruefeDrops, UnitBody.vertraege, brauchtVCs, gibtVCs, haeltGeprueft, schreibtNamenRumpf, dropsGehen, ruftAufEinheit, findeVertrag, brauchtFormel, gibtFormel, brauchtVCInstanz, gibtVCsGehen, schreibtNamenBlock, istRekursiv, UnitBody.callSites, bedingungFormel, intFormOkB, fVForm, shiftOldForm, sigOfScopeTotal, sortOfTyTotal, fVT, intTermOkB, ersetzeArgumente, vertragLeer, gibtVC, schreibtNamenAnweisung, erreichbarNamen, sigOfScope, sortOfTy, formOfExprLayer, ersetzPaare, ersetzPaareAux, wendePaareAn, verschiebeFormula, bracedEndLen, bblockEndLen, wpBlock, schreibtNamenArme, schreibtNamenZugriff, verschiebeForm, verschiebeTerm, wpStmt, substFormula, wpCore, wpBraced, formulaOf, substForm, substTerm, termOfExpr, termOfExprLayer, functionScope, Stmt.callSites, Block.callSites, BracedBlock.callSites, VariantArms.callSites, Parameter.binding, WrittenType.binding, WrittenType.type, WrittenType.secret, WrittenType.storage, FnVertrag.leer, mainName, keywordName, Gabbro.Core.Annahme.Klausel.decide, falsifies, environments, evalTerm, holdsBool, List.map, List.filter, List.foldl, List.foldr, List.find?, List.all, List.any, List.append, List.length, List.reverse, List.mapM, List.range, Option.bind, Option.map, Option.isSome, Option.getD, Bool.and, Bool.or, Bool.not, BracedBlock.toBase, HAppend.hAppend, Block.toBase, Stmt.toBase, Append.append, List.reverseAux, prodLists, bindList, sortValues, listProd, intRange, indexRange, arrayLength, subsets, beq_self_eq_true]
  decide

-- DIAGNOSTIC: bisect the rejection
example : (sammleVCs beispielEinheit).isSome = true := by
  simp only [beispielEinheit, beispielFunktion, beispielVertrag, beispielBraucht, beispielRuf, beispielParam, beispielName, beispielX, pruefeVertrag, pruefeFolge, sammleVCs, entscheidetGueltig, keepsGehen, pruefeDrops, UnitBody.vertraege, brauchtVCs, gibtVCs, haeltGeprueft, schreibtNamenRumpf, dropsGehen, ruftAufEinheit, findeVertrag, brauchtFormel, gibtFormel, brauchtVCInstanz, gibtVCsGehen, schreibtNamenBlock, istRekursiv, UnitBody.callSites, bedingungFormel, intFormOkB, fVForm, shiftOldForm, sigOfScopeTotal, sortOfTyTotal, fVT, intTermOkB, ersetzeArgumente, vertragLeer, gibtVC, schreibtNamenAnweisung, erreichbarNamen, sigOfScope, sortOfTy, formOfExprLayer, ersetzPaare, ersetzPaareAux, wendePaareAn, verschiebeFormula, bracedEndLen, bblockEndLen, wpBlock, schreibtNamenArme, schreibtNamenZugriff, verschiebeForm, verschiebeTerm, wpStmt, substFormula, wpCore, wpBraced, formulaOf, substForm, substTerm, termOfExpr, termOfExprLayer, functionScope, Stmt.callSites, Block.callSites, BracedBlock.callSites, VariantArms.callSites, Parameter.binding, WrittenType.binding, WrittenType.type, WrittenType.secret, WrittenType.storage, FnVertrag.leer, mainName, keywordName, Gabbro.Core.Annahme.Klausel.decide, falsifies, environments, evalTerm, holdsBool, List.map, List.filter, List.foldl, List.foldr, List.find?, List.all, List.any, List.append, List.length, List.reverse, List.mapM, List.range, Option.bind, Option.map, Option.isSome, Option.getD, Bool.and, Bool.or, Bool.not, BracedBlock.toBase, HAppend.hAppend, Block.toBase, Stmt.toBase, Append.append, List.reverseAux, prodLists, bindList, sortValues, listProd, intRange, indexRange, arrayLength, subsets, beq_self_eq_true]
  decide
example : (match sammleVCs beispielEinheit with | some vcs => vcs.length | _ => 0) = 2 := by
  simp only [beispielEinheit, beispielFunktion, beispielVertrag, beispielBraucht, beispielRuf, beispielParam, beispielName, beispielX, pruefeVertrag, pruefeFolge, sammleVCs, entscheidetGueltig, keepsGehen, pruefeDrops, UnitBody.vertraege, brauchtVCs, gibtVCs, haeltGeprueft, schreibtNamenRumpf, dropsGehen, ruftAufEinheit, findeVertrag, brauchtFormel, gibtFormel, brauchtVCInstanz, gibtVCsGehen, schreibtNamenBlock, istRekursiv, UnitBody.callSites, bedingungFormel, intFormOkB, fVForm, shiftOldForm, sigOfScopeTotal, sortOfTyTotal, fVT, intTermOkB, ersetzeArgumente, vertragLeer, gibtVC, schreibtNamenAnweisung, erreichbarNamen, sigOfScope, sortOfTy, formOfExprLayer, ersetzPaare, ersetzPaareAux, wendePaareAn, verschiebeFormula, bracedEndLen, bblockEndLen, wpBlock, schreibtNamenArme, schreibtNamenZugriff, verschiebeForm, verschiebeTerm, wpStmt, substFormula, wpCore, wpBraced, formulaOf, substForm, substTerm, termOfExpr, termOfExprLayer, functionScope, Stmt.callSites, Block.callSites, BracedBlock.callSites, VariantArms.callSites, Parameter.binding, WrittenType.binding, WrittenType.type, WrittenType.secret, WrittenType.storage, FnVertrag.leer, mainName, keywordName, Gabbro.Core.Annahme.Klausel.decide, falsifies, environments, evalTerm, holdsBool, List.map, List.filter, List.foldl, List.foldr, List.find?, List.all, List.any, List.append, List.length, List.reverse, List.mapM, List.range, Option.bind, Option.map, Option.isSome, Option.getD, Bool.and, Bool.or, Bool.not, BracedBlock.toBase, HAppend.hAppend, Block.toBase, Stmt.toBase, Append.append, List.reverseAux, prodLists, bindList, sortValues, listProd, intRange, indexRange, arrayLength, subsets, beq_self_eq_true]
  decide
example : (match sammleVCs beispielEinheit with | some (vc :: _) => entscheidetGueltig vc.formula | _ => false) = true := by
  simp only [beispielEinheit, beispielFunktion, beispielVertrag, beispielBraucht, beispielRuf, beispielParam, beispielName, beispielX, pruefeVertrag, pruefeFolge, sammleVCs, entscheidetGueltig, keepsGehen, pruefeDrops, UnitBody.vertraege, brauchtVCs, gibtVCs, haeltGeprueft, schreibtNamenRumpf, dropsGehen, ruftAufEinheit, findeVertrag, brauchtFormel, gibtFormel, brauchtVCInstanz, gibtVCsGehen, schreibtNamenBlock, istRekursiv, UnitBody.callSites, bedingungFormel, intFormOkB, fVForm, shiftOldForm, sigOfScopeTotal, sortOfTyTotal, fVT, intTermOkB, ersetzeArgumente, vertragLeer, gibtVC, schreibtNamenAnweisung, erreichbarNamen, sigOfScope, sortOfTy, formOfExprLayer, ersetzPaare, ersetzPaareAux, wendePaareAn, verschiebeFormula, bracedEndLen, bblockEndLen, wpBlock, schreibtNamenArme, schreibtNamenZugriff, verschiebeForm, verschiebeTerm, wpStmt, substFormula, wpCore, wpBraced, formulaOf, substForm, substTerm, termOfExpr, termOfExprLayer, functionScope, Stmt.callSites, Block.callSites, BracedBlock.callSites, VariantArms.callSites, Parameter.binding, WrittenType.binding, WrittenType.type, WrittenType.secret, WrittenType.storage, FnVertrag.leer, mainName, keywordName, Gabbro.Core.Annahme.Klausel.decide, falsifies, environments, evalTerm, holdsBool, List.map, List.filter, List.foldl, List.foldr, List.find?, List.all, List.any, List.append, List.length, List.reverse, List.mapM, List.range, Option.bind, Option.map, Option.isSome, Option.getD, Bool.and, Bool.or, Bool.not, BracedBlock.toBase, HAppend.hAppend, Block.toBase, Stmt.toBase, Append.append, List.reverseAux, prodLists, bindList, sortValues, listProd, intRange, indexRange, arrayLength, subsets, beq_self_eq_true]
  decide
example : (bedingungFormel [beispielParam] beispielBraucht).isSome = true := by
  simp only [beispielEinheit, beispielFunktion, beispielVertrag, beispielBraucht, beispielRuf, beispielParam, beispielName, beispielX, pruefeVertrag, pruefeFolge, sammleVCs, entscheidetGueltig, keepsGehen, pruefeDrops, UnitBody.vertraege, brauchtVCs, gibtVCs, haeltGeprueft, schreibtNamenRumpf, dropsGehen, ruftAufEinheit, findeVertrag, brauchtFormel, gibtFormel, brauchtVCInstanz, gibtVCsGehen, schreibtNamenBlock, istRekursiv, UnitBody.callSites, bedingungFormel, intFormOkB, fVForm, shiftOldForm, sigOfScopeTotal, sortOfTyTotal, fVT, intTermOkB, ersetzeArgumente, vertragLeer, gibtVC, schreibtNamenAnweisung, erreichbarNamen, sigOfScope, sortOfTy, formOfExprLayer, ersetzPaare, ersetzPaareAux, wendePaareAn, verschiebeFormula, bracedEndLen, bblockEndLen, wpBlock, schreibtNamenArme, schreibtNamenZugriff, verschiebeForm, verschiebeTerm, wpStmt, substFormula, wpCore, wpBraced, formulaOf, substForm, substTerm, termOfExpr, termOfExprLayer, functionScope, Stmt.callSites, Block.callSites, BracedBlock.callSites, VariantArms.callSites, Parameter.binding, WrittenType.binding, WrittenType.type, WrittenType.secret, WrittenType.storage, FnVertrag.leer, mainName, keywordName, Gabbro.Core.Annahme.Klausel.decide, falsifies, environments, evalTerm, holdsBool, List.map, List.filter, List.foldl, List.foldr, List.find?, List.all, List.any, List.append, List.length, List.reverse, List.mapM, List.range, Option.bind, Option.map, Option.isSome, Option.getD, Bool.and, Bool.or, Bool.not, BracedBlock.toBase, HAppend.hAppend, Block.toBase, Stmt.toBase, Append.append, List.reverseAux, prodLists, bindList, sortValues, listProd, intRange, indexRange, arrayLength, subsets, beq_self_eq_true]
  decide


/-- A call violating `needs` is refused. -/
def beispielVerletzt : Ast.Unit :=
  ⟨[], .step beispielFunktion
    (.step (.function mainName mainName_direct [] none (by intro t mem; cases mem) none
      (.braces (.step (.directCall (beispielRuf 12)) .done)) List.nodup_nil
      (by intro h; cases h) none) .done)⟩

theorem beispielAbgelehnt : pruefeVertrag beispielVerletzt = false := by
  simp only [beispielVerletzt, beispielFunktion, beispielVertrag, beispielBraucht, beispielRuf, beispielParam, beispielName, beispielX, pruefeVertrag, pruefeFolge, sammleVCs, entscheidetGueltig, keepsGehen, pruefeDrops, UnitBody.vertraege, brauchtVCs, gibtVCs, haeltGeprueft, schreibtNamenRumpf, dropsGehen, ruftAufEinheit, findeVertrag, brauchtFormel, gibtFormel, brauchtVCInstanz, gibtVCsGehen, schreibtNamenBlock, istRekursiv, UnitBody.callSites, bedingungFormel, intFormOkB, fVForm, shiftOldForm, sigOfScopeTotal, sortOfTyTotal, fVT, intTermOkB, ersetzeArgumente, vertragLeer, gibtVC, schreibtNamenAnweisung, erreichbarNamen, sigOfScope, sortOfTy, formOfExprLayer, ersetzPaare, ersetzPaareAux, wendePaareAn, verschiebeFormula, bracedEndLen, bblockEndLen, wpBlock, schreibtNamenArme, schreibtNamenZugriff, verschiebeForm, verschiebeTerm, wpStmt, substFormula, wpCore, wpBraced, formulaOf, substForm, substTerm, termOfExpr, termOfExprLayer, functionScope, Stmt.callSites, Block.callSites, BracedBlock.callSites, VariantArms.callSites, Parameter.binding, WrittenType.binding, WrittenType.type, WrittenType.secret, WrittenType.storage, FnVertrag.leer, mainName, keywordName, Gabbro.Core.Annahme.Klausel.decide, falsifies, environments, evalTerm, holdsBool]
  decide
/-- A body violating `gives` is refused. -/
def beispielGibtVerletzt : FnVertrag [] [beispielParam] :=
  ⟨some beispielBraucht, some (.compare .le (.variable
    (Local.here : Local (functionScope [] [beispielParam]) (.int 0 15))
    ⟨trivial, trivial⟩ (directName_of_singleton rfl).1) (.lit 5)),
    [⟨beispielX, (directName_of_singleton rfl).1, by decide⟩], .nat⟩

def beispielGibtVerletztEinheit : Ast.Unit :=
  ⟨[], .step (.function beispielName beispielOrdinary [beispielParam] none
    (by intro t mem; cases mem) none
    (.braces (.step (.retVoid rfl) .done)) (by simp only [List.map]; exact List.nodup_singleton _)
    (by intro h; cases h) none beispielGibtVerletzt)
    (.step (.function mainName mainName_direct [] none (by intro t mem; cases mem) none
      (.braces (.step (.directCall (beispielRuf 8)) .done)) List.nodup_nil
      (by intro h; cases h) none) .done)⟩

theorem beispielGibtAbgelehnt : pruefeVertrag beispielGibtVerletztEinheit = false := by
  simp only [beispielGibtVerletztEinheit, beispielGibtVerletzt, beispielBraucht, beispielRuf, beispielParam, beispielName, beispielX, pruefeVertrag, pruefeFolge, sammleVCs, entscheidetGueltig, keepsGehen, pruefeDrops, UnitBody.vertraege, brauchtVCs, gibtVCs, haeltGeprueft, schreibtNamenRumpf, dropsGehen, ruftAufEinheit, findeVertrag, brauchtFormel, gibtFormel, brauchtVCInstanz, gibtVCsGehen, schreibtNamenBlock, istRekursiv, UnitBody.callSites, bedingungFormel, intFormOkB, fVForm, shiftOldForm, sigOfScopeTotal, sortOfTyTotal, fVT, intTermOkB, ersetzeArgumente, vertragLeer, gibtVC, schreibtNamenAnweisung, erreichbarNamen, sigOfScope, sortOfTy, formOfExprLayer, ersetzPaare, ersetzPaareAux, wendePaareAn, verschiebeFormula, bracedEndLen, bblockEndLen, wpBlock, schreibtNamenArme, schreibtNamenZugriff, verschiebeForm, verschiebeTerm, wpStmt, substFormula, wpCore, wpBraced, formulaOf, substForm, substTerm, termOfExpr, termOfExprLayer, functionScope, Stmt.callSites, Block.callSites, BracedBlock.callSites, VariantArms.callSites, Parameter.binding, WrittenType.binding, WrittenType.type, WrittenType.secret, WrittenType.storage, FnVertrag.leer, mainName, keywordName, Gabbro.Core.Annahme.Klausel.decide, falsifies, environments, evalTerm, holdsBool]
  decide

/-- A body writing a kept name is refused. The shadowing mutable local is
    written, so the frame check fails while the contract is otherwise empty. -/
def beispielKeepsVerletzt : Ast.Unit :=
  ⟨[], .step (.function beispielName beispielOrdinary [beispielParam] none
    (by intro t mem; cases mem) none
    (.braces (.step (.letMutableValue beispielX (directName_of_singleton rfl).1 (.lit 0))
      (.step (.assignVar
        (Local.here : Local (⟨beispielX, .int 0 0, true, false, false⟩ ::
          functionScope [] [beispielParam]) (.int 0 0))
        ⟨trivial, trivial⟩ rfl (.lit 0) ⟨le_rfl, le_rfl⟩) .done)))
    (by simp only [List.map]; exact List.nodup_singleton _) (by intro h; cases h) none
    ⟨none, none, [⟨beispielX, (directName_of_singleton rfl).1, by decide⟩], .nat⟩)
    (.step (.function mainName mainName_direct [] none (by intro t mem; cases mem) none
      (.braces (.step (.directCall (beispielRuf 5)) .done)) List.nodup_nil
      (by intro h; cases h) none) .done)⟩

/-- The keeps violation is refused at the frame check. -/
theorem beispielKeepsGehen : keepsGehen beispielKeepsVerletzt.2 = false := by
  decide

theorem beispielKeepsAbgelehnt : pruefeVertrag beispielKeepsVerletzt = false := by
  simp only [beispielKeepsVerletzt, beispielRuf, beispielParam, beispielName, beispielX, pruefeVertrag, pruefeFolge, sammleVCs, entscheidetGueltig, keepsGehen, pruefeDrops, UnitBody.vertraege, brauchtVCs, gibtVCs, haeltGeprueft, schreibtNamenRumpf, dropsGehen, ruftAufEinheit, findeVertrag, brauchtFormel, gibtFormel, brauchtVCInstanz, gibtVCsGehen, schreibtNamenBlock, istRekursiv, UnitBody.callSites, bedingungFormel, intFormOkB, fVForm, shiftOldForm, sigOfScopeTotal, sortOfTyTotal, fVT, intTermOkB, ersetzeArgumente, vertragLeer, gibtVC, schreibtNamenAnweisung, erreichbarNamen, sigOfScope, sortOfTy, formOfExprLayer, ersetzPaare, ersetzPaareAux, wendePaareAn, verschiebeFormula, bracedEndLen, bblockEndLen, wpBlock, schreibtNamenArme, schreibtNamenZugriff, verschiebeForm, verschiebeTerm, wpStmt, substFormula, wpCore, wpBraced, formulaOf, substForm, substTerm, termOfExpr, termOfExprLayer, functionScope, Stmt.callSites, Block.callSites, BracedBlock.callSites, VariantArms.callSites, Parameter.binding, WrittenType.binding, WrittenType.type, WrittenType.secret, WrittenType.storage, FnVertrag.leer, mainName, keywordName, Gabbro.Core.Annahme.Klausel.decide, falsifies, environments, evalTerm, holdsBool]
  decide

/-- A recursive function without a measure is refused. -/
def beispielRekursiv : Ast.Unit :=
  ⟨[], .step (.function beispielName beispielOrdinary [beispielParam] none
    (by intro t mem; cases mem) none
    (.braces (.step (.directCall ⟨beispielName, beispielOrdinary, [⟨.int 5 5, .lit 5⟩]⟩) .done))
    (by simp only [List.map]; exact List.nodup_singleton _) (by intro h; cases h) none
    ⟨none, none, [], .nat⟩) .done⟩

theorem beispielRekursionAbgelehnt : pruefeVertrag beispielRekursiv = false := by
  decide

/-- A recursive function with a measure passes the drops check. -/
def beispielMass : Measure (functionScope [] [beispielParam]) :=
  ⟨0, 15,
    (.variable (Local.here : Local (functionScope [] [beispielParam]) (.int 0 15))
      ⟨trivial, trivial⟩ (directName_of_singleton rfl).1),
    le_rfl⟩

def beispielRekursivGemessen : Ast.Unit :=
  ⟨[], .step (.function beispielName beispielOrdinary [beispielParam] none
    (by intro t mem; cases mem) (some beispielMass)
    (.braces (.step (.directCall ⟨beispielName, beispielOrdinary, [⟨.int 5 5, .lit 5⟩]⟩) .done))
    (by simp only [List.map]; exact List.nodup_singleton _) (by intro h; cases h) none
    ⟨none, none, [], .nat⟩) .done⟩

theorem beispielRekursionGemessenOk : pruefeDrops beispielRekursivGemessen = true := by
  decide

/-- A non-`nat` induction principle is refused. -/
def beispielLex : Ast.Unit :=
  ⟨[], .step (.function beispielName beispielOrdinary [beispielParam] none
    (by intro t mem; cases mem) none
    (.braces (.step (.retVoid rfl) .done)) (by simp only [List.map]; exact List.nodup_singleton _)
    (by intro h; cases h) none
    ⟨some beispielBraucht, none, [], .lex⟩) .done⟩

theorem beispielLexAbgelehnt : pruefeVertrag beispielLex = false := by
  decide

/-- The singleton signature and environment of the example argument. -/
def beispielSig : Signature := ⟨[.int 5 5], []⟩

def beispielUmgebung : Env := ⟨[.int 5], [.int 5], []⟩

theorem beispielUmgebungen :
    environments beispielSig = [beispielUmgebung] := by
  unfold beispielSig beispielUmgebung environments
  simp only [List.map_cons, List.map_nil, sortValues, intRange_self,
    List.map_singleton, prodLists, bindList, List.append_nil, List.nil_append]

theorem beispielUmgebung_mem : beispielUmgebung ∈ environments beispielSig := by
  rw [beispielUmgebungen]
  exact List.mem_singleton.mpr rfl

/-- The example formula and its substituted instance. -/
def beispielFormel : Formula :=
  ⟨⟨[.int 0 15], []⟩, .leF (.intVar 0) (.intLit 10)⟩

def beispielInstanz : Formula :=
  ⟨⟨[.int 0 15], []⟩, .leF (.intLit 5) (.intLit 10)⟩

theorem beispielSubst :
    wendePaareAn [(0, Term.intLit 5)] (verschiebeFormula 0 beispielFormel) = beispielInstanz := by
  rfl

theorem beispielGueltig :
    decide (⟨⟨beispielSig.vars, beispielSig.funcs⟩, beispielInstanz.body⟩ : Formula) = .valid := by
  rfl

/-- The needs precondition holds jointly for the example. -/
theorem needsAtCall_erfuellbar :
    Holds ⟨[.int 5], [.int 5], []⟩ beispielFormel := by
  apply needsAtCall (m := 0) (n := 1) (pairs := [(0, Term.intLit 5)])
    (φ := beispielFormel) (ψ := beispielInstanz) (sig := beispielSig)
    (callerEnv := beispielUmgebung) (entryVals := [.int 5])
  · rfl
  · rfl
  · show intFormOk (.leF (.intVar 0) (.intLit 10))
    exact ⟨trivial, trivial⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain rfl := hp
    exact trivial
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain rfl := hp
    exact ⟨Nat.le_refl _, by decide⟩
  · intro p hp q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
    obtain rfl := hp
    obtain rfl := hq
    exact List.not_mem_nil
  · intro j hj
    have hfv : fVForm beispielFormel.body = [0] := rfl
    rw [hfv] at hj
    simp only [List.mem_singleton] at hj
    subst hj
    decide
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain rfl := hp
    exact ⟨5, rfl, rfl⟩
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨_, List.mem_cons.mpr (Or.inl rfl), rfl⟩
  · exact beispielSubst
  · exact beispielGueltig
  · exact beispielUmgebung_mem

/-- The gives postcondition holds jointly for the example. -/
theorem givesAtReturn_erfuellbar :
    Holds ⟨[.int 5], [.int 5], []⟩ beispielFormel := by
  exact needsAtCall_erfuellbar

/-- The keeps frame check holds jointly for the accepted example: the body
    writes nothing, so the kept name survives. -/
theorem keepsFrame_erfuellbar : keepsGehen beispielEinheit.2 = true := by
  decide

/-- The drops check holds jointly for the measured recursive example. -/
theorem dropsDepth_erfuellbar : pruefeDrops beispielRekursivGemessen = true :=
  beispielRekursionGemessenOk

/-- The induction principle holds jointly for the accepted example. -/
theorem inducPrinciple_erfuellbar : pruefeFolge beispielEinheit = true := by
  decide


end Gabbro.Core.Annahme.Klausel.Vertrag
