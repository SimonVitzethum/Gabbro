/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/FunctionBodyZieleBasis.lean
  Subject:   Declaration-local helpers for the body jump-target theorem: the body
             code is bounded relative to its own start, a declaration emits no
             definition header past its first instruction, and a declaration with
             a header has a bounded tail.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SprungzielBeschraenktAnweisungFortsetzung
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.FunctionBody
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

theorem bzgKdcAppend {a b : List Befehl}
    (ha : KeinDefiniereCode a) (hb : KeinDefiniereCode b) : KeinDefiniereCode (a ++ b) := by
  intro i name ps res g skip m calls eff lookup
  by_cases within : i < a.length
  · rw [List.getElem?_append_left within] at lookup
    exact ha i name ps res g skip m calls eff lookup
  · rw [List.getElem?_append_right (Nat.le_of_not_gt within)] at lookup
    exact hb (i - a.length) name ps res g skip m calls eff lookup

theorem bzgKdcVonListe {code : List Befehl}
    (h : ∀ b ∈ code, b.funktionsname = none) : KeinDefiniereCode code := by
  intro i name ps res g skip m calls eff lookup
  have hb := h (Befehl.definiere name ps res g skip m calls eff)
    (List.mem_iff_getElem?.mpr ⟨i, lookup⟩)
  simp only [Befehl.funktionsname] at hb
  cases hb

theorem bzgKdcAusdruck (slot : Nat) (e : Expr scope type) :
    KeinDefiniereCode (expr slot e).code := by
  intro i name ps res g skip m calls eff lookup
  exact (Ausdruckscode.keinDefiniere (expr_ausdruckscode slot e) i
    (Befehl.definiere name ps res g skip m calls eff) lookup name ps res g skip m calls eff) rfl

theorem bzgKdcMeasurePrologue (measure : Option (Measure scope)) :
    KeinDefiniereCode (measurePrologue measure).code := by
  cases measure with
  | none =>
      simp only [measurePrologue, Fragment.leer]
      intro i name ps res g skip m calls eff lookup
      cases lookup
  | some m =>
      change KeinDefiniereCode ((expr 0 m.expression).code ++ [Befehl.pruefeMass 0])
      exact bzgKdcAppend (bzgKdcAusdruck 0 m.expression) (bzgKdcVonListe (by
        intro b mem
        simp only [List.mem_singleton] at mem
        subst b
        rfl))

theorem bzgKdcFunctionCode {result} (measure : Option (Measure scope))
    (body : BracedBlock (writtenResult result) scope) :
    KeinDefiniereCode (functionCode result measure body).code := by
  change KeinDefiniereCode
    (((measurePrologue measure).code ++ (bracedBlock body).code) ++ [Befehl.rueckVoid])
  exact bzgKdcAppend (bzgKdcAppend (bzgKdcMeasurePrologue measure) (braced_keinDefiniere body))
    (bzgKdcVonListe (by
      intro b mem
      simp only [List.mem_singleton] at mem
      subst b
      rfl))

theorem bzgKdcAsyncPollPrologue (name : Identifier) (params : List (Ty .value)) (slot : Nat) :
    KeinDefiniereCode (asyncPollPrologue name params slot) := by
  apply bzgKdcVonListe
  intro b mem
  simp only [asyncPollPrologue, AsyncColdCall.pollCode, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem bzgKdcAsyncPollBody (name : Identifier) (params : List (Ty .value))
    (body : Fragment) (hbody : KeinDefiniereCode body.code) :
    KeinDefiniereCode (asyncPollBody name params body).code := by
  change KeinDefiniereCode
    (([Befehl.lesen 0 0, Befehl.blockEnde 1] ++ asyncPollPrologue name params 0) ++ body.code)
  exact bzgKdcAppend (bzgKdcAppend (bzgKdcVonListe (by
    intro b mem
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> rfl)) (bzgKdcAsyncPollPrologue name params 0)) hbody

theorem bzgDeclCode_noDefine_hinterNull {before after : Scope} (d : Decl before after)
    {i : Nat} (hi : 0 < i) (hiLen : i < (decl d).code.length)
    {name : Identifier} {ps : List (Ty .value)} {res : Option (Ty .value)}
    {g skip : Nat} {m : Bool} {calls : List Rufstelle}
    {eff : Option (List CarrierEffect)} :
    (decl d).code[i]? ≠ some (Befehl.definiere name ps res g skip m calls eff) := by
  intro lookup
  cases d with
  | function fn ordinary parameters result valid measure body distinct returns effects _ =>
      have hb : KeinDefiniereCode (functionCode result measure body).code :=
        bzgKdcFunctionCode measure body
      have declLookup : ([functionInstruction before fn parameters result measure.isSome
        (functionCode result measure body) (declaredEffects effects)] ++
        (functionCode result measure body).code)[i]? =
          some (Befehl.definiere name ps res g skip m calls eff) := by
        simpa only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.singleton_append] using lookup
      rw [List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)] at declLookup
      exact hb (i - 1) name ps res g skip m calls eff declLookup
  | asyncFunction args =>
      let body := functionCode args.1.result none args.1.body
      let poll := asyncPollBody args.1.name
        (args.1.parameters.map fun p => (Parameter.written p).type) body
      let head := asyncFunctionHeader args.1.name
        (args.1.parameters.map fun p => (Parameter.written p).type)
        (writtenResult args.1.result) before.length (declaredEffects args.1.effects) poll
      have hb : KeinDefiniereCode poll.code := bzgKdcAsyncPollBody _ _ body (bzgKdcFunctionCode none args.1.body)
      have declLookup : ([head] ++ poll.code)[i]? =
          some (Befehl.definiere name ps res g skip m calls eff) := by
        simpa only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          asyncFunctionFragment, List.singleton_append] using lookup
      rw [List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)] at declLookup
      exact hb (i - 1) name ps res g skip m calls eff declLookup
  | constant cn ordinary written valid value static fits =>
      have hb : KeinDefiniereCode ((expr 0 value).code ++
          [Befehl.bindeWert 0 written.type true]) :=
        bzgKdcAppend (bzgKdcAusdruck 0 value) (bzgKdcVonListe (by
          intro b mem
          simp only [List.mem_singleton] at mem
          subst b
          rfl))
      exact hb i name ps res g skip m calls eff (by
        simpa only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.singleton_append] using lookup)
  | record exported cn fields valid distinct =>
      have hkd : KeinDefiniereCode (decl (Decl.record exported cn fields valid distinct)).code := by
        simp only [decl, Fragment.einzel, Fragment.mitScope_code]
        apply bzgKdcVonListe
        intro b mem
        simp only [List.mem_singleton] at mem
        subst b
        rfl
      exact hkd i name ps res g skip m calls eff lookup
  | tagged exported cn first tail valid distinct =>
      have hkd : KeinDefiniereCode (decl (Decl.tagged exported cn first tail valid distinct)).code := by
        simp only [decl, Fragment.einzel, Fragment.mitScope_code]
        apply bzgKdcVonListe
        intro b mem
        simp only [List.mem_singleton] at mem
        subst b
        rfl
      exact hkd i name ps res g skip m calls eff lookup
  | table item =>
      have hkd : KeinDefiniereCode (decl (Decl.table item)).code := by
        simp only [decl, Fragment.einzel, Fragment.mitScope_code, tableInstruction]
        apply bzgKdcVonListe
        intro b mem
        simp only [List.mem_singleton] at mem
        subst b
        rfl
      exact hkd i name ps res g skip m calls eff lookup
  | effectGroup item =>
      have hkd : KeinDefiniereCode (decl (Decl.effectGroup item)).code := by
        simp only [decl, Fragment.einzel, Fragment.mitScope_code]
        apply bzgKdcVonListe
        intro b mem
        simp only [List.mem_singleton] at mem
        subst b
        rfl
      exact hkd i name ps res g skip m calls eff lookup
  | environment cn abi row secret =>
      have hkd : KeinDefiniereCode (decl (Decl.environment cn abi row secret : Decl before before)).code := by
        simp only [decl, Fragment.einzel, Fragment.mitScope_code]
        apply bzgKdcVonListe
        intro b mem
        simp only [List.mem_singleton] at mem
        subst b
        rfl
      exact hkd i name ps res g skip m calls eff lookup

theorem bzgListeOhneZiel : ∀ code : List Befehl,
    (∀ b ∈ code, schnittSprungZiele b 0 = []) → schnittZieleBeschraenkt code
  | [], _ => szgNil
  | b :: rest, h =>
      szgAppend (szgOhneZiel b (h b (by simp only [List.mem_cons, true_or, or_true])))
        (bzgListeOhneZiel rest (by
          intro x hx
          exact h x (by simp only [List.mem_cons, hx, or_true])))

theorem bzgZieleMeasurePrologue (measure : Option (Measure scope)) :
    schnittZieleBeschraenkt (measurePrologue measure).code := by
  cases measure with
  | none => simpa only [measurePrologue, Fragment.leer] using szgNil
  | some m =>
      change schnittZieleBeschraenkt ((expr 0 m.expression).code ++ [Befehl.pruefeMass 0])
      exact szgAppend (szgExpr 0 m.expression)
        (szgOhneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))

theorem bzgZieleFunctionCode {result} (measure : Option (Measure scope))
    (body : BracedBlock (writtenResult result) scope) :
    schnittZieleBeschraenkt (functionCode result measure body).code := by
  change schnittZieleBeschraenkt
    (((measurePrologue measure).code ++ (bracedBlock body).code) ++ [Befehl.rueckVoid])
  exact szgAppend
    (szgAppend (bzgZieleMeasurePrologue measure) (anweisungsZieleBeschraenkt.2.2.1 _ _ body))
    (szgOhneZiel _ (by simp only [schnittSprungZiele, List.not_mem_nil]))

theorem bzgZieleAsyncPrologue (name : Identifier) (params : List (Ty .value)) :
    schnittZieleBeschraenkt (asyncPollPrologue name params 0) := by
  intro i b lookup
  have hiLen : i < 6 := by
    have hs := (List.getElem?_eq_some_iff.mp lookup).1
    simpa only [asyncPollPrologue, AsyncColdCall.pollCode, AsyncColdCall.layout,
      AsyncFrameLayout.clearDispatch, List.length_cons, List.length_nil] using hs
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [asyncPollPrologue, AsyncColdCall.pollCode, AsyncColdCall.layout,
      AsyncFrameLayout.branches, AsyncFrameLayout.cases, AsyncFrameLayout.tag,
      AsyncFrameLayout.clearDispatch, AsyncFrameLayout.resume,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, Option.some.injEq] at lookup
    subst b
    constructor
    · intro t ht
      simp only [schnittSprungZiele, AsyncFrameLayout.branches, AsyncColdCall.layout,
        AsyncFrameLayout.resume, List.map_cons, List.map_nil, List.mem_singleton,
        List.not_mem_nil, or_false, Nat.zero_add] at ht
      subst t
      simp only [asyncPollPrologue, AsyncColdCall.pollCode, AsyncColdCall.layout,
        AsyncFrameLayout.clearDispatch, List.length_cons, List.length_nil]
      omega
    · simp only [schnittRueckDistanz, AsyncFrameLayout.resume]
  all_goals
    simp only [asyncPollPrologue, AsyncColdCall.pollCode, AsyncColdCall.layout,
      AsyncFrameLayout.branches, AsyncFrameLayout.cases, AsyncFrameLayout.tag,
      AsyncFrameLayout.clearDispatch, AsyncFrameLayout.resume,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, Option.some.injEq] at lookup
    subst b
    constructor
    · intro t ht
      simp only [schnittSprungZiele, AsyncFrameLayout.branches, AsyncColdCall.layout,
        AsyncFrameLayout.resume, List.not_mem_nil] at ht
    · simp only [schnittRueckDistanz, AsyncFrameLayout.resume]

theorem bzgZielePollBody (name : Identifier) (params : List (Ty .value))
    (body : Fragment) (hbody : schnittZieleBeschraenkt body.code) :
    schnittZieleBeschraenkt (asyncPollBody name params body).code := by
  change schnittZieleBeschraenkt
    (([Befehl.lesen 0 0, Befehl.blockEnde 1] ++ asyncPollPrologue name params 0) ++ body.code)
  exact szgAppend
    (szgAppend (bzgListeOhneZiel [Befehl.lesen 0 0, Befehl.blockEnde 1] (by
      intro b mem
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> simp only [schnittSprungZiele, List.not_mem_nil]))
      (bzgZieleAsyncPrologue name params)) hbody

theorem bzgDeclDrop1 {before after : Scope} (d : Decl before after)
    {name : Identifier} {ps : List (Ty .value)} {res : Option (Ty .value)}
    {g skip : Nat} {m : Bool} {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (at0 : (decl d).code[0]? = some (Befehl.definiere name ps res g skip m calls eff)) :
    schnittZieleBeschraenkt ((decl d).code.drop 1) := by
  cases d with
  | function fn ordinary parameters result valid measure body distinct returns effects _ =>
      change schnittZieleBeschraenkt (functionCode result measure body).code
      exact bzgZieleFunctionCode measure body
  | asyncFunction args =>
      let body := functionCode args.1.result none args.1.body
      let poll := asyncPollBody args.1.name
        (args.1.parameters.map fun p => (Parameter.written p).type) body
      change schnittZieleBeschraenkt poll.code
      exact bzgZielePollBody _ _ body (bzgZieleFunctionCode none args.1.body)
  | constant cn ordinary written valid value static fits =>
      exfalso
      have hpos : 0 < (expr 0 value).code.length := by
        cases value <;> simp only [expr, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
          List.length_append, List.length_cons, List.length_nil] <;> omega
      have lk : (expr 0 value).code[0]? =
          some (Befehl.definiere name ps res g skip m calls eff) := by
        simpa only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.getElem?_append_left hpos] using at0
      exact (Ausdruckscode.keinDefiniere (expr_ausdruckscode 0 value) 0
        (Befehl.definiere name ps res g skip m calls eff) lk
        name ps res g skip m calls eff) rfl
  | record exported cn fields valid distinct =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code,
        List.getElem?_cons_zero, Option.some.injEq] at at0
      cases at0
  | tagged exported cn first tail valid distinct =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code,
        List.getElem?_cons_zero, Option.some.injEq] at at0
      cases at0
  | table item =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, tableInstruction,
        List.getElem?_cons_zero, Option.some.injEq] at at0
      cases at0
  | effectGroup item =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code,
        List.getElem?_cons_zero, Option.some.injEq] at at0
      cases at0
  | environment cn abi row secret =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code,
        List.getElem?_cons_zero, Option.some.injEq] at at0
      cases at0

end Gabbro.Core.Ast.InternalState
