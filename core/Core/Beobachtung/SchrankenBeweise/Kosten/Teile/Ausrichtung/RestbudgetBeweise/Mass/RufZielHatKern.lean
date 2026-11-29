/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/RufZielHatKern.lean
  Subject:   An admitted unit's emitted call instructions name synchronous
             declarations, and every such declaration has a function kernel.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.RufeHerkunft

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The call sites contributed by one declaration. -/
private def deklSites : Decl before after → List CallSite
  | .function _ _ _ _ _ _ body _ _ _ => body.callSites
  | .asyncFunction args => args.1.body.callSites
  | _ => []

private theorem deklSites_sub {before after} (d : Decl before after) :
    ∀ site ∈ deklSites d, site ∈ (UnitBody.step d (UnitBody.done : UnitBody after after)).callSites := by
  intro site mem
  cases d <;> simp only [deklSites, UnitBody.callSites] at mem ⊢
  all_goals try exact List.mem_append_left _ mem

private theorem functionCodeRufe {result scope} (measure : Option (Measure scope))
    (body : BracedBlock (writtenResult result) scope) (sites : List CallSite)
    (sub : ∀ site ∈ body.callSites, site ∈ sites) :
    RufeAusQuelle (functionCode result measure body).code sites := by
  change RufeAusQuelle ((measurePrologue measure).code ++ (bracedBlock body).code ++
    [Befehl.rueckVoid]) sites
  cases measure with
  | none =>
      simp only [measurePrologue, Fragment.anhaengen_code, Fragment.einzel_code]
      rw [RufeAusQuelle.append_iff, RufeAusQuelle.append_iff]
      refine ⟨RufeAusQuelle.nil sites,
        RufeAusQuelle.mono sub (braced_rufe_herkunft body), ?_⟩
      intro name args bind i lookup
      cases i with
      | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
      | succ i => simp at lookup
  | some m =>
      simp only [measurePrologue, Fragment.anhaengen_code, Fragment.einzel_code]
      rw [RufeAusQuelle.append_iff, RufeAusQuelle.append_iff, RufeAusQuelle.append_iff]
      refine ⟨ausdruck_keinRufe 0 m.expression sites, ?_,
        RufeAusQuelle.mono sub (braced_rufe_herkunft body), ?_⟩
      · intro name args bind i lookup
        cases i with
        | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
        | succ i => simp at lookup
      · intro name args bind i lookup
        cases i with
        | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
        | succ i => simp at lookup

private theorem asyncPrologue_keinRufe (name : Identifier) (params : List (Ty .value)) (slot : Nat) :
    ∀ b ∈ asyncPollPrologue name params slot, ∀ n a bi, b ≠ Befehl.rufe n a bi := by
  intro b mem
  simp only [asyncPollPrologue, AsyncColdCall.pollCode, AsyncFrameLayout.clearDispatch,
    List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro n a bi h; cases h

private theorem asyncFragmentRufe (name : Identifier) (params : List (Ty .value))
    (result : Option (Ty .value)) (globals : Nat)
    (effects : Option (List CarrierEffect)) (body : Fragment) (sites : List CallSite)
    (hbody : RufeAusQuelle body.code sites) :
    RufeAusQuelle (asyncFunctionFragment name params result globals effects body).code sites := by
  change RufeAusQuelle ([asyncFunctionHeader name params result globals effects
      (asyncPollBody name params body)] ++
    ([Befehl.lesen 0 0, Befehl.blockEnde 1] ++ asyncPollPrologue name params 0 ++
      body.code)) sites
  rw [RufeAusQuelle.append_iff, RufeAusQuelle.append_iff, RufeAusQuelle.append_iff]
  refine ⟨?_, ?_, ?_, hbody⟩
  · exact RufeAusQuelle.einfach
      (b := asyncFunctionHeader name params result globals effects (asyncPollBody name params body))
      (by intro n a bi h; cases h) (sites := sites)
  · exact RufeAusQuelle.vonListe (fun b mem n a bi h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> cases h)
  · exact RufeAusQuelle.vonListe (asyncPrologue_keinRufe name params 0)

private theorem declRufe {before after} (d : Decl before after) (sites : List CallSite)
    (sub : ∀ site ∈ deklSites d, site ∈ sites) : RufeAusQuelle (decl d).code sites := by
  cases d with
  | constant name written _ value _ _ =>
      simp only [decl, deklSites, UnitBody.callSites, Fragment.anhaengen_code, Fragment.einzel_code,
        RufeAusQuelle.append_iff]
      exact ⟨ausdruck_keinRufe 0 value sites,
        RufeAusQuelle.einfach
          (b := Befehl.bindeWert 0 written.type true)
          (by intro n a bi h; cases h) (sites := sites)⟩
  | function name ordinary parameters result valid measure body distinct returns effects =>
      simp only [decl, deklSites, UnitBody.callSites, Fragment.anhaengen_code, Fragment.einzel_code]
      exact RufeAusQuelle.append_iff.mpr
        ⟨RufeAusQuelle.einfach
            (b := functionInstruction before name parameters result measure.isSome
              (functionCode result measure body) (declaredEffects effects))
            (by intro n a bi h; cases h) (sites := sites),
          functionCodeRufe measure body sites sub⟩
  | record exported name fields valid distinct =>
      simp only [decl, deklSites, UnitBody.callSites]
      exact RufeAusQuelle.einfach
        (b := Befehl.definiereRecord name.val (recordLabels fields) (recordTypes fields))
        (by intro n a bi h; cases h) (sites := sites)
  | tagged exported name first tail valid distinct =>
      simp only [decl, deklSites, UnitBody.callSites]
      exact RufeAusQuelle.einfach
        (b := Befehl.definiereVariante name.val (variantLabels (first :: tail))
          (variantPayloads (first :: tail)))
        (by intro n a bi h; cases h) (sites := sites)
  | table item =>
      simp only [decl, deklSites, UnitBody.callSites]
      exact RufeAusQuelle.einfach (b := tableInstruction item)
        (by intro n a bi h; cases h) (sites := sites)
  | effectGroup item =>
      simp only [decl, deklSites, UnitBody.callSites]
      exact RufeAusQuelle.einfach (b := Befehl.definiereEffektgruppe item.resolved)
        (by intro n a bi h; cases h) (sites := sites)
  | environment name abi row secret =>
      simp only [decl, deklSites, UnitBody.callSites]
      exact RufeAusQuelle.einfach (b := Befehl.waehleUmgebung name abi row)
        (by intro n a bi h; cases h) (sites := sites)
  | asyncFunction args =>
      simp only [decl, deklSites, UnitBody.callSites, Fragment.mitScope_code]
      exact asyncFragmentRufe args.1.name
        (args.1.parameters.map fun p => (Parameter.written p).type)
        (writtenResult args.1.result) (before.length) (declaredEffects args.1.effects)
        (functionCode args.1.result none args.1.body) sites
        (functionCodeRufe none args.1.body sites sub)

private theorem unitBodyRufe {before after} (body : UnitBody before after) :
    RufeAusQuelle (unitBody body).code body.callSites := by
  induction body with
  | done => simp only [unitBody, Fragment.leer, UnitBody.callSites]; exact RufeAusQuelle.nil []
  | step first rest ih =>
      simp only [unitBody, Fragment.anhaengen_code, UnitBody.callSites, RufeAusQuelle.append_iff]
      exact ⟨declRufe first _ (by
          intro site mem
          cases first <;> simp only [deklSites, UnitBody.callSites] at mem ⊢
          all_goals exact List.mem_append_left _ mem),
        RufeAusQuelle.mono (by
          intro x mem
          cases first <;> simp only [UnitBody.callSites] at mem ⊢
          all_goals first
            | exact mem
            | exact List.mem_append_right _ mem) ih⟩

private theorem programmRufe (u : Ast.Unit) :
    RufeAusQuelle (programm u).code u.2.callSites := by
  simp only [programm, Fragment.anhaengen_code, Fragment.einzel_code, Fragment.mitScope_code, RufeAusQuelle.append_iff]
  repeat' constructor
  all_goals first
    | exact unitBodyRufe u.2
    | (intro name args bind i lookup; cases i with
        | zero => simp only [List.getElem?_cons_zero] at lookup; cases lookup
        | succ i => simp at lookup)


/-- A unique synchronous signature names a synchronous function declaration,
    which has a function kernel. -/
private theorem signaturHatKern {before after} (body : UnitBody before after)
    {name : Identifier} {sig : CallSignature}
    (resolved : CallSignature.resolve body.callSignatures name = some sig)
    (sync : sig.asynchronous = false) :
    ∃ kern, findeKern body name = some kern := by
  induction body with
  | done =>
      simp only [UnitBody.callSignatures] at resolved
      cases resolved
  | step first rest ih =>
      cases first with
      | function fn ordinary params result valid decreases fnBody distinct returns effects =>
          by_cases same : fn.val == name.val
          · simp only [findeKern, same, if_true]
            exact ⟨⟨⟨_, _, fnBody⟩, decreases⟩, rfl⟩
          · have resolvedRest : CallSignature.resolve rest.callSignatures name = some sig := by
              simpa [CallSignature.resolve, UnitBody.callSignatures, same] using resolved
            simpa [findeKern, same] using ih resolvedRest
      | asyncFunction args =>
          by_cases same : args.1.name.val == name.val
          · cases hfilter : List.filter (fun signature => signature.name.val == name.val)
                rest.callSignatures with
            | nil =>
                simp [CallSignature.resolve, UnitBody.callSignatures, same, hfilter] at resolved
                subst sig
                simp at sync
            | cons x xs =>
                simp [CallSignature.resolve, UnitBody.callSignatures, same, hfilter] at resolved
          · have resolvedRest : CallSignature.resolve rest.callSignatures name = some sig := by
              simpa [CallSignature.resolve, UnitBody.callSignatures, same] using resolved
            exact ih resolvedRest
      | _ =>
          have resolvedRest : CallSignature.resolve rest.callSignatures name = some sig := by
            exact resolved
          exact ih resolvedRest


private theorem accepts_gewöhnlich {sig : CallSignature} {dest : CallDestination}
    (g : dest = .discard ∨ ∃ ty, dest = .value ty)
    (good : sig.accepts dest = true) : sig.asynchronous = false := by
  rcases g with rfl | ⟨ty, rfl⟩
  · simp only [CallSignature.accepts] at good
    cases h : sig.asynchronous <;> simp [h] at good ⊢
  · simp only [CallSignature.accepts] at good
    cases h : sig.asynchronous <;> simp [h] at good ⊢

/-- The target of an emitted call in an admitted unit has a function kernel. -/
theorem rufZielHatKern {u : Ast.Unit} (checked : u.2.checkCalls = true)
    {name : Identifier} {args : List (Ty .value)} {bind : Option (Ty .value)} {pc : Nat}
    (atPC : (programm u).code[pc]? = some (Befehl.rufe name args bind)) :
    ∃ kern, findeKern u.2 name = some kern := by
  obtain ⟨site, mem, named, dest⟩ := programmRufe u name args bind pc atPC
  obtain ⟨typed, resolved⟩ := (unitCallTyping _ _ u.2).mp checked site mem
  have sync : typed.signature.asynchronous = false :=
    accepts_gewöhnlich dest typed.compatible
  rw [← named]
  exact signaturHatKern u.2 typed.resolved sync

end Gabbro.Core.Beobachtung
