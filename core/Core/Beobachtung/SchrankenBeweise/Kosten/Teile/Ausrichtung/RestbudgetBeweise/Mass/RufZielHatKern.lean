/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/RufZielHatKern.lean
  Subject:   Every emitted call instruction names a synchronous declaration with
             a function kernel; the lifting of call provenance to whole units.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.RufeHerkunft

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The call sites contributed by one declaration. -/
private def deklSites {before after} : Decl before after → List CallSite
  | .function _ _ _ _ _ _ body _ _ _ _ => body.callSites
  | .asyncFunction args => args.1.body.callSites
  | _ => []

private theorem deklSites_sub {before after} (d : Decl before after) :
    ∀ site ∈ deklSites d,
      site ∈ (UnitBody.step d (UnitBody.done : UnitBody after after)).callSites := by
  intro site mem
  cases d <;> simp only [deklSites, UnitBody.callSites] at mem ⊢
  all_goals first | exact mem | exact List.mem_append_left _ mem | cases mem

/-- The code of a synchronous function body. The expression prefix and the
    trailing return never call; the braced body calls only at its source sites. -/
private theorem functionCodeRufe {result scope} (measure : Option (Measure scope))
    (body : BracedBlock (writtenResult result) scope) (sites : List CallSite)
    (sub : ∀ site ∈ body.callSites, site ∈ sites) :
    RufeAusQuelle (functionCode result measure body).code sites := by
  change RufeAusQuelle ((measurePrologue measure).code ++ (bracedBlock body).code ++
    [Befehl.rueckVoid]) sites
  cases measure with
  | none =>
      simp only [measurePrologue, Fragment.anhaengen_code, Fragment.einzel_code,
        Fragment.leer_code]
      rw [RufeAusQuelle.append_iff]
      exact ⟨RufeAusQuelle.mono sub (braced_rufe_herkunft body),
        RufeAusQuelle.einfach (by intro n a bi h; cases h) (sites := sites)⟩
  | some m =>
      simp only [measurePrologue, Fragment.anhaengen_code, Fragment.einzel_code]
      rw [RufeAusQuelle.append_iff]
      constructor
      · rw [RufeAusQuelle.append_iff]
        constructor
        · rw [RufeAusQuelle.append_iff]
          exact ⟨ausdruck_keinRufe 0 m.expression sites,
            RufeAusQuelle.einfach (by intro n a bi h; cases h) (sites := sites)⟩
        · exact RufeAusQuelle.mono sub (braced_rufe_herkunft body)
      · exact RufeAusQuelle.einfach (by intro n a bi h; cases h) (sites := sites)

/-- The cold-call poll prologue only moves values and clears dispatch; it never
    issues a direct call. -/
private theorem asyncPrologue_keinRufe (name : Identifier) (params : List (Ty .value)) (slot : Nat) :
    ∀ b ∈ asyncPollPrologue name params slot, ∀ n a bi, b ≠ Befehl.rufe n a bi := by
  intro b mem
  simp only [asyncPollPrologue, AsyncColdCall.pollCode, AsyncFrameLayout.clearDispatch,
    List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro n a bi h; cases h

/-- The async function header and poll prologue never call directly; the
    function code calls only at its source sites. -/
private theorem asyncFragmentRufe (name : Identifier) (params : List (Ty .value))
    (result : Option (Ty .value)) (globals : Nat)
    (effects : Option (List CarrierEffect)) (body : Fragment) (sites : List CallSite)
    (hbody : RufeAusQuelle body.code sites) :
    RufeAusQuelle (asyncFunctionFragment name params result globals effects body).code sites := by
  change RufeAusQuelle ([asyncFunctionHeader name params result globals effects
      (asyncPollBody name params body)] ++
    (([Befehl.lesen 0 0, Befehl.blockEnde 1] ++ asyncPollPrologue name params 0) ++
      body.code)) sites
  rw [RufeAusQuelle.append_iff]
  constructor
  · exact RufeAusQuelle.einfach
      (b := asyncFunctionHeader name params result globals effects (asyncPollBody name params body))
      (by intro n a bi h; cases h) (sites := sites)
  · rw [RufeAusQuelle.append_iff]
    constructor
    · rw [RufeAusQuelle.append_iff]
      constructor
      · apply RufeAusQuelle.vonListe
        intro b mem n a bi hEq
        simp only [List.mem_cons, List.mem_singleton] at mem
        rcases mem with rfl | rfl | memNil
        · cases hEq
        · cases hEq
        · cases memNil
      · exact RufeAusQuelle.vonListe (asyncPrologue_keinRufe name params 0)
    · exact hbody

private theorem declRufe_function {before} (name : Identifier) (ordinary : directName name)
    (parameters : List (Parameter before)) (result : Option WrittenType)
    (valid : ∀ t ∈ result.toList, WrittenType.valid before t)
    (decreases : Option (Measure (functionScope before parameters)))
    (body : BracedBlock (writtenResult result) (functionScope before parameters))
    (distinct : (parameters.map (fun p => p.name.val)).Nodup)
    (returns : result.isSome = true → body.returns = true)
    (effects : Option (EffectClause before parameters))
    (vertrag : FnVertrag before parameters)
    (sites : List CallSite) (sub : ∀ site ∈ body.callSites, site ∈ sites) :
    RufeAusQuelle (decl (Decl.function name ordinary parameters result valid decreases body
      distinct returns effects vertrag)).code sites := by
  simp only [decl, Fragment.mitScope_code, Fragment.anhaengen_code, Fragment.einzel_code]
  rw [RufeAusQuelle.append_iff]
  exact ⟨RufeAusQuelle.einfach (by intro n a bi h; cases h) (sites := sites),
    functionCodeRufe decreases body sites sub⟩

private theorem declRufe_asyncFunction {before} (args : Surface.AsyncFunctionArgs before)
    (sites : List CallSite) (sub : ∀ site ∈ args.1.body.callSites, site ∈ sites) :
    RufeAusQuelle (decl (Decl.asyncFunction args)).code sites := by
  simp only [decl, Fragment.mitScope_code]
  exact asyncFragmentRufe args.1.name
    (args.1.parameters.map fun p => (Parameter.written p).type)
    (writtenResult args.1.result) before.length (declaredEffects args.1.effects)
    (functionCode args.1.result none args.1.body) sites
    (functionCodeRufe none args.1.body sites sub)

private theorem declRufe_constant (before : Scope) (name : Identifier) (ordinary : ordinaryLocal name)
    (written : WrittenType) (valid : written.valid before) (value : Expr before type)
    (staticValue : value.static) (fits : Fits type written.type) (sites : List CallSite) :
    RufeAusQuelle (decl (Decl.constant name ordinary written valid value staticValue fits)).code sites := by
  simp only [decl, Fragment.mitScope_code, Fragment.anhaengen_code, Fragment.einzel_code]
  rw [RufeAusQuelle.append_iff]
  exact ⟨ausdruck_keinRufe 0 value sites,
    RufeAusQuelle.einfach (b := .bindeWert 0 written.type true)
      (by intro n a bi h; cases h) (sites := sites)⟩

private theorem declRufe_record (before : Scope) (exported : Bool) (name : Identifier)
    (fields : List RecordMember) (valid : ∀ member ∈ fields, member.written.valid before)
    (distinct : ((recordLabels fields).map Subtype.val).Nodup) (sites : List CallSite) :
    RufeAusQuelle (decl (Decl.record exported name fields valid distinct)).code sites := by
  simp only [decl, Fragment.mitScope_code]
  exact RufeAusQuelle.einfach
    (b := .definiereRecord name.val (recordLabels fields) (recordTypes fields))
    (by intro n a bi h; cases h) (sites := sites)

private theorem declRufe_tagged (before : Scope) (exported : Bool) (name : Identifier)
    (first : VariantMember) (tail : List VariantMember)
    (valid : ∀ member ∈ first :: tail, member.valid before)
    (distinct : ((variantLabels (first :: tail)).map Subtype.val).Nodup) (sites : List CallSite) :
    RufeAusQuelle (decl (Decl.tagged exported name first tail valid distinct)).code sites := by
  simp only [decl, Fragment.mitScope_code]
  exact RufeAusQuelle.einfach
    (b := .definiereVariante name.val (variantLabels (first :: tail))
      (variantPayloads (first :: tail)))
    (by intro n a bi h; cases h) (sites := sites)

private theorem declRufe_table (before : Scope) (item : TableDeclaration before) (sites : List CallSite) :
    RufeAusQuelle (decl (Decl.table item)).code sites := by
  simp only [decl, Fragment.mitScope_code]
  exact RufeAusQuelle.einfach (b := tableInstruction item)
    (by intro n a bi h; cases h) (sites := sites)

private theorem declRufe_effectGroup (before : Scope) (item : EffectGroupDeclaration before)
    (sites : List CallSite) :
    RufeAusQuelle (decl (Decl.effectGroup item)).code sites := by
  simp only [decl, Fragment.mitScope_code]
  exact RufeAusQuelle.einfach (b := .definiereEffektgruppe item.resolved)
    (by intro n a bi h; cases h) (sites := sites)

private theorem declRufe_environment (before : Scope) (name : Identifier) (abi : DienstAbi)
    (row : FirmwareZeile) (secret : Bool) (sites : List CallSite) :
    RufeAusQuelle (decl (Decl.environment (before := before) name abi row secret)).code sites := by
  simp only [decl, Fragment.mitScope_code]
  exact RufeAusQuelle.einfach (b := .waehleUmgebung name abi row)
    (by intro n a bi h; cases h) (sites := sites)

private theorem declRufe {before after} (d : Decl before after) (sites : List CallSite)
    (sub : ∀ site ∈ deklSites d, site ∈ sites) : RufeAusQuelle (decl d).code sites := by
  cases d with
  | constant name ordinary written valid value staticValue fits =>
      exact declRufe_constant before name ordinary written valid value staticValue fits sites
  | function name ordinary parameters result valid decreases body distinct returns effects vertrag =>
      exact declRufe_function name ordinary parameters result valid decreases body
        distinct returns effects vertrag sites sub
  | record exported name fields valid distinct =>
      exact declRufe_record before exported name fields valid distinct sites
  | tagged exported name first tail valid distinct =>
      exact declRufe_tagged before exported name first tail valid distinct sites
  | table item => exact declRufe_table before item sites
  | effectGroup item => exact declRufe_effectGroup before item sites
  | environment name abi row secret => exact declRufe_environment before name abi row secret sites
  | asyncFunction args => exact declRufe_asyncFunction args sites sub

private theorem unitBodyRufe {before after} (body : UnitBody before after) :
    RufeAusQuelle (unitBody body).code body.callSites := by
  induction body with
  | done =>
      simp only [unitBody, Fragment.leer_code, UnitBody.callSites]
      exact RufeAusQuelle.nil []
  | step first rest ih =>
      simp only [unitBody, Fragment.anhaengen_code, UnitBody.callSites]
      rw [RufeAusQuelle.append_iff]
      refine ⟨?_, RufeAusQuelle.mono (by
        intro x mem
        cases first <;> simp only [UnitBody.callSites] at ⊢
        all_goals first | exact mem | exact List.mem_append_right _ mem) ih⟩
      apply declRufe first
      intro site mem
      cases first <;> simp only [deklSites, UnitBody.callSites] at mem ⊢
      all_goals first | exact mem | exact List.mem_append_left _ mem | cases mem

private theorem programmRufe (u : Ast.Unit) :
    RufeAusQuelle (programm u).code u.2.callSites := by
  simp only [programm, Fragment.anhaengen_code, Fragment.einzel_code, Fragment.mitScope_code]
  rw [RufeAusQuelle.append_iff]
  rw [RufeAusQuelle.append_iff]
  refine ⟨⟨unitBodyRufe u.2, ?_⟩, ?_⟩
  · exact RufeAusQuelle.einfach
      (b := .starte mainName) (by intro n a bi h; cases h) (sites := u.2.callSites)
  · exact RufeAusQuelle.einfach
      (b := .ende) (by intro n a bi h; cases h) (sites := u.2.callSites)

/-- A unique call-signature match points into the signature list. -/
private theorem resolve_mem {sigs : List CallSignature} {name : Identifier} {sig : CallSignature}
    (resolved : CallSignature.resolve sigs name = some sig) :
    sig ∈ sigs ∧ sig.name.val == name.val := by
  unfold CallSignature.resolve at resolved
  cases hfilter : List.filter (fun s => s.name.val == name.val) sigs with
  | nil => simp only [hfilter] at resolved; cases resolved
  | cons first tail =>
      cases tail with
      | nil =>
          simp only [hfilter] at resolved
          have eq : first = sig := Option.some.inj resolved
          subst sig
          have memFilter : first ∈ List.filter (fun s => s.name.val == name.val) sigs := by
            rw [hfilter]
            exact List.mem_cons_self
          exact ⟨(List.mem_filter.mp memFilter).1, (List.mem_filter.mp memFilter).2⟩
      | cons second more =>
          simp only [hfilter] at resolved
          cases resolved

/-- A synchronous signature in a unit body names a synchronous function
    declaration, which carries a function kernel. -/
private theorem signaturHatKern {before after} (body : UnitBody before after)
    {sig : CallSignature} (mem : sig ∈ body.callSignatures)
    (sync : sig.asynchronous = false) :
    ∃ kern, findeKern body sig.name = some kern := by
  induction body with
  | done => cases mem
  | step first rest ih =>
      cases first with
      | function fn ordinary params result valid decreases fnBody distinct returns effects =>
          simp only [UnitBody.callSignatures] at mem
          rcases List.mem_cons.mp mem with head | tail
          · rw [head]
            simp only [findeKern, beq_self_eq_true, if_true]
            exact ⟨⟨⟨_, _, fnBody⟩, decreases⟩, rfl⟩
          · obtain ⟨kern, found⟩ := ih tail
            by_cases same : fn.val == sig.name.val
            · simp only [findeKern, same, if_true]
              exact ⟨⟨⟨_, _, fnBody⟩, decreases⟩, rfl⟩
            · simpa only [findeKern, same] using ⟨kern, found⟩
      | asyncFunction args =>
          simp only [UnitBody.callSignatures] at mem
          rcases List.mem_cons.mp mem with head | tail
          · rw [head] at sync
            cases sync
          · exact ih tail
      | _ =>
          simp only [UnitBody.callSignatures] at mem
          exact ih mem

private theorem accepts_gewöhnlich {sig : CallSignature} {dest : CallDestination}
    (g : dest = .discard ∨ ∃ ty, dest = .value ty)
    (good : sig.accepts dest = true) : sig.asynchronous = false := by
  rcases g with rfl | ⟨ty, rfl⟩
  · simp only [CallSignature.accepts] at good
    cases h : sig.asynchronous <;> simp only [h, Bool.not_true, Bool.false_eq_true] at good ⊢
  · simp only [CallSignature.accepts] at good
    cases h : sig.asynchronous <;>
      simp only [h, Bool.not_true, Bool.false_and, Bool.false_eq_true] at good ⊢

/-- The target of an emitted call in an admitted unit has a function kernel. -/
theorem rufZielHatKern {u : Ast.Unit} (checked : u.2.checkCalls = true)
    {name : Identifier} {args : List (Ty .value)} {bind : Option (Ty .value)} {pc : Nat}
    (atPC : (programm u).code[pc]? = some (Befehl.rufe name args bind)) :
    ∃ kern, findeKern u.2 name = some kern := by
  obtain ⟨site, mem, named, dest⟩ := programmRufe u name args bind pc atPC
  obtain ⟨typed, resolved⟩ := (unitCallTyping _ _ u.2).mp checked site mem
  have sync : typed.signature.asynchronous = false :=
    accepts_gewöhnlich dest typed.compatible
  obtain ⟨memSig, nameEq⟩ := resolve_mem typed.resolved
  obtain ⟨kern, found⟩ := signaturHatKern u.2 memSig sync
  refine ⟨kern, ?_⟩
  have eq : typed.signature.name = site.call.name := Subtype.ext (beq_iff_eq.mp nameEq)
  rw [eq] at found
  rw [← named]
  exact found

end Gabbro.Core.Beobachtung
