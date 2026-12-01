module

public import Core.Ast.Inventory.Entries.ScalarTypes
public import Core.Ast.Program.WrittenTypes
public import Core.Ast.LowLevel.Meaning
public import Core.Ast.Aggregate.Types

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine Annahme Katalog Waechter
open Gabbro.Core.Text

def wrapTypeUse : WrittenType → Prop
  | .wrap _ => True
  | _ => False

def embedTypeUse : WrittenType → Prop
  | .embed _ _ _ _ _ => True
  | _ => False

def rawTypeUse : WrittenType → Prop
  | .raw _ _ => True
  | _ => False

def entryVoidTypeUse : WrittenType → Prop
  | .entryVoid _ => True
  | _ => False

def entryResultTypeUse : WrittenType → Prop
  | .entryResult _ _ => True
  | _ => False

def dynTypeUse : WrittenType → Prop
  | .dyn _ _ _ => True
  | _ => False

private def extName : Identifier :=
  ⟨['x'], ⟨'x', [], rfl,
    Or.inl (Or.inl ⟨by change 97 ≤ 120; omega, by change 120 ≤ 122; omega⟩),
    by intro a m; cases m⟩⟩

private def voidName : Identifier :=
  keywordName 'v' [] (by decide) (fun _ member => (List.not_mem_nil member).elim)

private def voidBinding : Binding :=
  ⟨voidName, .productEnd, true, false, false⟩

def WrapBindingErfuellbarAussage : Prop :=
  ∀ platform start,
    ∃ args : {a : Surface.MutableLocalArgs [] none // wrapTypeUse a.written},
      (typeUseForm ([], none) wrapTypeUse).ErfuellbarAm platform start args

private theorem wrapBindingErfuellbarAm : WrapBindingErfuellbarAussage := by
  intro platform start
  have ordinary : ordinaryLocal extName := (directName_of_singleton (name := extName) rfl).1
  let argsVal : Surface.MutableLocalArgs [] none :=
    ⟨extName, ordinary, .wrap .bool, trivial, .bool, .trueLit, trivial⟩
  let args : {a : Surface.MutableLocalArgs [] none // wrapTypeUse a.written} := ⟨argsVal, trivial⟩
  let form := typeUseForm ([], none) wrapTypeUse
  let E := form.einheit platform args
  let s₀ := (I.startzustand E start).2
  let s₁ := (Befehl.wahrheitswert 0 true).nach eintritt s₀
  have step : E.system.ISchritt eintritt s₀ () [plan] s₁ :=
    ⟨.wahrheitswert 0 true, rfl, rfl, rfl⟩
  have reached : E.system.IErreichbar s₀ s₁ := .schritt eintritt () [plan] .start step
  exact ⟨args, form.erfuellbar_aus_erreichbar platform start args s₁ reached
    (form.realisiert (scalarType_am_ort wrapTypeUse ([], none)) platform args s₁ rfl rfl rfl rfl)
    (by intro g guard; cases guard)⟩

def WrapRegistryAussage : Prop :=
  (∀ scope inner rest, (valid : (WrittenType.wrap inner).valid scope) →
    (∀ more, rest ≠ keyword "in" :: more) →
    TypeReads scope ((WrittenType.wrap inner).printPieces.map PrintedToken.value ++ rest)
      (.wrap inner) rest) ∧
  (∀ inner, (WrittenType.wrap inner).type = inner.type) ∧
  (∀ inner, (WrittenType.wrap inner).secret = inner.secret) ∧
  (∀ target inner, LowLevel.layout target (.wrap inner) = LowLevel.layout target inner) ∧
  (∃ w, wrapTypeUse w) ∧
  (∀ ctx, (typeUseForm ctx wrapTypeUse).ParseAussage) ∧
  (∀ ctx, (typeUseForm ctx wrapTypeUse).ElaboriertAussage) ∧
  (∀ ctx, (typeUseForm ctx wrapTypeUse).RealisiertAussage) ∧
  (∀ ctx, (typeUseForm ctx wrapTypeUse).AnnahmeAussage) ∧
  (∀ ctx, (typeUseForm ctx wrapTypeUse).IdealAussage) ∧
  (∀ ctx, (typeUseForm ctx wrapTypeUse).EinheitAussage) ∧
  (∀ ctx, (typeUseForm ctx wrapTypeUse).ImplAussage) ∧
  (∀ ctx, (typeUseForm ctx wrapTypeUse).ErhaltungsAussage) ∧
  WrapBindingErfuellbarAussage

theorem wrapRegistry : WrapRegistryAussage := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro scope inner rest valid closed
    exact WrittenType.printReads _ valid closed
  · intro inner; rfl
  · intro inner; rfl
  · intro target inner; rfl
  · exact ⟨.wrap .bool, trivial⟩
  · exact scalarTypeParse _
  · exact scalarTypeElaboriert _
  · exact scalarTypeRealisiert _
  · exact scalarTypeAnnahme _
  · exact scalarTypeIdeal _
  · exact scalarTypeEinheit _
  · exact scalarTypeImpl _
  · exact scalarTypeErhaltung _
  · exact wrapBindingErfuellbarAm

public theorem wrapTypeEntry : RegistryPacketProof ``WrittenType.wrap WrapRegistryAussage :=
  ⟨wrapRegistry⟩

def EmbedBindingErfuellbarAussage : Prop :=
  ∀ platform start,
    ∃ args : {a : Surface.MutableLocalArgs [] none // embedTypeUse a.written},
      (typeUseForm ([], none) embedTypeUse).ErfuellbarAm platform start args

private theorem embedBindingErfuellbarAm : EmbedBindingErfuellbarAussage := by
  intro platform start
  have ordinary : ordinaryLocal extName := (directName_of_singleton (name := extName) rfl).1
  have validEmbed : (WrittenType.embed .bool .bool 0 0 1).valid [] := by
    simp only [WrittenType.valid]
    exact ⟨trivial, trivial, Nat.zero_le _⟩
  let argsVal : Surface.MutableLocalArgs [] none :=
    ⟨extName, ordinary, .embed .bool .bool 0 0 1, validEmbed, .bool, .trueLit, trivial⟩
  let args : {a : Surface.MutableLocalArgs [] none // embedTypeUse a.written} := ⟨argsVal, trivial⟩
  let form := typeUseForm ([], none) embedTypeUse
  let E := form.einheit platform args
  let s₀ := (I.startzustand E start).2
  let s₁ := (Befehl.wahrheitswert 0 true).nach eintritt s₀
  have step : E.system.ISchritt eintritt s₀ () [plan] s₁ :=
    ⟨.wahrheitswert 0 true, rfl, rfl, rfl⟩
  have reached : E.system.IErreichbar s₀ s₁ := .schritt eintritt () [plan] .start step
  exact ⟨args, form.erfuellbar_aus_erreichbar platform start args s₁ reached
    (form.realisiert (scalarType_am_ort embedTypeUse ([], none)) platform args s₁ rfl rfl rfl rfl)
    (by intro g guard; cases guard)⟩

def EmbedRegistryAussage : Prop :=
  (∀ scope base field hi lo scale rest,
    (valid : (WrittenType.embed base field hi lo scale).valid scope) →
    (∀ more, rest ≠ keyword "in" :: more) →
    TypeReads scope ((WrittenType.embed base field hi lo scale).printPieces.map PrintedToken.value ++ rest)
      (.embed base field hi lo scale) rest) ∧
  (∀ base field hi lo scale, (WrittenType.embed base field hi lo scale).type = field.type) ∧
  (∀ base field hi lo scale,
    (WrittenType.embed base field hi lo scale).secret = (base.secret || field.secret)) ∧
  (∀ target base field hi lo scale,
    LowLevel.layout target (.embed base field hi lo scale) = LowLevel.layout target field) ∧
  (∃ w, embedTypeUse w) ∧
  (∀ ctx, (typeUseForm ctx embedTypeUse).ParseAussage) ∧
  (∀ ctx, (typeUseForm ctx embedTypeUse).ElaboriertAussage) ∧
  (∀ ctx, (typeUseForm ctx embedTypeUse).RealisiertAussage) ∧
  (∀ ctx, (typeUseForm ctx embedTypeUse).AnnahmeAussage) ∧
  (∀ ctx, (typeUseForm ctx embedTypeUse).IdealAussage) ∧
  (∀ ctx, (typeUseForm ctx embedTypeUse).EinheitAussage) ∧
  (∀ ctx, (typeUseForm ctx embedTypeUse).ImplAussage) ∧
  (∀ ctx, (typeUseForm ctx embedTypeUse).ErhaltungsAussage) ∧
  EmbedBindingErfuellbarAussage

theorem embedRegistry : EmbedRegistryAussage := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro scope base field hi lo scale rest valid closed
    exact WrittenType.printReads _ valid closed
  · intro base field hi lo scale; rfl
  · intro base field hi lo scale; rfl
  · intro target base field hi lo scale; rfl
  · exact ⟨.embed .bool .bool 0 0 1, trivial⟩
  · exact scalarTypeParse _
  · exact scalarTypeElaboriert _
  · exact scalarTypeRealisiert _
  · exact scalarTypeAnnahme _
  · exact scalarTypeIdeal _
  · exact scalarTypeEinheit _
  · exact scalarTypeImpl _
  · exact scalarTypeErhaltung _
  · exact embedBindingErfuellbarAm

public theorem embedTypeEntry : RegistryPacketProof ``WrittenType.embed EmbedRegistryAussage :=
  ⟨embedRegistry⟩

def RawBindingErfuellbarAussage : Prop :=
  ∀ platform start,
    ∃ args : {a : Surface.MutableLocalArgs [] none // rawTypeUse a.written},
      (typeUseForm ([], none) rawTypeUse).ErfuellbarAm platform start args

private theorem rawBindingErfuellbarAm : RawBindingErfuellbarAussage := by
  intro platform start
  have ordinary : ordinaryLocal extName := (directName_of_singleton (name := extName) rfl).1
  let argsVal : Surface.MutableLocalArgs [] none :=
    ⟨extName, ordinary, .raw ['b'] .bool, trivial, .bool, .trueLit, trivial⟩
  let args : {a : Surface.MutableLocalArgs [] none // rawTypeUse a.written} := ⟨argsVal, trivial⟩
  let form := typeUseForm ([], none) rawTypeUse
  let E := form.einheit platform args
  let s₀ := (I.startzustand E start).2
  let s₁ := (Befehl.wahrheitswert 0 true).nach eintritt s₀
  have step : E.system.ISchritt eintritt s₀ () [plan] s₁ :=
    ⟨.wahrheitswert 0 true, rfl, rfl, rfl⟩
  have reached : E.system.IErreichbar s₀ s₁ := .schritt eintritt () [plan] .start step
  exact ⟨args, form.erfuellbar_aus_erreichbar platform start args s₁ reached
    (form.realisiert (scalarType_am_ort rawTypeUse ([], none)) platform args s₁ rfl rfl rfl rfl)
    (by intro g guard; cases guard)⟩

def RawRegistryAussage : Prop :=
  (∀ scope spelling denotation rest, (valid : (WrittenType.raw spelling denotation).valid scope) →
    (∀ more, rest ≠ keyword "in" :: more) →
    TypeReads scope ((WrittenType.raw spelling denotation).printPieces.map PrintedToken.value ++ rest)
      (.raw spelling denotation) rest) ∧
  (∀ spelling denotation, (WrittenType.raw spelling denotation).type = denotation.type) ∧
  (∀ spelling denotation, (WrittenType.raw spelling denotation).secret = denotation.secret) ∧
  (∀ target spelling denotation,
    LowLevel.layout target (.raw spelling denotation) = LowLevel.layout target denotation) ∧
  (∃ w, rawTypeUse w) ∧
  (∀ ctx, (typeUseForm ctx rawTypeUse).ParseAussage) ∧
  (∀ ctx, (typeUseForm ctx rawTypeUse).ElaboriertAussage) ∧
  (∀ ctx, (typeUseForm ctx rawTypeUse).RealisiertAussage) ∧
  (∀ ctx, (typeUseForm ctx rawTypeUse).AnnahmeAussage) ∧
  (∀ ctx, (typeUseForm ctx rawTypeUse).IdealAussage) ∧
  (∀ ctx, (typeUseForm ctx rawTypeUse).EinheitAussage) ∧
  (∀ ctx, (typeUseForm ctx rawTypeUse).ImplAussage) ∧
  (∀ ctx, (typeUseForm ctx rawTypeUse).ErhaltungsAussage) ∧
  RawBindingErfuellbarAussage

theorem rawRegistry : RawRegistryAussage := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro scope spelling denotation rest valid closed
    exact WrittenType.printReads _ valid closed
  · intro spelling denotation; rfl
  · intro spelling denotation; rfl
  · intro target spelling denotation; rfl
  · exact ⟨.raw ['b'] .bool, trivial⟩
  · exact scalarTypeParse _
  · exact scalarTypeElaboriert _
  · exact scalarTypeRealisiert _
  · exact scalarTypeAnnahme _
  · exact scalarTypeIdeal _
  · exact scalarTypeEinheit _
  · exact scalarTypeImpl _
  · exact scalarTypeErhaltung _
  · exact rawBindingErfuellbarAm

public theorem rawTypeEntry : RegistryPacketProof ``WrittenType.raw RawRegistryAussage :=
  ⟨rawRegistry⟩

def EntryVoidBindingErfuellbarAussage : Prop :=
  ∀ platform start,
    ∃ args : {a : Surface.MutableLocalArgs [voidBinding] none // entryVoidTypeUse a.written},
      (typeUseForm ([voidBinding], none) entryVoidTypeUse).ErfuellbarAm platform start args

private theorem entryVoidBindingErfuellbarAm : EntryVoidBindingErfuellbarAussage := by
  intro platform start
  have ordinary : ordinaryLocal voidName := (directName_of_singleton (name := voidName) rfl).1
  let ref : Local [voidBinding] .productEnd := .here
  have visible : ref.visible := ⟨trivial, trivial⟩
  let argsVal : Surface.MutableLocalArgs [voidBinding] none :=
    ⟨voidName, ordinary, .entryVoid ['f'], trivial, .productEnd,
      Expr.variable ref visible ordinary, rfl⟩
  let args : {a : Surface.MutableLocalArgs [voidBinding] none // entryVoidTypeUse a.written} :=
    ⟨argsVal, trivial⟩
  let form := typeUseForm ([voidBinding], none) entryVoidTypeUse
  let E := form.einheit platform args
  let s₀ := (I.startzustand E start).2
  let s₁ := (Befehl.lesen 0 ref.index).nach eintritt s₀
  have step : E.system.ISchritt eintritt s₀ () [plan] s₁ :=
    ⟨.lesen 0 ref.index, rfl, rfl, rfl⟩
  have reached : E.system.IErreichbar s₀ s₁ := .schritt eintritt () [plan] .start step
  exact ⟨args, form.erfuellbar_aus_erreichbar platform start args s₁ reached
    (form.realisiert (scalarType_am_ort entryVoidTypeUse ([voidBinding], none)) platform args s₁
      rfl rfl rfl rfl)
    (by intro g guard; cases guard)⟩

def EntryVoidRegistryAussage : Prop :=
  (∀ scope params rest, (∀ more, rest ≠ keyword "in" :: more) →
    TypeReads scope ((WrittenType.entryVoid params).printPieces.map PrintedToken.value ++ rest)
      (.entryVoid params) rest) ∧
  (∀ params, (WrittenType.entryVoid params).type = .productEnd) ∧
  (∀ params, (WrittenType.entryVoid params).secret = false) ∧
  (∀ target params, LowLevel.layout target (.entryVoid params) = none) ∧
  (∃ w, entryVoidTypeUse w) ∧
  (∀ ctx, (typeUseForm ctx entryVoidTypeUse).ParseAussage) ∧
  (∀ ctx, (typeUseForm ctx entryVoidTypeUse).ElaboriertAussage) ∧
  (∀ ctx, (typeUseForm ctx entryVoidTypeUse).RealisiertAussage) ∧
  (∀ ctx, (typeUseForm ctx entryVoidTypeUse).AnnahmeAussage) ∧
  (∀ ctx, (typeUseForm ctx entryVoidTypeUse).IdealAussage) ∧
  (∀ ctx, (typeUseForm ctx entryVoidTypeUse).EinheitAussage) ∧
  (∀ ctx, (typeUseForm ctx entryVoidTypeUse).ImplAussage) ∧
  (∀ ctx, (typeUseForm ctx entryVoidTypeUse).ErhaltungsAussage) ∧
  EntryVoidBindingErfuellbarAussage

theorem entryVoidRegistry : EntryVoidRegistryAussage := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro scope params rest closed
    exact WrittenType.printReads _ trivial closed
  · intro params; rfl
  · intro params; rfl
  · intro target params; rfl
  · exact ⟨.entryVoid ['f'], trivial⟩
  · exact scalarTypeParse _
  · exact scalarTypeElaboriert _
  · exact scalarTypeRealisiert _
  · exact scalarTypeAnnahme _
  · exact scalarTypeIdeal _
  · exact scalarTypeEinheit _
  · exact scalarTypeImpl _
  · exact scalarTypeErhaltung _
  · exact entryVoidBindingErfuellbarAm

public theorem entryVoidTypeEntry :
    RegistryPacketProof ``WrittenType.entryVoid EntryVoidRegistryAussage :=
  ⟨entryVoidRegistry⟩

def EntryResultBindingErfuellbarAussage : Prop :=
  ∀ platform start,
    ∃ args : {a : Surface.MutableLocalArgs [] none // entryResultTypeUse a.written},
      (typeUseForm ([], none) entryResultTypeUse).ErfuellbarAm platform start args

private theorem entryResultBindingErfuellbarAm : EntryResultBindingErfuellbarAussage := by
  intro platform start
  have ordinary : ordinaryLocal extName := (directName_of_singleton (name := extName) rfl).1
  let argsVal : Surface.MutableLocalArgs [] none :=
    ⟨extName, ordinary, .entryResult ['f'] .bool, trivial, .bool, .trueLit, trivial⟩
  let args : {a : Surface.MutableLocalArgs [] none // entryResultTypeUse a.written} :=
    ⟨argsVal, trivial⟩
  let form := typeUseForm ([], none) entryResultTypeUse
  let E := form.einheit platform args
  let s₀ := (I.startzustand E start).2
  let s₁ := (Befehl.wahrheitswert 0 true).nach eintritt s₀
  have step : E.system.ISchritt eintritt s₀ () [plan] s₁ :=
    ⟨.wahrheitswert 0 true, rfl, rfl, rfl⟩
  have reached : E.system.IErreichbar s₀ s₁ := .schritt eintritt () [plan] .start step
  exact ⟨args, form.erfuellbar_aus_erreichbar platform start args s₁ reached
    (form.realisiert (scalarType_am_ort entryResultTypeUse ([], none)) platform args s₁ rfl rfl rfl rfl)
    (by intro g guard; cases guard)⟩

def EntryResultRegistryAussage : Prop :=
  (∀ scope params result rest, (valid : (WrittenType.entryResult params result).valid scope) →
    (∀ more, rest ≠ keyword "in" :: more) →
    TypeReads scope
      ((WrittenType.entryResult params result).printPieces.map PrintedToken.value ++ rest)
      (.entryResult params result) rest) ∧
  (∀ params result, (WrittenType.entryResult params result).type = result.type) ∧
  (∀ params result, (WrittenType.entryResult params result).secret = result.secret) ∧
  (∀ target params result, LowLevel.layout target (.entryResult params result) = none) ∧
  (∃ w, entryResultTypeUse w) ∧
  (∀ ctx, (typeUseForm ctx entryResultTypeUse).ParseAussage) ∧
  (∀ ctx, (typeUseForm ctx entryResultTypeUse).ElaboriertAussage) ∧
  (∀ ctx, (typeUseForm ctx entryResultTypeUse).RealisiertAussage) ∧
  (∀ ctx, (typeUseForm ctx entryResultTypeUse).AnnahmeAussage) ∧
  (∀ ctx, (typeUseForm ctx entryResultTypeUse).IdealAussage) ∧
  (∀ ctx, (typeUseForm ctx entryResultTypeUse).EinheitAussage) ∧
  (∀ ctx, (typeUseForm ctx entryResultTypeUse).ImplAussage) ∧
  (∀ ctx, (typeUseForm ctx entryResultTypeUse).ErhaltungsAussage) ∧
  EntryResultBindingErfuellbarAussage

theorem entryResultRegistry : EntryResultRegistryAussage := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro scope params result rest valid closed
    exact WrittenType.printReads _ valid closed
  · intro params result; rfl
  · intro params result; rfl
  · intro target params result; rfl
  · exact ⟨.entryResult ['f'] .bool, trivial⟩
  · exact scalarTypeParse _
  · exact scalarTypeElaboriert _
  · exact scalarTypeRealisiert _
  · exact scalarTypeAnnahme _
  · exact scalarTypeIdeal _
  · exact scalarTypeEinheit _
  · exact scalarTypeImpl _
  · exact scalarTypeErhaltung _
  · exact entryResultBindingErfuellbarAm

public theorem entryResultTypeEntry :
    RegistryPacketProof ``WrittenType.entryResult EntryResultRegistryAussage :=
  ⟨entryResultRegistry⟩

def DynBindingErfuellbarAussage : Prop :=
  ∀ platform start,
    ∃ args : {a : Surface.MutableLocalArgs [] none // dynTypeUse a.written},
      (typeUseForm ([], none) dynTypeUse).ErfuellbarAm platform start args

private theorem dynBindingErfuellbarAm : DynBindingErfuellbarAussage := by
  intro platform start
  have ordinary : ordinaryLocal extName := (directName_of_singleton (name := extName) rfl).1
  let argsVal : Surface.MutableLocalArgs [] none :=
    ⟨extName, ordinary, .dyn ['S'] none .bool, trivial, .bool, .trueLit, trivial⟩
  let args : {a : Surface.MutableLocalArgs [] none // dynTypeUse a.written} := ⟨argsVal, trivial⟩
  let form := typeUseForm ([], none) dynTypeUse
  let E := form.einheit platform args
  let s₀ := (I.startzustand E start).2
  let s₁ := (Befehl.wahrheitswert 0 true).nach eintritt s₀
  have step : E.system.ISchritt eintritt s₀ () [plan] s₁ :=
    ⟨.wahrheitswert 0 true, rfl, rfl, rfl⟩
  have reached : E.system.IErreichbar s₀ s₁ := .schritt eintritt () [plan] .start step
  exact ⟨args, form.erfuellbar_aus_erreichbar platform start args s₁ reached
    (form.realisiert (scalarType_am_ort dynTypeUse ([], none)) platform args s₁ rfl rfl rfl rfl)
    (by intro g guard; cases guard)⟩

def DynRegistryAussage : Prop :=
  (∀ scope spec effects closed rest, (valid : (WrittenType.dyn spec effects closed).valid scope) →
    (∀ more, rest ≠ keyword "in" :: more) →
    TypeReads scope ((WrittenType.dyn spec effects closed).printPieces.map PrintedToken.value ++ rest)
      (.dyn spec effects closed) rest) ∧
  (∀ spec effects closed, (WrittenType.dyn spec effects closed).type = closed.type) ∧
  (∀ spec effects closed, (WrittenType.dyn spec effects closed).secret = closed.secret) ∧
  (∀ target spec effects closed,
    LowLevel.layout target (.dyn spec effects closed) = LowLevel.layout target closed) ∧
  (∃ w, dynTypeUse w) ∧
  (∀ ctx, (typeUseForm ctx dynTypeUse).ParseAussage) ∧
  (∀ ctx, (typeUseForm ctx dynTypeUse).ElaboriertAussage) ∧
  (∀ ctx, (typeUseForm ctx dynTypeUse).RealisiertAussage) ∧
  (∀ ctx, (typeUseForm ctx dynTypeUse).AnnahmeAussage) ∧
  (∀ ctx, (typeUseForm ctx dynTypeUse).IdealAussage) ∧
  (∀ ctx, (typeUseForm ctx dynTypeUse).EinheitAussage) ∧
  (∀ ctx, (typeUseForm ctx dynTypeUse).ImplAussage) ∧
  (∀ ctx, (typeUseForm ctx dynTypeUse).ErhaltungsAussage) ∧
  DynBindingErfuellbarAussage

theorem dynRegistry : DynRegistryAussage := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro scope spec effects closed rest valid closedIn
    cases effects with
    | none =>
      exact WrittenType.printReads _ valid closedIn
    | some eff =>
      exact WrittenType.printReads _ valid closedIn
  · intro spec effects closed; rfl
  · intro spec effects closed; rfl
  · intro target spec effects closed; rfl
  · exact ⟨.dyn ['S'] none .bool, trivial⟩
  · exact scalarTypeParse _
  · exact scalarTypeElaboriert _
  · exact scalarTypeRealisiert _
  · exact scalarTypeAnnahme _
  · exact scalarTypeIdeal _
  · exact scalarTypeEinheit _
  · exact scalarTypeImpl _
  · exact scalarTypeErhaltung _
  · exact dynBindingErfuellbarAm

public theorem dynTypeEntry : RegistryPacketProof ``WrittenType.dyn DynRegistryAussage :=
  ⟨dynRegistry⟩

end Gabbro.Core.Ast.Semantik
