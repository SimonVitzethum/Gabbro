module

public import Core.Ast.Inventory.Entries.WrittenTypeStatements
public import Core.Ast.Semantik.Formbeweise
public import Core.Ast.ProgramSurface

namespace Gabbro.Core.Ast.Semantik

open Maschine Annahme Katalog Waechter
open Gabbro.Core.Text

private theorem boolTypeDerivation :
    ∀ scope rest, TypeReads scope (WrittenType.bool.printPieces.map PrintedToken.value ++ rest) .bool rest := by
  intro scope rest
  simpa only [WrittenType.printPieces, List.map_cons, List.map_nil, List.singleton_append,
    (show printBoolType.value = keyword "bool" from rfl)] using
    (TypeReads.bool (scope := scope) (rest := rest))

private theorem integerTypeDerivation :
    ∀ scope signed width interval rest, (WrittenType.integer signed width interval).valid scope →
      (∀ more, rest ≠ keyword "in" :: more) →
      TypeReads scope ((WrittenType.integer signed width interval).printPieces.map PrintedToken.value ++ rest)
        (.integer signed width interval) rest := by
  intro scope signed width interval rest valid closed
  exact WrittenType.printReads (.integer signed width interval) valid closed

private theorem scalarType_am_ort (belongs : WrittenType → Prop)
    (ctx : Scope × Option (Ty .value)) : (typeUseForm ctx belongs).RegelAmOrt := by
  intro args
  change (((expr 0 args.val.value).code ++
      [Befehl.bindeWert 0 args.val.written.type false])[(expr 0 args.val.value).code.length]? =
    some (.bindeWert 0 args.val.written.type false))
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

private theorem scalarType_keine_invarianten (belongs : WrittenType → Prop)
    (ctx : Scope × Option (Ty .value))
    (args : {a : Surface.MutableLocalArgs ctx.1 ctx.2 // belongs a.written}) :
    ((typeUseForm ctx belongs).fragment args).klauseln.invariant = [] := by
  exact stmt_keine_invarianten (((Surface.mutableLocal ctx.1 ctx.2).tree args.val).2)

private theorem scalarTypeParse (belongs : WrittenType → Prop) :
    ∀ ctx, (typeUseForm ctx belongs).ParseAussage := by
  intro ctx args text pieces lexed production
  exact (Surface.mutableLocal_entry ctx.1 ctx.2).parse lexed production

private theorem scalarTypeElaboriert (belongs : WrittenType → Prop) :
    ∀ ctx, (typeUseForm ctx belongs).ElaboriertAussage := by
  intro ctx platform args
  rfl

private theorem scalarTypeRealisiert (belongs : WrittenType → Prop) :
    ∀ ctx, (typeUseForm ctx belongs).RealisiertAussage := by
  intro ctx platform args s running active live atPc
  exact (typeUseForm ctx belongs).realisiert (scalarType_am_ort belongs ctx) platform args
    s running active live atPc

private theorem scalarTypeAnnahme (belongs : WrittenType → Prop) :
    ∀ ctx, (typeUseForm ctx belongs).AnnahmeAussage := by
  intro ctx
  exact Quellform.annahme (typeUseForm ctx belongs)

private theorem scalarTypeIdeal (belongs : WrittenType → Prop) :
    ∀ ctx, (typeUseForm ctx belongs).IdealAussage := by
  intro ctx
  refine ⟨scalarType_am_ort belongs ctx, ?_⟩
  intro args
  refine ⟨Befehl.bestimmt _, ?_⟩
  intro c s w plans u
  rfl

private theorem scalarTypeEinheit (belongs : WrittenType → Prop) :
    ∀ ctx, (typeUseForm ctx belongs).EinheitAussage := by
  intro ctx platform args
  exact ⟨rfl, ((typeUseForm ctx belongs).befehl args).kommutation⟩

private theorem scalarTypeImpl (belongs : WrittenType → Prop) :
    ∀ ctx, (typeUseForm ctx belongs).ImplAussage := by
  intro ctx args c s w plans u
  rfl

private theorem scalarTypeErhaltung (belongs : WrittenType → Prop) :
    ∀ ctx, (typeUseForm ctx belongs).ErhaltungsAussage := by
  intro ctx
  exact Quellform.erhaltung (typeUseForm ctx belongs)
    (fun args => scalarType_keine_invarianten belongs ctx args)

private theorem scalarTypeUseAussage : LocalTypeUseAussage :=
  ⟨⟨.bool, trivial⟩, scalarTypeParse anyTypeUse, scalarTypeElaboriert anyTypeUse,
    scalarTypeRealisiert anyTypeUse, scalarTypeAnnahme anyTypeUse, scalarTypeIdeal anyTypeUse,
    scalarTypeEinheit anyTypeUse, scalarTypeImpl anyTypeUse, scalarTypeErhaltung anyTypeUse⟩

private def scalarName : Identifier :=
  ⟨['x'], ⟨'x', [], rfl,
    Or.inl (Or.inl ⟨by change 97 ≤ 120; omega, by change 120 ≤ 122; omega⟩),
    by intro a m; cases m⟩⟩

private theorem integerValidNone (signed : Bool) : (WrittenType.integer signed 1 none).valid [] := by
  cases signed <;>
    simp only [WrittenType.valid, WrittenType.storage, Option.getD, pow_zero, pow_one,
      Nat.reduceSub, Int.reduceSub, reduceCtorEq, ite_true, ite_false, Prod.fst, Prod.snd] <;> omega

private theorem integerValidSome (signed : Bool) :
    (WrittenType.integer signed 1 (some (0, 0))).valid [] := by
  cases signed <;>
    simp only [WrittenType.valid, WrittenType.storage, Option.getD, pow_zero, pow_one,
      Nat.reduceSub, Int.reduceSub, reduceCtorEq, ite_true, ite_false, Prod.fst, Prod.snd] <;> omega

private theorem integerFitsNone (signed : Bool) :
    Fits (.int 0 0) (WrittenType.integer signed 1 none).type := by
  cases signed <;>
    simp only [Fits, WrittenType.type, WrittenType.storage, Option.getD, pow_zero, pow_one,
      Nat.reduceSub, Int.reduceSub, reduceCtorEq, ite_true, ite_false, Prod.fst, Prod.snd] <;> omega

private theorem integerFitsSome (signed : Bool) :
    Fits (.int 0 0) (WrittenType.integer signed 1 (some (0, 0))).type := by
  cases signed <;>
    simp only [Fits, WrittenType.type, WrittenType.storage, Option.getD, pow_zero, pow_one,
      Nat.reduceSub, Int.reduceSub, reduceCtorEq, ite_true, ite_false, Prod.fst, Prod.snd] <;> omega

private theorem boolTypeErfuellbarAm : BoolTypeErfuellbarAussage := by
  intro platform start
  have ordinary : ordinaryLocal scalarName := (directName_of_singleton (name := scalarName) rfl).1
  let argsVal : Surface.MutableLocalArgs [] none :=
    ⟨scalarName, ordinary, .bool, trivial, .bool, .trueLit, trivial⟩
  let args : {a : Surface.MutableLocalArgs [] none // boolTypeUse a.written} := ⟨argsVal, trivial⟩
  let form := typeUseForm ([], none) boolTypeUse
  let E := form.einheit platform args
  let s₀ := (I.startzustand E start).2
  let s₁ := (Befehl.wahrheitswert 0 true).nach eintritt s₀
  have step : E.system.ISchritt eintritt s₀ () [plan] s₁ :=
    ⟨.wahrheitswert 0 true, rfl, rfl, rfl⟩
  have reached : E.system.IErreichbar s₀ s₁ := .schritt eintritt () [plan] .start step
  exact ⟨args, form.erfuellbar_aus_erreichbar platform start args s₁ reached
    (form.realisiert (scalarType_am_ort boolTypeUse ([], none)) platform args s₁ rfl rfl rfl rfl)
    (by intro g guard; cases guard)⟩

private theorem integerErfuellbar (platform : Plattform) (start : AussenStart) (signed : Bool)
    (bounded : Bool) :
    ∃ (width : Nat) (interval : Option (Int × Int))
      (args : {a : Surface.MutableLocalArgs [] none // integerTypeUse a.written}),
      interval.isSome = bounded ∧ args.val.written = .integer signed width interval ∧
      (typeUseForm ([], none) integerTypeUse).ErfuellbarAm platform start args := by
  have ordinary : ordinaryLocal scalarName := (directName_of_singleton (name := scalarName) rfl).1
  cases bounded with
  | false =>
      let interval : Option (Int × Int) := none
      let argsVal : Surface.MutableLocalArgs [] none :=
        ⟨scalarName, ordinary, .integer signed 1 interval, integerValidNone signed,
          .int 0 0, .lit 0, integerFitsNone signed⟩
      let args : {a : Surface.MutableLocalArgs [] none // integerTypeUse a.written} := ⟨argsVal, trivial⟩
      let form := typeUseForm ([], none) integerTypeUse
      let E := form.einheit platform args
      let s₀ := (I.startzustand E start).2
      let s₁ := (Befehl.literal 0 0).nach eintritt s₀
      have step : E.system.ISchritt eintritt s₀ () [plan] s₁ := ⟨.literal 0 0, rfl, rfl, rfl⟩
      have reached : E.system.IErreichbar s₀ s₁ := .schritt eintritt () [plan] .start step
      exact ⟨1, interval, args, rfl, rfl,
        form.erfuellbar_aus_erreichbar platform start args s₁ reached
          (form.realisiert (scalarType_am_ort integerTypeUse ([], none)) platform args s₁ rfl rfl rfl rfl)
          (by intro g guard; cases guard)⟩
  | true =>
      let interval : Option (Int × Int) := some (0, 0)
      let argsVal : Surface.MutableLocalArgs [] none :=
        ⟨scalarName, ordinary, .integer signed 1 interval, integerValidSome signed,
          .int 0 0, .lit 0, integerFitsSome signed⟩
      let args : {a : Surface.MutableLocalArgs [] none // integerTypeUse a.written} := ⟨argsVal, trivial⟩
      let form := typeUseForm ([], none) integerTypeUse
      let E := form.einheit platform args
      let s₀ := (I.startzustand E start).2
      let s₁ := (Befehl.literal 0 0).nach eintritt s₀
      have step : E.system.ISchritt eintritt s₀ () [plan] s₁ := ⟨.literal 0 0, rfl, rfl, rfl⟩
      have reached : E.system.IErreichbar s₀ s₁ := .schritt eintritt () [plan] .start step
      exact ⟨1, interval, args, rfl, rfl,
        form.erfuellbar_aus_erreichbar platform start args s₁ reached
          (form.realisiert (scalarType_am_ort integerTypeUse ([], none)) platform args s₁ rfl rfl rfl rfl)
          (by intro g guard; cases guard)⟩

private theorem integerTypeErfuellbarAm : IntegerTypeErfuellbarAussage := by
  intro platform start signed bounded
  exact integerErfuellbar platform start signed bounded

private theorem boolTypeRegistry : BoolTypeRegistryAussage :=
  ⟨boolTypeDerivation, scalarTypeUseAussage, boolTypeErfuellbarAm⟩

private theorem integerTypeRegistry : IntegerTypeRegistryAussage :=
  ⟨integerTypeDerivation, scalarTypeUseAussage, integerTypeErfuellbarAm⟩

public theorem boolTypeEntry : RegistryPacketProof ``WrittenType.bool BoolTypeRegistryAussage :=
  ⟨boolTypeRegistry⟩

public theorem integerTypeEntry : RegistryPacketProof ``WrittenType.integer IntegerTypeRegistryAussage :=
  ⟨integerTypeRegistry⟩

@[expose] public section

def classifiedTypeUse : WrittenType → Prop
  | .classified .. => True
  | _ => False

def QuellTypEtikettAussage : Prop :=
  (∀ scope secret base rest, base.valid scope →
    TypeReads scope ((WrittenType.classified secret base).printPieces.map PrintedToken.value ++ rest)
      (.classified secret base) rest) ∧
  (∀ secret base, (WrittenType.classified secret base).type = base.type) ∧
  (∀ scope (parameter : Parameter scope),
    parameter.binding.secret = parameter.written.secret) ∧
  (∀ scope (parameters : List (Parameter scope)),
    (functionScope scope parameters).map Binding.secret =
      (parameters.map (fun p => p.written.secret)).reverse ++ scope.map Binding.secret) ∧
  (∀ scope result (args : Surface.MutableLocalArgs scope result),
    let p := fragment (.statement scope result) ((Surface.mutableLocal scope result).tree args)
    p.quellBeschriftung.lokal p.code.length 0 = quellEtikett args.written.secret) ∧
  (∀ (p : Fragment) platform c frame, p.hatGeheimeLokale = true →
    ((p.einheit platform).fluss.lokal c).lesen frame ⟨0, Nat.zero_lt_one⟩ =
      p.rahmenSicht p.quellBeschriftung frame ∧
    (p.code.any Befehl.istFreigabe = false →
      p.rahmenSicht p.quellBeschriftung frame = frame.sicht p.quellBeschriftung))

theorem quellTypEtikettAussage_beweis : QuellTypEtikettAussage := by
  refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro scope secret base rest valid
    have read := WrittenType.printReads base valid (rest := closeParen :: rest)
      (by intro _ same; cases same)
    simpa only [WrittenType.printPieces, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append,
      (show printTypeAttribute.value = .punctuation ['@'] from rfl),
      (show printOpen.value = openParen from rfl), (show printClose.value = closeParen from rfl)] using
      (TypeReads.classified secret read)
  · intro scope parameters
    simp only [functionScope, List.map_append, List.map_reverse, List.map_map]
    rfl
  · intro scope result args
    simp only [Fragment.quellBeschriftung, Fragment.lokalePegelBei, if_pos rfl, if_true, fragment,
      Fragment.mitGrenzen, Surface.mutableLocal, WrittenType.binding, List.map_cons,
      List.getElem?_cons_zero, Option.getD_some]
  · intro p platform c frame high
    refine ⟨?_, Fragment.rahmenSicht_ohneFreigabe p p.quellBeschriftung frame⟩
    simp only [Fragment.einheit, Fragment.flussdaten, high, if_true]

def QuellTypEtikettErfuellbarAussage : Prop :=
  ∀ platform start secret,
    ∃ args : {a : Surface.MutableLocalArgs [] none // classifiedTypeUse a.written},
      args.val.written = .classified secret .bool ∧
      (typeUseForm ([], none) classifiedTypeUse).ErfuellbarAm platform start args ∧
      (secret = true → ∃ left right : Rahmen,
        let p := (typeUseForm ([], none) classifiedTypeUse).fragment args
        left.pc = p.code.length ∧ right.pc = p.code.length ∧ left.lokale ≠ right.lokale ∧
          left.sicht p.quellBeschriftung = right.sicht p.quellBeschriftung)

theorem quellTypEtikett_erfuellbar : QuellTypEtikettErfuellbarAussage := by
  intro platform start secret
  have ordinary : ordinaryLocal scalarName := (directName_of_singleton (name := scalarName) rfl).1
  let argsVal : Surface.MutableLocalArgs [] none :=
    ⟨scalarName, ordinary, .classified secret .bool, trivial, .bool, .trueLit, trivial⟩
  let args : {a : Surface.MutableLocalArgs [] none // classifiedTypeUse a.written} := ⟨argsVal, trivial⟩
  let form := typeUseForm ([], none) classifiedTypeUse
  let E := form.einheit platform args
  let s₀ := (I.startzustand E start).2
  let s₁ := (Befehl.wahrheitswert 0 true).nach eintritt s₀
  have step : E.system.ISchritt eintritt s₀ () [plan] s₁ :=
    ⟨.wahrheitswert 0 true, rfl, rfl, rfl⟩
  have reached : E.system.IErreichbar s₀ s₁ := .schritt eintritt () [plan] .start step
  refine ⟨args, rfl, form.erfuellbar_aus_erreichbar platform start args s₁ reached
    (form.realisiert (scalarType_am_ort classifiedTypeUse ([], none)) platform args s₁ rfl rfl rfl rfl)
    (by intro g guard; cases guard), ?_⟩
  rintro rfl
  let p := form.fragment args
  let left : Rahmen := { Rahmen.start [] with pc := p.code.length, lokale := [some ⟨.bool, false⟩] }
  let right : Rahmen := { left with lokale := [some ⟨.bool, true⟩] }
  refine ⟨left, right, rfl, rfl, ?_⟩
  constructor
  · intro same
    cases same
  · rfl

def ClassifiedTypeRegistryAussage : Prop :=
  QuellTypEtikettAussage ∧
  (∀ ctx, (typeUseForm ctx classifiedTypeUse).ParseAussage) ∧
  (∀ ctx, (typeUseForm ctx classifiedTypeUse).ElaboriertAussage) ∧
  (∀ ctx, (typeUseForm ctx classifiedTypeUse).RealisiertAussage) ∧
  (∀ ctx, (typeUseForm ctx classifiedTypeUse).AnnahmeAussage) ∧
  (∀ ctx, (typeUseForm ctx classifiedTypeUse).IdealAussage) ∧
  (∀ ctx, (typeUseForm ctx classifiedTypeUse).EinheitAussage) ∧
  (∀ ctx, (typeUseForm ctx classifiedTypeUse).ImplAussage) ∧
  (∀ ctx, (typeUseForm ctx classifiedTypeUse).ErhaltungsAussage) ∧
  QuellTypEtikettErfuellbarAussage

theorem classifiedTypeEntry : RegistryPacketProof ``WrittenType.classified ClassifiedTypeRegistryAussage :=
  ⟨⟨quellTypEtikettAussage_beweis, scalarTypeParse _, scalarTypeElaboriert _, scalarTypeRealisiert _,
    scalarTypeAnnahme _, scalarTypeIdeal _, scalarTypeEinheit _, scalarTypeImpl _,
    scalarTypeErhaltung _, quellTypEtikett_erfuellbar⟩⟩

end

end Gabbro.Core.Ast.Semantik
