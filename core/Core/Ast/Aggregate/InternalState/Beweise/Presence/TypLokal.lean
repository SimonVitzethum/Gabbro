/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/TypLokal.lean
  Subject:   Preservation of TypLage across locally writing commands (brief step 2),
             under the explicit QuelleTypisiert premise. No definitions change.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypSchritt
public import Core.Ast.Semantik.Elaborierung

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- The read source temporary carries a value of the declared static type. This
    is the premise delivered in parallel by the expression-typing analysis. -/
def QuelleTypisiert (frame : Rahmen) (slot : Nat) (type : Ty .value) : Prop :=
  ∃ value : Wert type, frame.temp slot = some ⟨type, value⟩

theorem wertIn_vonWert (type : Ty .value) (value : Wert type) :
    ∃ v : Wert type, wertIn type ⟨type, value⟩ = some ⟨type, v⟩ := by
  refine ⟨value, ?_⟩
  simp only [wertIn, wertAls_selbst, Option.map_some]

theorem getElem?_set_self : ∀ (l : List α) (i : Nat) (a : α),
    i < l.length → (l.set i a)[i]? = some a
  | [], i, a, h => by
      simp only [List.length_nil] at h
      omega
  | _ :: xs, 0, a, h => rfl
  | x :: xs, i + 1, a, h => by
      simpa only [List.set_cons_succ, List.getElem?_cons_succ] using
        getElem?_set_self xs i a (Nat.lt_of_succ_lt_succ h)

theorem getElem?_set_ne : ∀ (l : List α) (i j : Nat) (a : α),
    j ≠ i → (l.set i a)[j]? = l[j]?
  | [], i, j, a, h => by cases j <;> rfl
  | x :: xs, i, j, a, h => by
      cases i with
      | zero =>
          cases j with
          | zero => contradiction
          | succ j =>
              simpa only [List.set_cons_zero, List.getElem?_cons_succ] using
                getElem?_set_ne xs 0 j a (by omega)
      | succ i =>
          cases j with
          | zero => rfl
          | succ j =>
              simpa only [List.set_cons_succ, List.getElem?_cons_succ] using
                getElem?_set_ne xs i j a (by omega)

theorem index_lt_length_of_getElem?_some : ∀ (l : List α) (i : Nat),
    l[i]? ≠ none → i < l.length := by
  intro l
  induction l with
  | nil =>
      intro i h
      exact False.elim (h (by cases i <;> rfl))
  | cons x xs ih =>
      intro i h
      cases i with
      | zero => exact Nat.zero_lt_succ _
      | succ i =>
          exact Nat.succ_lt_succ (ih i (by
            intro empty
            apply h
            simpa only [List.getElem?_cons_succ] using empty))

/-- Two resolved locals at the same de Bruijn index have the same type. -/
theorem Local.index_eq_type_eq : ∀ {scope : Scope} {t₁ t₂ : Ty .value}
    (a : Local scope t₁) (b : Local scope t₂), a.index = b.index → t₁ = t₂ := by
  intro scope
  induction scope with
  | nil =>
      intro t₁ t₂ a
      cases a
  | cons bd bs ih =>
      intro t₁ t₂ a b h
      cases a with
      | here =>
          cases b with
          | here => rfl
          | there b' => cases h
      | there a' =>
          cases b with
          | here => cases h
          | there b' => exact ih a' b' (Nat.succ.inj h)

/-- Prepending a typed slot extends the invariant to the extended scope. -/
theorem TypLageL.cons {scope : Scope} {lokale : List (Option Dynamisch)}
    (located : TypLageL scope lokale) (binding : Binding) (slot : Option Dynamisch)
    (typed : ∃ v : Wert binding.type, slot = some ⟨binding.type, v⟩) :
    TypLageL (binding :: scope) (slot :: lokale) := by
  intro type ref
  cases ref with
  | here =>
      left
      rcases typed with ⟨v, hv⟩
      refine ⟨v, ?_⟩
      rw [hv]
      rfl
  | there ref =>
      simpa only [Local.index, List.getElem?_cons_succ] using located ref

/-- Overwriting one slot keeps the invariant. The new slot is either typed with
    the local's type, or empty for a type with no initial value. -/
theorem TypLageL.setAtOderLeer {scope : Scope} {lokale : List (Option Dynamisch)}
    (located : TypLageL scope lokale) {T : Ty .value} (target : Local scope T)
    (slot : Option Dynamisch)
    (typed : (∃ v : Wert T, slot = some ⟨T, v⟩) ∨ (slot = none ∧ anfangswert T = none)) :
    TypLageL scope (lokale.set target.index slot) := by
  intro type ref
  by_cases same : ref.index = target.index
  · have teq : type = T := Local.index_eq_type_eq ref target same
    subst teq
    have hsome : lokale[target.index]? ≠ none := by
      rcases located target with ⟨_, h⟩ | ⟨h, _⟩
      · rw [h]; intro hn; cases hn
      · rw [h]; intro hn; cases hn
    have hlt := index_lt_length_of_getElem?_some lokale target.index hsome
    rw [same]
    rw [getElem?_set_self lokale target.index slot hlt]
    rcases typed with ⟨v, hv⟩ | ⟨hv, empty⟩
    · left
      refine ⟨v, ?_⟩
      rw [hv]
    · right
      exact ⟨by rw [hv], empty⟩
  · rw [getElem?_set_ne lokale target.index ref.index slot same]
    exact located ref

theorem TypLageL.setAt {scope : Scope} {lokale : List (Option Dynamisch)}
    (located : TypLageL scope lokale) {T : Ty .value} (target : Local scope T)
    (slot : Option Dynamisch) (typed : ∃ v : Wert T, slot = some ⟨T, v⟩) :
    TypLageL scope (lokale.set target.index slot) :=
  TypLageL.setAtOderLeer located target slot (Or.inl typed)

/-- A type-located vector with a head scope has a typed head slot and a
    type-located tail. -/
theorem TypLageL.entkopf {scope : Scope} {binding : Binding}
    {lokale : List (Option Dynamisch)} (located : TypLageL (binding :: scope) lokale) :
    ∃ slot rest, lokale = slot :: rest ∧ TypLageL scope rest := by
  have hsome : lokale[0]? ≠ none := by
    rcases located (Local.here : Local (binding :: scope) binding.type) with ⟨_, h⟩ | ⟨h, _⟩
    · rw [show Local.here.index = 0 by rfl] at h
      rw [h]; intro hn; cases hn
    · rw [show Local.here.index = 0 by rfl] at h
      rw [h]; intro hn; cases hn
  cases lokale with
  | nil =>
      exact False.elim (hsome rfl)
  | cons slot rest =>
      refine ⟨slot, rest, rfl, ?_⟩
      intro type ref
      simpa only [Local.index, List.getElem?_cons_succ] using located (.there ref)

theorem TypLage.unveraendert {scope : Scope} {frame frame' : Rahmen}
    (located : TypLage scope frame) (h : frame'.lokale = frame.lokale) :
    TypLage scope frame' := by
  intro type ref
  rw [h]
  exact located ref

theorem TypLage.binden {scope : Scope} {frame : Rahmen} (located : TypLage scope frame)
    (name : Identifier) {src : Nat} {binding : Binding} {value : Wert binding.type}
    (q : QuelleTypisiert frame src binding.type) (live : Nat → Bool) :
    TypLage (binding :: scope) ((.binden name src : Befehl).auswerten frame live) := by
  change TypLageL (binding :: scope) (frame.temp src :: frame.lokale)
  exact @TypLageL.cons scope frame.lokale located binding (frame.temp src) q

theorem TypLage.bindeWert {scope : Scope} {frame : Rahmen} (located : TypLage scope frame)
    {src : Nat} {binding : Binding} {value : Wert binding.type} (global : Bool)
    (q : QuelleTypisiert frame src binding.type) (live : Nat → Bool) :
    TypLage (binding :: scope) ((.bindeWert src binding.type global : Befehl).auswerten frame live) := by
  change TypLageL (binding :: scope)
    (((frame.temp src).bind (wertIn binding.type)) :: frame.lokale)
  rcases q with ⟨value', q'⟩
  rcases wertIn_vonWert binding.type value' with ⟨v, hv⟩
  have hslot : (frame.temp src).bind (wertIn binding.type) = some ⟨binding.type, v⟩ := by
    rw [q']
    simpa only [Option.bind_some] using hv
  exact @TypLageL.cons scope frame.lokale located binding _ ⟨v, hslot⟩

theorem TypLage.zuweisen {scope : Scope} {frame : Rahmen} (located : TypLage scope frame)
    {T : Ty .value} (target : Local scope T) {src : Nat}
    (q : QuelleTypisiert frame src T) (live : Nat → Bool) :
    TypLage scope ((.zuweisen src target.index T : Befehl).auswerten frame live) := by
  change TypLageL scope (frame.lokale.set target.index ((frame.temp src).bind (wertIn T)))
  rcases q with ⟨value, q'⟩
  rcases wertIn_vonWert T value with ⟨v, hv⟩
  have hslot : (frame.temp src).bind (wertIn T) = some ⟨T, v⟩ := by
    rw [q']
    simpa only [Option.bind_some] using hv
  rw [hslot]
  exact @TypLageL.setAt scope frame.lokale located T target (some ⟨T, v⟩) ⟨v, rfl⟩

/-- An installed nominal schema is its own typed value. -/
theorem TypLage.installSchema {scope : Scope} {frame : Rahmen} (located : TypLage scope frame)
    (binding : Binding) (schema : Dynamisch)
    (typed : ∃ v : Wert binding.type, schema = ⟨binding.type, v⟩) :
    TypLage (binding :: scope) (frame.installSchema schema) := by
  change TypLageL (binding :: scope) (some schema :: frame.lokale)
  exact @TypLageL.cons scope frame.lokale located binding (some schema) (by
    rcases typed with ⟨v, hv⟩
    exact ⟨v, by rw [hv]⟩)

theorem TypLage.definiereRecord {scope : Scope} {frame : Rahmen} (located : TypLage scope frame)
    (name : List Char) (labels : List Identifier) (types : List (Ty .value))
    (binding : Binding) (hbind : binding.type = recordSchemaType name labels types)
    (live : Nat → Bool) :
    TypLage (binding :: scope) ((.definiereRecord name labels types : Befehl).auswerten frame live) := by
  change TypLageL (binding :: scope)
    (some ⟨recordSchemaType name labels types, PUnit.unit⟩ :: frame.lokale)
  apply @TypLageL.cons scope frame.lokale located binding
  rw [hbind]
  exact ⟨PUnit.unit, rfl⟩

theorem TypLage.definiereVariante {scope : Scope} {frame : Rahmen} (located : TypLage scope frame)
    (name : List Char) (labels : List Identifier) (cases : List (Option (Ty .value)))
    (binding : Binding) (hbind : binding.type = variantSchemaType name labels cases)
    (live : Nat → Bool) :
    TypLage (binding :: scope) ((.definiereVariante name labels cases : Befehl).auswerten frame live) := by
  change TypLageL (binding :: scope)
    (some ⟨variantSchemaType name labels cases, PUnit.unit⟩ :: frame.lokale)
  apply @TypLageL.cons scope frame.lokale located binding
  rw [hbind]
  exact ⟨PUnit.unit, rfl⟩

theorem TypLage.definiereTraeger {scope : Scope} {frame : Rahmen} (located : TypLage scope frame)
    (count : Nat) (labels : List (List Char)) (layout : Ty .value) (exported : Bool)
    (binding : Binding) (hbind : binding.type = .carrierSchema count labels layout exported)
    (live : Nat → Bool) :
    TypLage (binding :: scope)
      ((.definiereTraeger count labels layout exported : Befehl).auswerten frame live) := by
  change TypLageL (binding :: scope)
    (some ⟨.carrierSchema count labels layout exported, PUnit.unit⟩ :: frame.lokale)
  apply @TypLageL.cons scope frame.lokale located binding
  rw [hbind]
  exact ⟨PUnit.unit, rfl⟩

theorem TypLage.definiereEffektgruppe {scope : Scope} {frame : Rahmen} (located : TypLage scope frame)
    (effects : List CarrierEffect)
    (binding : Binding) (hbind : binding.type = .effectGroupSchema effects)
    (live : Nat → Bool) :
    TypLage (binding :: scope) ((.definiereEffektgruppe effects : Befehl).auswerten frame live) := by
  change TypLageL (binding :: scope)
    (some ⟨.effectGroupSchema effects, PUnit.unit⟩ :: frame.lokale)
  apply @TypLageL.cons scope frame.lokale located binding
  rw [hbind]
  exact ⟨PUnit.unit, rfl⟩

theorem TypLage.forAnfang_erfolg {scope : Scope} {frame : Rahmen} (located : TypLage scope frame)
    {lower upper : Nat} {index : Ty .value} {skipEmpty : Nat} {shadowed missingHandler : Bool}
    (binding : Binding) (hbind : binding.type = index)
    (hwrite : ∃ v : Wert index,
      ((.forAnfang lower upper index skipEmpty shadowed missingHandler : Befehl).auswerten frame).lokale =
        some ⟨index, v⟩ :: frame.lokale) :
    TypLage (binding :: scope)
      ((.forAnfang lower upper index skipEmpty shadowed missingHandler : Befehl).auswerten frame) := by
  change TypLageL (binding :: scope)
    ((.forAnfang lower upper index skipEmpty shadowed missingHandler : Befehl).auswerten frame).lokale
  rcases hwrite with ⟨v, hv⟩
  rw [hv]
  apply @TypLageL.cons scope frame.lokale located binding
  rw [hbind]
  exact ⟨v, rfl⟩

theorem TypLage.forNaechster_erfolg {scope : Scope} {frame : Rahmen} (binding : Binding)
    (located : TypLage (binding :: scope) frame)
    {back : Nat} {index : Ty .value} (hbind : binding.type = index)
    (hwrite : ∃ v : Wert index,
      ((.forNaechster back index : Befehl).auswerten frame).lokale = some ⟨index, v⟩ :: frame.lokale.drop 1) :
    TypLage (binding :: scope) ((.forNaechster back index : Befehl).auswerten frame) := by
  rcases @TypLageL.entkopf scope binding frame.lokale located with
    ⟨slot, rest, hframe, restLoc⟩
  change TypLageL (binding :: scope) ((.forNaechster back index : Befehl).auswerten frame).lokale
  rcases hwrite with ⟨v, hv⟩
  rw [hv, hframe]
  change TypLageL (binding :: scope) (some ⟨index, v⟩ :: rest)
  apply TypLageL.cons restLoc binding
  rw [hbind]
  exact ⟨v, rfl⟩

theorem TypLage.waehleVariante_erfolg {scope : Scope} {frame : Rahmen} (located : TypLage scope frame)
    {source : Nat} {name : List Char} {labels : List Identifier}
    {cases : List (Option (Ty .value))} {branches : List (Nat × Bool)} {payload : Ty .value}
    (binding : Binding) (hbind : binding.type = payload)
    (hwrite : ∃ v : Wert payload,
      ((.waehleVariante source name labels cases branches : Befehl).auswerten frame).lokale =
        some ⟨payload, v⟩ :: frame.lokale) :
    TypLage (binding :: scope) ((.waehleVariante source name labels cases branches : Befehl).auswerten frame) := by
  change TypLageL (binding :: scope) ((.waehleVariante source name labels cases branches : Befehl).auswerten frame).lokale
  rcases hwrite with ⟨v, hv⟩
  rw [hv]
  apply @TypLageL.cons scope frame.lokale located binding
  rw [hbind]
  exact ⟨v, rfl⟩

/-- A field assignment always leaves a slot of the record's type: either the
    updated record value, or an empty slot for a type with no initial value. -/
theorem TypLage.setzeRecordFeld {scope : Scope} {frame : Rahmen} (located : TypLage scope frame)
    {name : List Char} {labels : List Identifier} {types : List (Ty .value)}
    (target : Local scope (recordValueType name labels types))
    {source : Nat} {index : Fin types.length} (live : Nat → Bool) :
    TypLage scope ((.setzeRecordFeld source target.index name labels types index : Befehl).auswerten frame live) := by
  let up : Option Dynamisch := do
    let old ← frame.lokale[target.index]?.join.bind (wertAls (recordValueType name labels types))
    let value ← (frame.temp source).bind (wertAls (types.get index))
    pure ⟨recordValueType name labels types, tupleSet types index value old⟩
  change TypLageL scope (frame.lokale.set target.index up)
  have htyp : (∃ v : Wert (recordValueType name labels types), up = some ⟨recordValueType name labels types, v⟩) ∨
      (up = none ∧ anfangswert (recordValueType name labels types) = none) := by
    cases h1 : frame.lokale[target.index]?.join.bind (wertAls (recordValueType name labels types)) with
    | none =>
        right
        exact ⟨by simp only [up, h1, Option.bind_eq_bind, Option.bind_none], rfl⟩
    | some old =>
        cases h2 : (frame.temp source).bind (wertAls (types.get index)) with
        | none =>
            right
            exact ⟨by simp only [up, h1, h2, Option.bind_eq_bind, Option.bind_some, Option.bind_none], rfl⟩
        | some value =>
            left
            exact ⟨tupleSet types index value old, by simp only [up, h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩
  exact @TypLageL.setAtOderLeer scope frame.lokale located (recordValueType name labels types) target up htyp

/-- The slots produced by a tuple binding carry exactly the pattern's types. -/
def namenBindings (names : List (Option Identifier)) (types : List (Ty .value)) : Scope :=
  ((names.zip types).filterMap fun (name, type) =>
    name.map fun id => ⟨id, type, false, false, false⟩).reverse

theorem bindeTupel_typisiert {scope : Scope} {lokale : List (Option Dynamisch)}
    (located : TypLageL scope lokale) (names : List (Option Identifier))
    (types : List (Ty .value)) (hlen : names.length = types.length)
    (product : Wert (tupleType types)) :
    TypLageL (namenBindings names types ++ scope)
      ((tupleLocals types product (names.map Option.isSome)).reverse ++ lokale) := by
  change TypLageL scope lokale at located
  cases names with
  | nil =>
      cases types with
      | nil =>
          change TypLageL scope lokale
          exact located
      | cons t ts => cases hlen
  | cons name names =>
      cases types with
      | nil => cases hlen
      | cons t ts =>
          have hlen' : names.length = ts.length :=
            Nat.succ.inj (by simpa only [List.length_cons] using hlen)
          cases name with
          | none =>
              have rest : TypLageL (namenBindings names ts ++ scope)
                  ((tupleLocals ts product.2 (names.map Option.isSome)).reverse ++ lokale) :=
                @bindeTupel_typisiert scope lokale located names ts hlen' product.2
              rw [show namenBindings (none :: names) (t :: ts) = namenBindings names ts by
                simp only [namenBindings, List.zip_cons_cons, List.filterMap_cons, Option.map_none]]
              rw [show (tupleLocals (t :: ts) product ((none :: names).map Option.isSome)).reverse =
                  (tupleLocals ts product.2 (names.map Option.isSome)).reverse by
                simp only [List.map_cons, Option.isSome_none, tupleLocals,
                  if_neg (show ¬ (false = true) by intro h; cases h)]]
              exact fun {type} ref => rest ref
          | some id =>
              have headTyped : TypLageL (⟨id, t, false, false, false⟩ :: scope)
                  (some ⟨t, product.1⟩ :: lokale) :=
                @TypLageL.cons scope lokale located ⟨id, t, false, false, false⟩
                  (some ⟨t, product.1⟩) ⟨product.1, rfl⟩
              have rest : TypLageL (namenBindings names ts ++ (⟨id, t, false, false, false⟩ :: scope))
                  ((tupleLocals ts product.2 (names.map Option.isSome)).reverse ++
                    (some ⟨t, product.1⟩ :: lokale)) :=
                @bindeTupel_typisiert (⟨id, t, false, false, false⟩ :: scope)
                  (some ⟨t, product.1⟩ :: lokale) headTyped names ts hlen' product.2
              rw [show namenBindings (some id :: names) (t :: ts) =
                    namenBindings names ts ++ [⟨id, t, false, false, false⟩] by
                simp only [namenBindings, List.zip_cons_cons, List.filterMap_cons,
                  Option.map_some, List.reverse_cons]]
              rw [show (tupleLocals (t :: ts) product ((some id :: names).map Option.isSome)).reverse =
                    (tupleLocals ts product.2 (names.map Option.isSome)).reverse ++ [some ⟨t, product.1⟩] by
                simp only [List.map_cons, Option.isSome_some, tupleLocals, if_true, List.reverse_cons]]
              rw [List.append_assoc]
              rw [List.append_assoc]
              rw [show ([⟨id, t, false, false, false⟩] : Scope) ++ scope =
                    ⟨id, t, false, false, false⟩ :: scope by rfl]
              rw [show ([some ⟨t, product.1⟩] : List (Option Dynamisch)) ++ lokale =
                    some ⟨t, product.1⟩ :: lokale by rfl]
              exact fun {type} ref => rest ref

theorem TypLage.bindeTupel {scope : Scope} {frame : Rahmen} (located : TypLage scope frame)
    (pattern : TuplePattern) (types : List (Ty .value))
    (hlen : pattern.names.length = types.length) {src : Nat}
    {product : Wert (tupleType types)} (q : QuelleTypisiert frame src (tupleType types))
    (live : Nat → Bool) :
    TypLage (pattern.bindings types ++ scope)
      ((.bindeTupel src types (pattern.names.map Option.isSome) : Befehl).auswerten frame live) := by
  change TypLageL (pattern.bindings types ++ scope)
    (((((frame.temp src).bind (wertAls (tupleType types))).map fun p =>
      tupleLocals types p (pattern.names.map Option.isSome)).getD []).reverse ++ frame.lokale)
  rcases q with ⟨value, q'⟩
  rw [q']
  simp only [Option.bind_some, wertAls_selbst, Option.map_some, Option.getD_some]
  change TypLageL (namenBindings pattern.names types ++ scope)
    ((tupleLocals types value (pattern.names.map Option.isSome)).reverse ++ frame.lokale)
  exact @bindeTupel_typisiert scope frame.lokale located pattern.names types hlen value

theorem TypLage.bindeRegion_erfolg {scope : Scope} {frame : Rahmen} (located : TypLage scope frame)
    {receiver : Nat} {init : RegionInitializer} (binding : Binding) (hbind : binding.type = init.type)
    (hwrite : ∃ v : Wert init.type,
      ((.bindeRegion receiver init : Befehl).auswerten frame).lokale = some ⟨init.type, v⟩ :: frame.lokale) :
    TypLage (binding :: scope) ((.bindeRegion receiver init : Befehl).auswerten frame) := by
  change TypLageL (binding :: scope) ((.bindeRegion receiver init : Befehl).auswerten frame).lokale
  rcases hwrite with ⟨v, hv⟩
  rw [hv]
  apply @TypLageL.cons scope frame.lokale located binding
  rw [hbind]
  exact ⟨v, rfl⟩

theorem stmt_letValue_ziel {result scope} (name : Identifier) (ord : name.val ≠ "mut".toList)
    {type : Ty .value} (value : Expr scope type) :
    stmt (.letValue name ord value : Stmt result scope (⟨name, type, false, false, false⟩ :: scope)) =
      ((expr 0 value).anhaengen (.einzel (.binden name 0))).mitScope scope := rfl

theorem stmt_assignVar_ziel {result scope lo hi vLo vHi}
    (ref : Local scope (.int lo hi)) (visible : ref.visible)
    (writable : ref.binding.mutable = true) (value : Expr scope (.int vLo vHi)) (fits : Fits (.int vLo vHi) (.int lo hi)) :
    stmt (.assignVar ref visible writable value fits : Stmt result scope scope) =
      ((expr 0 value).anhaengen (.einzel (.zuweisen 0 ref.index ref.binding.type))).mitScope scope := rfl

theorem stmt_letMutable_ziel {result scope} (name : Identifier) (ordinary : ordinaryLocal name)
    (written : WrittenType) (valid : written.valid scope) {type : Ty .value}
    (value : Expr scope type) (fits : Fits type written.type) :
    stmt (.letMutable name ordinary written valid value fits :
      Stmt result scope (written.binding name true false :: scope)) =
      ((expr 0 value).anhaengen (.einzel (.bindeWert 0 written.type false))).mitScope scope := rfl

theorem stmt_letMutableValue_ziel {result scope} (name : Identifier) (ordinary : ordinaryLocal name)
    {type : Ty .value} (value : Expr scope type) :
    stmt (.letMutableValue name ordinary value : Stmt result scope (⟨name, type, true, false, false⟩ :: scope)) =
      ((expr 0 value).anhaengen (.einzel (.bindeWert 0 type false))).mitScope scope := rfl

theorem stmt_letOption_ziel {result scope mutable} (name : Identifier)
    (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name) (carrier : Identifier) {count : Nat}
    (resolved : scope.carrierCount carrier = some count) (value : OptionInitializer scope count) :
    stmt (.letOption mutable name ordinary carrier resolved value :
      Stmt result scope (⟨name, indexOptionType count, mutable, false, false⟩ :: scope)) =
      ((optionCode 0 value).anhaengen (.einzel (.bindeWert 0 (indexOptionType count) false))).mitScope scope := rfl

theorem stmt_tupleBind_ziel {result scope first second tail}
    (pattern : TuplePattern) (annotation : Option WrittenType)
    (checked : pattern.valid scope annotation (first :: second :: tail))
    (value : Expr scope (tupleType (first :: second :: tail))) :
    stmt (.tupleBind pattern annotation checked value :
      Stmt result scope (pattern.bindings (first :: second :: tail) ++ scope)) =
      ((expr 0 value).anhaengen (.einzel (.bindeTupel 0
        (first :: second :: tail) (pattern.names.map Option.isSome)))).mitScope scope := rfl

theorem stmt_assignField_ziel {result scope name labels types}
    (ref : Local scope (recordValueType name labels types)) (visible : ref.visible)
    (writable : ref.binding.mutable = true) (field : Identifier) (index : Fin types.length)
    (written : RecordFieldAt labels field index.val) {source : Ty .value}
    (value : Expr scope source) (fits : Fits source (types.get index)) :
    stmt (.assignField ref visible writable field index written value fits : Stmt result scope scope) =
      ((expr 0 value).anhaengen (.einzel (.setzeRecordFeld 0 ref.index name labels types index))).mitScope scope := rfl

theorem stmt_forRange_ziel {result scope} (name : Identifier) (ordinary : ordinaryLocal name)
    {low lowHi high highLo} (lower : Expr scope (.int low lowHi)) (upper : Expr scope (.int highLo high))
    (staticBounds : lower.static ∧ upper.static) (overflow : Option Identifier)
    (body : BracedBlock result (rangeBinding name low high :: scope)) :
    let index := (rangeBinding name low high).type
    let loopScope := rangeBinding name low high :: scope
    let (shadow, writes) := BracedBlock.rangeUses name body
    let b := bracedBlock body
    let endpoints := (expr 0 lower).anhaengen (expr 1 upper)
    let setup := Fragment.einzel (.forAnfang 0 1 index (b.code.length + 4) shadow (writes && overflow.isNone))
    let branch := { Fragment.einzel (forInstruction b overflow) with
      schleifen := [(0, SchleifenGrenze.forRange lower upper)] }
    let again := Fragment.einzel (.forNaechster (b.code.length + 1) index)
    let afterSetup := (endpoints.anhaengen setup).anhaengen (branch.mitScope loopScope)
    let afterBody := afterSetup.anhaengen b
    let afterAgain := afterBody.anhaengen (again.mitScope loopScope)
    let whole := afterAgain.anhaengen ((Fragment.einzel (.blockEnde 1)).mitScope loopScope)
    stmt (.forRange name ordinary lower upper staticBounds overflow body : Stmt result scope scope) =
      whole.mitScope scope := by
  rfl

theorem stmt_variantMatch_ziel {result scope name labels payloads}
    (value : Expr scope (variantValueType name labels payloads))
    (arms : VariantArms result scope false labels payloads) :
    let m := variantArms arms
    stmt (.variantMatch value arms : Stmt result scope scope) =
      (((expr 0 value).anhaengen (.einzel (.waehleVariante 0 name labels payloads m.branches))).anhaengen m.body).mitScope scope := rfl

theorem stmt_letRegion_ziel {result scope} (name : Identifier) (ord : name.val ≠ "mut".toList)
    (region : Local scope .ownedRegion) (visible : region.nameVisible)
    (receiverOrdinary : ordinaryLocal region.binding.name) (init : RegionInitializer) :
    stmt (.letRegion name ord region visible receiverOrdinary init :
      Stmt result scope (⟨name, init.type, false, false, false⟩ :: scope)) =
      (Fragment.einzel (.bindeRegion region.index init)).mitScope scope := rfl

theorem decl_record_ziel {before} (exported : Bool) (name : Identifier) (fields : List RecordMember)
    (valid : ∀ member ∈ fields, member.written.valid before)
    (distinct : ((recordLabels fields).map Subtype.val).Nodup) :
    decl (.record exported name fields valid distinct : Decl before (recordBinding name fields :: before)) =
      (Fragment.einzel (.definiereRecord name.val (recordLabels fields) (recordTypes fields))).mitScope before := rfl

theorem decl_tagged_ziel {before} (exported : Bool) (name : Identifier) (first : VariantMember)
    (tail : List VariantMember) (valid : ∀ member ∈ first :: tail, member.valid before)
    (distinct : ((variantLabels (first :: tail)).map Subtype.val).Nodup) :
    decl (.tagged exported name first tail valid distinct : Decl before (variantBinding name (first :: tail) :: before)) =
      (Fragment.einzel (.definiereVariante name.val (variantLabels (first :: tail)) (variantPayloads (first :: tail)))).mitScope before := rfl

theorem decl_table_ziel {before} (item : TableDeclaration before) :
    decl (.table item : Decl before (item.binding :: before)) = (Fragment.einzel (tableInstruction item)).mitScope before := rfl

theorem decl_effectGroup_ziel {before} (item : EffectGroupDeclaration before) :
    decl (.effectGroup item : Decl before (item.binding :: before)) =
      (Fragment.einzel (.definiereEffektgruppe item.resolved)).mitScope before := rfl

end Gabbro.Core.Ast.InternalState
