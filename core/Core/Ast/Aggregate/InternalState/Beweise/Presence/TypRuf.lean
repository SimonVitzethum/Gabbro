/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/TypRuf.lean
  Subject:   Preserve cases of the running type-location invariant at call entry,
             return and local-free jump targets. No definition, model statement or
             pinned statement changes: every new duty is stated in a fresh `…Aussage`
             and proved here.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypSchritt
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Aufruf
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.FunktionsEintritt
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- A local of an append lies in the left part at the same index, or in the right
    part shifted by the length of the left part. -/
theorem Local.append_index {A B : Scope} {t : Ty .value} (ref : Local (A ++ B) t) :
    (∃ ra : Local A t, ra.index = ref.index) ∨
    (∃ rb : Local B t, ref.index = A.length + rb.index) := by
  induction A with
  | nil =>
      right
      exact ⟨ref, by simp only [List.length_nil, Nat.zero_add]⟩
  | cons b rest ih =>
      cases ref with
      | here =>
          left
          exact ⟨Local.here, rfl⟩
      | there refTail =>
          rcases ih refTail with ⟨ra, eqla⟩ | ⟨rb, eqlb⟩
          · left
            refine ⟨Local.there ra, ?_⟩
            simp only [Local.index, List.length_cons]
            omega
          · right
            refine ⟨rb, ?_⟩
            simp only [Local.index, List.length_cons]
            omega

/-- The length bound follows from either disjunct of a located slot. -/
theorem TypLageL.index_lt {scope : Scope} {lokale : List (Option Dynamisch)}
    (located : TypLageL scope lokale) {t : Ty .value} (ref : Local scope t) :
    ref.index < lokale.length := by
  rcases located ref with ⟨w, hw⟩ | ⟨hw, _⟩
  · exact (List.getElem?_eq_some_iff.mp hw).1
  · exact (List.getElem?_eq_some_iff.mp hw).1

/-- Appending one typed binding and one typed value to a type-located vector keeps
    the vector type-located, provided their lengths already agree. -/
theorem TypLageL.appendSingleton {A : Scope} {la : List (Option Dynamisch)}
    {b : Binding} {v : Option Dynamisch}
    (hlen : la.length = A.length) (located : TypLageL A la)
    (head : ∃ w : Wert b.type, v = some ⟨b.type, w⟩)
    {t : Ty .value} (ref : Local (A ++ [b]) t) :
    (∃ w : Wert t, (la ++ [v])[ref.index]? = some (some ⟨t, w⟩)) ∨
      ((la ++ [v])[ref.index]? = some none ∧ anfangswert t = none) := by
  rcases Local.append_index (A := A) (B := [b]) ref with ⟨ra, eqla⟩ | ⟨rb, eqlb⟩
  · rw [← eqla]
    have bound : ra.index < la.length := TypLageL.index_lt located ra
    rw [List.getElem?_append_left bound]
    exact located ra
  · cases rb with
    | here =>
        simp only [Local.index, Nat.add_zero] at eqlb
        rw [eqlb]
        have bound : la.length ≤ A.length := by omega
        rw [List.getElem?_append_right bound]
        have sub : A.length - la.length = 0 := by omega
        rw [sub]
        simp only [List.getElem?_cons_zero]
        rcases head with ⟨w, hw⟩
        subst v
        exact Or.inl ⟨w, rfl⟩
    | there empty => cases empty

/-- The parameter bindings of a declaration, newest first after reversal. -/
def paramScope {before : Scope} (params : List (Parameter before)) : Scope :=
  params.map Parameter.binding

/-- The declared types of a parameter list, in declaration order. -/
def paramTypes {before : Scope} (params : List (Parameter before)) : List (Ty .value) :=
  params.map fun p => p.written.type

/-- A dynamically typed value produced by `wertIn` carries exactly the requested type. -/
theorem wertIn_type {t : Ty .value} (d v : Dynamisch) (h : wertIn t d = some v) : v.1 = t := by
  unfold wertIn at h
  cases hw : wertAls t d with
  | none => simp only [hw, Option.map_none, reduceCtorEq] at h
  | some w =>
      simp only [hw, Option.map_some, Option.some.injEq] at h
      cases h
      rfl

/-- Converted call arguments are type-located against the reversed parameter bindings. -/
theorem rufArgumente_ty {before : Scope} (frame : Rahmen) (slot : Nat)
    (sources : List (Ty .value)) (params : List (Parameter before))
    (args : List (Option Dynamisch))
    (h : frame.rufArgumente slot sources (paramTypes params) = some args) :
    TypLageL (paramScope params).reverse args.reverse := by
  induction params generalizing slot sources args with
  | nil =>
      intro t ref
      cases ref
  | cons p ps ih =>
      simp only [paramScope, paramTypes, List.map_cons] at h ⊢
      cases sources with
      | nil =>
          simp only [Rahmen.rufArgumente] at h
          cases h
      | cons source sourcesTail =>
          simp only [Rahmen.rufArgumente] at h
          cases compatible : tyFits source p.written.type with
          | false =>
              simp only [compatible, Bool.not_false, if_true, reduceCtorEq] at h
          | true =>
              simp only [compatible, Bool.not_true, Bool.false_eq_true, if_false, paramTypes] at h
              cases htemp : (frame.temp slot).bind (wertIn p.written.type) with
              | none =>
                  rw [htemp] at h
                  change none = some args at h
                  cases h
              | some v =>
                  cases hrest : frame.rufArgumente (slot + 1) sourcesTail
                      (List.map (fun p => p.written.type) ps) with
                  | none =>
                      rw [htemp, hrest] at h
                      change none = some args at h
                      cases h
                  | some argsTail =>
                      rw [htemp, hrest] at h
                      change some (some v :: argsTail) = some args at h
                      cases h
                      have fromTemp : ∃ d, frame.temp slot = some d ∧
                          wertIn p.written.type d = some v := by
                        cases hts : frame.temp slot with
                        | none => simp only [hts, Option.bind_none, reduceCtorEq] at htemp
                        | some d =>
                            simp only [hts, Option.bind_some, Option.some.injEq] at htemp
                            exact ⟨d, rfl, htemp⟩
                      obtain ⟨d, _, hd⟩ := fromTemp
                      have hvty : v.1 = p.written.type := wertIn_type d v hd
                      rcases v with ⟨vt, vv⟩
                      dsimp only at hvty
                      subst vt
                      have hrest' : frame.rufArgumente (slot + 1) sourcesTail
                          (paramTypes ps) = some argsTail := by
                        simpa only [paramTypes] using hrest
                      have tailLen : argsTail.length = (paramScope ps).length := by
                        rw [rufArgumente_laenge frame (slot + 1) sourcesTail (paramTypes ps)
                          argsTail hrest']
                        simp only [paramTypes, paramScope, List.length_map]
                      simp only [List.reverse_cons, Parameter.binding, WrittenType.binding,
                        paramScope]
                      intro u ref
                      exact TypLageL.appendSingleton
                        (A := (paramScope ps).reverse) (la := argsTail.reverse)
                        (b := p.binding) (v := some ⟨p.written.type, vv⟩)
                        (by simpa only [List.length_reverse] using tailLen)
                        (by
                          intro w ra
                          exact ih (slot + 1) sourcesTail argsTail hrest' ra)
                        (by exact ⟨vv, rfl⟩) (t := u) ref

/-- The constant locals at a function entry come from the caller's globals, in
    declaration order. -/
theorem TypLageL_globale {before : Scope} (r : Rahmen) (callee : Funktion)
    (globals : ∀ {t : Ty .value} (ref : Local before t),
      ∃ w : Wert t,
        r.globale[(r.globale.length - callee.konstanten) + ref.index]? = some (some ⟨t, w⟩)) :
    TypLageL before (r.globale.drop (r.globale.length - callee.konstanten)) := by
  intro t ref
  rcases globals ref with ⟨w, hw⟩
  exact Or.inl ⟨w, by rw [List.getElem?_drop]; exact hw⟩

/-- A successful call leaves the argument locals and the declaration constants in
    the frame. -/
theorem ruf_lokale (r : Rahmen) (name : Identifier) (sources : List (Ty .value))
    (bind : Option (Ty .value)) (callee : Funktion) (args : List (Option Dynamisch))
    (hfinde : Funktion.finde r.funktionen name = some callee)
    (hargs : r.rufArgumente 0 sources callee.parameter = some args)
    (ok : (r.ruf name sources bind).stopp = none) :
    (r.ruf name sources bind).lokale =
      args.reverse ++ r.globale.drop (r.globale.length - callee.konstanten) := by
  unfold Rahmen.ruf at ok ⊢
  cases hc : Funktion.finde r.funktionen name with
  | none => simp only [hc, Id.run, Rahmen.halt, reduceCtorEq] at ok
  | some found =>
      simp only [hc, Id.run] at ok ⊢
      cases ha : r.rufArgumente 0 sources found.parameter with
      | none => simp only [ha, Rahmen.halt, reduceCtorEq] at ok
      | some actual =>
          simp only [ha] at ok ⊢
          have cc : found = callee := Option.some.inj (hc.symm.trans hfinde)
          subst found
          have aa : actual = args := Option.some.inj (ha.symm.trans hargs)
          subst actual
          cases hbind : bind with
          | none =>
              simp only [hbind, Id.run] at ok ⊢
              split at ok
              · simp only [Rahmen.halt, reduceCtorEq] at ok
              · rename_i hcond
                simp only [hcond] at ok ⊢
                rfl
          | some target =>
              simp only [hbind, Id.run] at ok ⊢
              cases hres : callee.result with
              | none => simp only [hres, Rahmen.halt, reduceCtorEq] at ok
              | some sourceTy =>
                  simp only [hres] at ok ⊢
                  split at ok
                  · simp only [Rahmen.halt, reduceCtorEq] at ok
                  · rename_i hcond1
                    simp only [hcond1] at ok ⊢
                    split at ok
                    · simp only [Rahmen.halt, reduceCtorEq] at ok
                    · rename_i hcond2
                      simp only [hcond2] at ok ⊢
                      rfl

/-- Duty (a): after a successful `rufe` the new frame is type-located in the
    declared function scope. The declaration constants are an explicit premise
    over the caller's global store. -/
def TypLageRufEintrittAussage : Prop :=
  ∀ (before : Scope) (parameters : List (Parameter before)) (callee : Funktion)
    (r : Rahmen) (name : Identifier) (sources : List (Ty .value))
    (bind : Option (Ty .value)) (args : List (Option Dynamisch))
    (hfinde : Funktion.finde r.funktionen name = some callee)
    (hparams : callee.parameter = paramTypes parameters)
    (hargs : r.rufArgumente 0 sources callee.parameter = some args)
    (hglobal : callee.konstanten ≤ r.globale.length ∧
      ∀ {t : Ty .value} (ref : Local before t),
        ∃ w : Wert t,
          r.globale[(r.globale.length - callee.konstanten) + ref.index]? =
            some (some ⟨t, w⟩))
    (ok : (r.ruf name sources bind).stopp = none),
    TypLage (functionScope before parameters) (r.ruf name sources bind)

theorem typLageRufEintritt : TypLageRufEintrittAussage := by
  intro before parameters callee r name sources bind args hfinde hparams hargs hglobal ok
  have hargs' : r.rufArgumente 0 sources (paramTypes parameters) = some args := by
    rw [← hparams]
    exact hargs
  have argLocated : TypLageL (paramScope parameters).reverse args.reverse :=
    rufArgumente_ty r 0 sources parameters args hargs'
  have constLocated : TypLageL before
      (r.globale.drop (r.globale.length - callee.konstanten)) :=
    TypLageL_globale r callee hglobal.2
  have joined : TypLageL ((paramScope parameters).reverse ++ before)
      (args.reverse ++ r.globale.drop (r.globale.length - callee.konstanten)) := by
    intro t ref
    have argsLen : args.length = (paramScope parameters).length := by
      rw [rufArgumente_laenge r 0 sources (paramTypes parameters) args hargs']
      simp only [paramTypes, paramScope, List.length_map]
    rcases Local.append_index (A := (paramScope parameters).reverse) (B := before) ref with
      ⟨ra, eqla⟩ | ⟨rb, eqlb⟩
    · rw [← eqla]
      have bound : ra.index < args.reverse.length := TypLageL.index_lt argLocated ra
      rw [List.getElem?_append_left bound]
      exact argLocated ra
    · rw [eqlb]
      have argsRevLen : args.reverse.length = (paramScope parameters).reverse.length := by
        rw [List.length_reverse, argsLen, List.length_reverse]
      have bound : args.reverse.length ≤ (paramScope parameters).reverse.length + rb.index := by
        rw [argsRevLen]
        omega
      rw [List.getElem?_append_right bound]
      have sub : (paramScope parameters).reverse.length + rb.index - args.reverse.length =
          rb.index := by
        rw [argsRevLen]
        omega
      rw [sub]
      exact constLocated rb
  change TypLageL (functionScope before parameters) (r.ruf name sources bind).lokale
  rw [ruf_lokale r name sources bind callee args hfinde hargs ok]
  change TypLageL ((paramScope parameters).reverse ++ before) _
  exact joined

/-- Duty (b): a return into a saved continuation is type-located at the resume
    position when the continuation's locals were type-located at the call site. -/
def TypLageRueckkehrAussage : Prop :=
  ∀ (p : Fragment) (r : Rahmen) (k : Fortsetzung) (stack : List Fortsetzung)
    (callScope resumeScope : Scope) (result : Option Dynamisch)
    (hstack : r.fortsetzungen = k :: stack)
    (hcall : p.quellScopeAt (k.pc - 1) = some callScope)
    (hlocals : TypLageL callScope k.lokale)
    (hresume : p.quellScopeAt k.pc = some resumeScope)
    (hform : match k.eingang with
      | none => resumeScope = callScope
      | some target =>
          ∃ binding : Binding, binding.type = target ∧ resumeScope = binding :: callScope)
    (htyped : match k.eingang with
      | none => True
      | some target => ∃ w : Wert target, result.bind (wertIn target) = some ⟨target, w⟩),
    TypLage resumeScope (r.rueckkehr result)

theorem typLageRueckkehr : TypLageRueckkehrAussage := by
  intro p r k stack callScope resumeScope result hstack hcall hlocals hresume hform htyped
  unfold Rahmen.rueckkehr
  rw [hstack]
  change TypLageL resumeScope
    (match k.eingang with
      | none => k.lokale
      | some target => result.bind (wertIn target) :: k.lokale)
  cases hk : k.eingang with
  | none =>
      simp only [hk] at hform htyped ⊢
      rw [hform]
      exact hlocals
  | some target =>
      simp only [hk] at hform htyped ⊢
      obtain ⟨binding, hbtype, hbscope⟩ := hform
      obtain ⟨w, hw⟩ := htyped
      rw [hbscope]
      intro t ref
      cases ref with
      | here =>
          refine Or.inl ⟨hbtype.symm ▸ w, ?_⟩
          rw [hw]
          cases hbtype
          rfl
      | there refTail =>
          have found := hlocals refTail
          simpa only [Local.index, List.getElem?_cons_succ] using found

/-- Passing a loop test changes the program counter and counters, never the locals. -/
theorem pass_lokale (r : Rahmen) (takePass : Bool) (exit : Nat)
    (handler : Option Identifier) :
    (r.pass takePass exit handler).lokale = r.lokale := by
  unfold Rahmen.pass
  split
  · rfl
  · cases hz : r.zaehler r.pc with
    | none => simp only [hz, Rahmen.halt]
    | some z =>
      cases z with
      | zero => simp only [hz, Rahmen.halt]
      | succ z => simp only [hz]

/-- The jump forms whose transfer leaves the locals untouched. -/
def IstLokalfreierSprung : Befehl → Bool
  | .springe .. | .springeWenn .. | .zurueckSprung .. | .whileTest .. | .forTest .. => true
  | _ => false

theorem sprung_lokale (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (h : IstLokalfreierSprung b = true) : (b.auswerten r live).lokale = r.lokale := by
  cases b with
  | springe distance => rfl
  | springeWenn src when distance => rfl
  | zurueckSprung distance => rfl
  | whileTest src exit handler =>
      simp only [Befehl.auswerten]
      cases ht : (r.temp src).bind alsBoolean with
      | none => simp only [ht, Rahmen.halt]
      | some test => simp only [ht]; exact pass_lokale r test exit (some handler)
  | forTest exit handler =>
      unfold Befehl.auswerten
      cases hc : r.lokale.head?.join.bind alsGanzzahl with
      | none =>
          simp only [hc, Id.run, Rahmen.halt]
          rfl
      | some current =>
          cases hu : r.obergrenzen r.pc with
          | none =>
              simp only [hc, hu, Id.run, Rahmen.halt]
              rfl
          | some upper =>
              simp only [hc, hu, Id.run]
              exact pass_lokale r (decide (current.zahl.wert < upper.zahl.wert)) exit handler
  | _ => simp only [IstLokalfreierSprung, Bool.false_eq_true] at h

/-- Duty (c), local-free part: a jump whose target carries the same source scope
    keeps the invariant, because the local vector does not change. -/
def TypLageSprungAussage : Prop :=
  ∀ (p : Fragment) (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (jump : IstLokalfreierSprung b = true)
    (hlage : TypLage ((p.quellScopeAt r.pc).getD []) r)
    (hscope : p.quellScopeAt (b.auswerten r live).pc = p.quellScopeAt r.pc),
    TypLage ((p.quellScopeAt (b.auswerten r live).pc).getD []) (b.auswerten r live)

theorem typLageSprung : TypLageSprungAussage := by
  intro p b r live jump hlage hscope
  rw [hscope]
  change TypLageL ((p.quellScopeAt r.pc).getD []) (b.auswerten r live).lokale
  rw [sprung_lokale b r live jump]
  exact hlage

/-- Duty (c), loop back edge: `forNaechster` replaces the loop index by a typed
    successor at the same scope, so the invariant survives the back edge. -/
def TypLageForNaechsterAussage : Prop :=
  ∀ (r : Rahmen) (back : Nat) (index : Ty .value) (binding : Binding) (before : Scope)
    (hindex : binding.type = index)
    (hlage : TypLage (binding :: before) r)
    (ok : ((Befehl.forNaechster back index).auswerten r).stopp = none),
    TypLage (binding :: before) ((Befehl.forNaechster back index).auswerten r)

theorem typLageForNaechster : TypLageForNaechsterAussage := by
  intro r back index binding before hindex hlage ok
  subst index
  unfold Befehl.auswerten at ok ⊢
  cases hc : r.lokale.head?.join.bind alsGanzzahl with
  | none => simp only [hc, Id.run, Rahmen.halt, reduceCtorEq] at ok
  | some current =>
      simp only [hc, Id.run] at ok ⊢
      cases hval : wertIn binding.type (Ganzzahl.pack
          ⟨current.zahl.wert + 1, current.zahl.wert + 1,
            Zahl.literal (current.zahl.wert + 1)⟩) with
      | none =>
          simp only [hval, Id.run, Rahmen.halt, reduceCtorEq] at ok
      | some v =>
          simp only [hval, Id.run] at ok ⊢
          have hvty : v.1 = binding.type := wertIn_type
            (Ganzzahl.pack ⟨current.zahl.wert + 1, current.zahl.wert + 1,
              Zahl.literal (current.zahl.wert + 1)⟩) v hval
          rcases v with ⟨vt, vv⟩
          dsimp only at hvty
          subst vt
          change TypLageL (binding :: before) (some ⟨binding.type, vv⟩ :: r.lokale.drop 1)
          intro t ref
          cases ref with
          | here =>
              exact Or.inl ⟨vv, rfl⟩
          | there refTail =>
              simp only [Local.index]
              rw [List.getElem?_cons_succ, List.getElem?_drop]
              rw [show 1 + refTail.index = refTail.index + 1 by omega]
              exact hlage (.there refTail)

/-- Duty (c), variant arm: a bound arm inserts the decoded payload as a typed
    (or initial-value-free) local; an unbound arm leaves the locals untouched. -/
def TypLageWaehleVarianteAussage : Prop :=
  ∀ (r : Rahmen) (source : Nat) (name : List Char) (labels : List Identifier)
    (cases : List (Option (Ty .value))) (branches : List (Nat × Bool))
    (value : Wert (variantValueType name labels cases))
    (tag : Nat) (payload : Option Dynamisch) (offset : Nat) (binds : Bool)
    (hdecoded : (r.temp source).bind (wertAls (variantValueType name labels cases)) = some value)
    (hcase : variantCase cases value = (tag, payload))
    (hbranch : branches[tag]? = some (offset, binds))
    (sourceScope targetScope : Scope)
    (hlage : TypLage sourceScope r)
    (unbound : binds = false → targetScope = sourceScope)
    (bound : binds = true →
      ∃ binding before, targetScope = binding :: before ∧ sourceScope = before ∧
        ((∃ w : Wert binding.type, payload = some ⟨binding.type, w⟩) ∨
          (payload = none ∧ anfangswert binding.type = none))),
    TypLage targetScope
      ((Befehl.waehleVariante source name labels cases branches).auswerten r)

theorem typLageWaehleVariante : TypLageWaehleVarianteAussage := by
  intro r source name labels cases branches value tag payload offset binds
    hdecoded hcase hbranch sourceScope targetScope hlage unbound bound
  unfold Befehl.auswerten
  cases ht : (r.temp source).bind (wertAls (variantValueType name labels cases)) with
  | none => simp only [ht, reduceCtorEq] at hdecoded
  | some v =>
      simp only [ht] at hdecoded ⊢
      have vEq : v = value := Option.some.inj hdecoded
      subst v
      rw [hcase]
      rw [hbranch]
      simp only [Option.bind_some, Id.run]
      cases hbinds : binds with
      | false =>
          rw [unbound hbinds]
          change TypLage sourceScope r
          exact hlage
      | true =>
          simp only [hbinds, if_true, Id.run] at ⊢
          rcases bound hbinds with ⟨binding, before, hts, hss, hhead⟩
          rw [hts]
          rw [hss] at hlage
          change TypLageL (binding :: before) (payload :: r.lokale)
          intro t ref
          cases ref with
          | here =>
              rcases hhead with ⟨w, hw⟩ | ⟨hw, he⟩
              · exact Or.inl ⟨w, by simp only [Local.index, List.getElem?_cons_zero, hw]⟩
              · exact Or.inr ⟨by simp only [Local.index, List.getElem?_cons_zero, hw], he⟩
          | there refTail =>
              simp only [Local.index]
              rw [List.getElem?_cons_succ]
              exact hlage refTail

end Gabbro.Core.Ast.InternalState
