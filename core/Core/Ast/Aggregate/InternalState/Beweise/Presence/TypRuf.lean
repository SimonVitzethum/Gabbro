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

/-- Appending one typed binding and one typed value to a type-located vector keeps
    the vector type-located, provided their lengths already agree. -/
theorem TypLageL.appendSingleton {A : Scope} {la : List (Option Dynamisch)}
    {b : Binding} {v : Option Dynamisch}
    (hlen : la.length = A.length) (located : TypLageL A la)
    (head : ∃ w : Wert b.type, v = some ⟨b.type, w⟩) :
    TypLageL (A ++ [b]) (la ++ [v]) := by
  intro t ref
  rcases Local.append_index (A := A) (B := [b]) ref with ⟨ra, eqla⟩ | ⟨rb, eqlb⟩
  · rw [← eqla]
    have found : la[ra.index]? = some (la[ra.index]?.getD none) := by
      rcases located ra with ⟨w, hw⟩ | ⟨hw, _⟩
      · rw [hw]
      · rw [hw]
    have bound : ra.index < la.length := (List.getElem?_eq_some_iff.mp found).1
    rw [List.getElem?_append_left bound]
    exact located ra
  · cases rb
    rw [← eqlb]
    have bound : la.length ≤ A.length := by omega
    rw [List.getElem?_append_right bound]
    have sub : A.length - la.length = 0 := by omega
    rw [sub]
    simp only [List.getElem?_cons_zero]
    rcases head with ⟨w, hw⟩
    subst v
    exact Or.inl ⟨w, rfl⟩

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
          split at h
          · rename_i bad
            simp only [bad,Bool.not_eq_true, Bool.false_eq_true, reduceCtorEq] at h
          · rename_i good
            cases htemp : (frame.temp slot).bind (wertIn p.written.type) with
            | none =>
                simp only [htemp, Option.bind_none, reduceCtorEq] at h
            | some v =>
                cases hrest : frame.rufArgumente (slot + 1) sourcesTail (paramTypes ps) with
                | none =>
                    simp only [htemp, hrest, Option.bind_none, reduceCtorEq] at h
                | some argsTail =>
                    simp only [htemp, hrest, Option.bind_some, Option.pure_def] at h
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
                    have tailLocated := ih (slot := slot + 1) (sources := sourcesTail)
                      (args := argsTail) hrest
                    have tailLen : argsTail.length = (paramScope ps).length := by
                      rw [rufArgumente_laenge frame (slot + 1) (paramTypes ps) argsTail hrest]
                      simp only [paramTypes, paramScope, List.length_map]
                    have consLocated : TypLageL (paramScope ps ++ [p.binding])
                        (argsTail.reverse ++ [some ⟨p.written.type, vv⟩]) := by
                      apply TypLageL.appendSingleton
                      · rw [List.length_reverse, tailLen]
                      · exact tailLocated
                      · exact ⟨vv, rfl⟩
                    simpa only [List.map_cons, List.reverse_cons, Parameter.binding,
                      WrittenType.binding] using consLocated

/-- The constant locals at a function entry come from the caller's globals, in
    declaration order. -/
theorem TypLageL_globale {before : Scope} (r : Rahmen) (callee : Funktion)
    (hfit : callee.konstanten ≤ r.globale.length)
    (globals : ∀ {t : Ty .value} (ref : Local before t),
      ∃ w : Wert t,
        r.globale[(r.globale.length - callee.konstanten) + ref.index]? = some (some ⟨t, w⟩)) :
    TypLageL before (r.globale.drop (r.globale.length - callee.konstanten)) := by
  intro t ref
  have found := globals ref
  rcases found with ⟨w, hw⟩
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
              · rfl
          | some target =>
              simp only [hbind, Id.run] at ok ⊢
              cases hres : callee.result with
              | none => simp only [hres, Rahmen.halt, reduceCtorEq] at ok
              | some sourceTy =>
                  simp only [hres] at ok ⊢
                  split at ok
                  · simp only [Rahmen.halt, reduceCtorEq] at ok
                  · split at ok
                    · simp only [Rahmen.halt, reduceCtorEq] at ok
                    · rfl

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
    TypLageL_globale r callee hglobal.1 hglobal.2
  have joined : TypLageL ((paramScope parameters).reverse ++ before)
      (args.reverse ++ r.globale.drop (r.globale.length - callee.konstanten)) := by
    intro t ref
    have argsLen : args.length = (paramScope parameters).length := by
      rw [rufArgumente_laenge r 0 (paramTypes parameters) args hargs']
      simp only [paramTypes, paramScope, List.length_map]
    rcases Local.append_index (A := (paramScope parameters).reverse) (B := before) ref with
      ⟨ra, eqla⟩ | ⟨rb, eqlb⟩
    · rw [← eqla]
      have found : args.reverse[ra.index]? = some (args.reverse[ra.index]?.getD none) := by
        rcases argLocated ra with ⟨w, hw⟩ | ⟨hw, _⟩
        · rw [hw]
        · rw [hw]
      have bound : ra.index < args.reverse.length := (List.getElem?_eq_some_iff.mp found).1
      rw [List.getElem?_append_left bound]
      exact argLocated ra
    · rw [← eqlb]
      have bound : args.reverse.length ≤ (paramScope parameters).reverse.length := by
        rw [List.length_reverse, argsLen, List.length_reverse]
      rw [List.getElem?_append_right bound]
      have sub : (paramScope parameters).reverse.length - args.reverse.length = 0 := by omega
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
          simpa only [List.getElem?_cons_succ] using found

/-- The jump forms whose transfer leaves the locals untouched. -/
def IstLokalfreierSprung : Befehl → Bool
  | .springe .. | .springeWenn .. | .zurueckSprung .. | .whileTest .. | .forTest .. => true
  | _ => false

theorem istLokalfreierSprung_frei (b : Befehl) (h : IstLokalfreierSprung b = true) :
    LaesstLokale b = true := by
  cases b <;> simp only [IstLokalfreierSprung, LaesstLokale, Bool.false_eq_true] at h ⊢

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
  exact TypLage.schritt_frei ((p.quellScopeAt r.pc).getD []) hlage b live
    (istLokalfreierSprung_frei b jump)

end Gabbro.Core.Ast.InternalState
