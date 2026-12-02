module

public import Core.Annahme.Klausel.Vertrag.Pruefung
public import Core.Ast.Program.Progress

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vertrag

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme.Klausel
open Vc

/-- Read a machine value as a clause value. Integers and booleans carry over;
    every other machine value reads as `0`, so the map is total and generic. -/
def dynamischWert (d : Dynamisch) : Val :=
  match alsGanzzahl d with
  | some g => .int g.zahl.wert
  | none =>
      match alsBoolean d with
      | some b => .bool b
      | none => .int 0

/-- Read one temporary slot of a frame as a clause value. -/
def tempVal (frame : Rahmen) (slot : Nat) : Val :=
  ((frame.temp slot).map dynamischWert).getD (.int 0)

/-- The clause environment of the first `slots` temporaries of a frame.
    Both snapshots agree: temporaries carry no old state. -/
def tempUmgebung (frame : Rahmen) (slots : Nat) : Env :=
  ⟨(List.range slots).map (tempVal frame), (List.range slots).map (tempVal frame), []⟩

/-- The clause values of the first `slots` locals of a frame. -/
def lokalWerte (frame : Rahmen) (slots : Nat) : List Val :=
  (List.range slots).map (fun s => (((frame.lokale[s]?).join.map dynamischWert).getD (.int 0)))

/-- Temporary environments have the requested length. -/
theorem tempUmgebung_laenge (frame : Rahmen) (slots : Nat) :
    (tempUmgebung frame slots).now.length = slots := by
  simp only [tempUmgebung, List.length_map, List.length_range]

/-- Local value lists have the requested length. -/
theorem lokalWerte_laenge (frame : Rahmen) (slots : Nat) :
    (lokalWerte frame slots).length = slots := by
  simp only [lokalWerte, List.length_map, List.length_range]

/-- Membership in a concatenated mapping. -/
theorem mem_bindList {α β : Type} (l : List α) (f : α → List β) (x : β) (a : α)
    (ha : a ∈ l) (hmem : x ∈ f a) : x ∈ bindList l f := by
  induction l with
  | nil => exact (List.not_mem_nil ha).elim
  | cons hd tl ih =>
      rcases List.mem_cons.mp ha with rfl | haTl
      · exact List.mem_append.mpr (Or.inl hmem)
      · exact List.mem_append.mpr (Or.inr (ih haTl))

/-- The example assignment also lies in the wider integer domain. -/
theorem beispielUmgebung_gross :
    (⟨[.int 5], [.int 5], []⟩ : Env) ∈ environments ⟨[.int 0 15], []⟩ := by
  have h5 : Val.int 5 ∈ sortValues (.int 0 15) := by
    have hcond : ¬ ((15 : Int) < 0) := by omega
    simp only [sortValues, intRange, if_neg hcond]
    exact List.mem_map.mpr
      ⟨5, List.mem_map.mpr ⟨5, List.mem_range.mpr (by decide), rfl⟩, rfl⟩
  have hnow : ([Val.int 5] : List Val) ∈ prodLists [sortValues (.int 0 15)] := by
    simp only [prodLists]
    refine mem_bindList _ _ _ [] (List.mem_singleton.mpr rfl) ?_
    exact List.mem_map.mpr ⟨Val.int 5, h5, rfl⟩
  simp only [environments, List.map_cons, List.map_nil]
  refine mem_bindList _ _ _ ([Val.int 5]) hnow ?_
  refine mem_bindList _ _ _ ([Val.int 5]) hnow ?_
  simp only [prodLists]
  exact List.mem_singleton.mpr rfl

/-- Substitution pairs only mention argument terms. -/
theorem ersetzPaareAux_snd_mem : ∀ (m : Nat) (ts : List Term) (p : Nat × Term),
    p ∈ ersetzPaareAux m ts → p.2 ∈ ts := by
  intro m ts
  induction ts generalizing m with
  | nil =>
      intro p hmem
      exact (List.not_mem_nil hmem).elim
  | cons hd tl ih =>
      intro p hmem
      simp only [ersetzPaareAux, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih (m + 1) p hmem))

/-- A boolean upper bound over a list is a genuine bound at every member. -/
theorem all_lt_of_all (l : List Nat) (n : Nat) (h : l.all (· < n) = true) :
    ∀ j ∈ l, j < n := by
  intro j hmem
  have h1 := (List.all_eq_true.mp h) j hmem
  exact decide_eq_true_eq.mp h1

/-- One step of the requires-VC fold, named for the membership proof. -/
def brauchtSchritt (eintraege : List VertragEintrag) (acc : Option (List VC))
    (site : CallSite) : Option (List VC) :=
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
                  match sigOfScope (functionScope e.scope e.parameters) with
                  | none => none
                  | some entrySig =>
                      match brauchtVCInstanz (sigOfScopeTotal site.scope).vars.length
                          e.parameters.length argTerms φ
                          (sigOfScopeTotal site.scope) entrySig with
                      | none => none
                      | some vc => some (vc :: vcs)

/-- The named step is the fold of the checker. -/
theorem brauchtVCs_schritt (u : Ast.Unit) :
    brauchtVCs u = u.2.callSites.foldl (brauchtSchritt u.2.vertraege) (some []) := by
  rfl

/-- A failed accumulator stays failed. -/
theorem brauchtSchritt_foldl_none (eintraege : List VertragEintrag) :
    ∀ (sites : List CallSite), sites.foldl (brauchtSchritt eintraege) none = none := by
  intro sites
  induction sites with
  | nil => exact rfl
  | cons hd tl ih =>
      simp only [List.foldl_cons, brauchtSchritt]
      exact ih

/-- A successful step keeps every accumulated condition. -/
theorem brauchtSchritt_mono (eintraege : List VertragEintrag) (cur : List VC)
    (site : CallSite) (mid : List VC) (h : brauchtSchritt eintraege (some cur) site = some mid) :
    ∀ x ∈ cur, x ∈ mid := by
  intro x hmem
  simp only [brauchtSchritt] at h
  cases he : findeVertrag eintraege site.call.name with
  | none =>
      try rw [he] at h
      try dsimp only [] at h
      have h' : some cur = some mid := h
      obtain rfl := Option.some_inj.mp h'
      exact hmem
  | some e =>
      try rw [he] at h
      try dsimp only [] at h
      cases hb : brauchtFormel e.parameters e.vertrag with
      | none =>
          try rw [hb] at h
          try dsimp only [] at h
          have h' : (none : Option (List VC)) = some mid := h
          cases h'
      | some φ =>
          try rw [hb] at h
          try dsimp only [] at h
          cases hm : site.call.args.mapM (fun arg => termOfExpr arg.2) with
          | none =>
              try rw [hm] at h
              try dsimp only [] at h
              have h' : (none : Option (List VC)) = some mid := h
              cases h'
          | some argTerms =>
              try rw [hm] at h
              try dsimp only [] at h
              cases hs : sigOfScope (functionScope e.scope e.parameters) with
              | none =>
                  try rw [hs] at h
                  try dsimp only [] at h
                  have h' : (none : Option (List VC)) = some mid := h
                  cases h'
              | some entrySig =>
                  try rw [hs] at h
                  try dsimp only [] at h
                  cases hv : brauchtVCInstanz (sigOfScopeTotal site.scope).vars.length
                      e.parameters.length argTerms φ (sigOfScopeTotal site.scope) entrySig with
                  | none =>
                      try rw [hv] at h
                      try dsimp only [] at h
                      have h' : (none : Option (List VC)) = some mid := h
                      cases h'
                  | some vc =>
                      try rw [hv] at h
                      try dsimp only [] at h
                      have h' : some (vc :: cur) = some mid := h
                      obtain rfl := Option.some_inj.mp h'
                      exact List.mem_cons.mpr (Or.inr hmem)

/-- A successful fold keeps every accumulated condition. -/
theorem brauchtSchritt_foldl_mono (eintraege : List VertragEintrag) :
    ∀ (sites : List CallSite) (cur out : List VC),
      sites.foldl (brauchtSchritt eintraege) (some cur) = some out →
      ∀ x ∈ cur, x ∈ out := by
  intro sites cur
  induction sites generalizing cur with
  | nil =>
      intro out hfold x hmem
      simp only [List.foldl_nil] at hfold
      obtain rfl := Option.some_inj.mp hfold
      exact hmem
  | cons hd tl ih =>
      intro out hfold x hmem
      simp only [List.foldl_cons] at hfold
      cases hmid : brauchtSchritt eintraege (some cur) hd with
      | none =>
          rw [hmid, brauchtSchritt_foldl_none] at hfold
          cases hfold
      | some mid =>
          try rw [hmid] at hfold
          have hsub := brauchtSchritt_mono eintraege cur hd mid hmid
          exact ih mid out hfold x (hsub x hmem)

/-- The requires condition of a contracted call site is among the collected ones,
    walked over the call-site list with a general accumulator. -/
theorem brauchtVC_foldl_mem (eintraege : List VertragEintrag) :
    ∀ (sites : List CallSite) (init : Option (List VC)) (out : List VC),
    sites.foldl (brauchtSchritt eintraege) init = some out →
    ∀ (site : CallSite), site ∈ sites →
    ∀ (e : VertragEintrag), findeVertrag eintraege site.call.name = some e →
    ∀ (φ : Formula), brauchtFormel e.parameters e.vertrag = some φ →
    ∀ (argTerms : List Term),
    site.call.args.mapM (fun arg => termOfExpr arg.2) = some argTerms →
    ∀ (entrySig : Signature),
    sigOfScope (functionScope e.scope e.parameters) = some entrySig →
    ∀ (vc : VC),
    brauchtVCInstanz (sigOfScopeTotal site.scope).vars.length e.parameters.length
      argTerms φ (sigOfScopeTotal site.scope) entrySig = some vc →
    vc ∈ out := by
  intro sites init
  induction sites generalizing init with
  | nil =>
      intro init out hfold site hmem e he φ hφ argTerms hargs entrySig hentry vc hvc
      exact (List.not_mem_nil hmem).elim
  | cons hd tl ih =>
      intro init out hfold site hmem e he φ hφ argTerms hargs entrySig hentry vc hvc
      simp only [List.foldl_cons] at hfold
      rcases List.mem_cons.mp hmem with heq | hmemTl
      · rw [heq] at he hargs hvc
        cases init with
        | none =>
            have hstep : brauchtSchritt eintraege none hd = none := rfl
            rw [hstep, brauchtSchritt_foldl_none] at hfold
            cases hfold
        | some cur =>
            have hstep : brauchtSchritt eintraege (some cur) hd = some (vc :: cur) := by
              simp only [brauchtSchritt, he, hφ, hargs, hentry, hvc]
            rw [hstep] at hfold
            exact brauchtSchritt_foldl_mono eintraege tl (vc :: cur) out hfold vc
              (List.mem_cons.mpr (Or.inl rfl))
      · cases init with
        | none =>
            have hstep : brauchtSchritt eintraege none hd = none := rfl
            rw [hstep, brauchtSchritt_foldl_none] at hfold
            cases hfold
        | some cur =>
            cases hmid : brauchtSchritt eintraege (some cur) hd with
            | none =>
                rw [hmid, brauchtSchritt_foldl_none] at hfold
                cases hfold
            | some mid =>
                rw [hmid] at hfold
                exact ih (some mid) out hfold site hmemTl e he φ hφ argTerms hargs
                  entrySig hentry vc hvc

/-- The requires condition of a contracted call site is among the collected ones. -/
theorem brauchtVC_enthaelt (u : Ast.Unit) (ncs : List VC)
    (hns : brauchtVCs u = some ncs)
    (site : CallSite) (hmem : site ∈ u.2.callSites)
    (e : VertragEintrag) (he : findeVertrag u.2.vertraege site.call.name = some e)
    (φ : Formula) (hφ : brauchtFormel e.parameters e.vertrag = some φ)
    (argTerms : List Term)
    (hargs : site.call.args.mapM (fun arg => termOfExpr arg.2) = some argTerms)
    (entrySig : Signature)
    (hentry : sigOfScope (functionScope e.scope e.parameters) = some entrySig)
    (vc : VC)
    (hvc : brauchtVCInstanz (sigOfScopeTotal site.scope).vars.length e.parameters.length
      argTerms φ (sigOfScopeTotal site.scope) entrySig = some vc) :
    vc ∈ ncs := by
  have hfold : u.2.callSites.foldl (brauchtSchritt u.2.vertraege) (some []) = some ncs := by
    rw [← brauchtVCs_schritt]
    exact hns
  exact brauchtVC_foldl_mem u.2.vertraege u.2.callSites (some []) ncs hfold
    site hmem e he φ hφ argTerms hargs entrySig hentry vc hvc

/-- A decided requires instance carries its guards. -/
theorem brauchtVCInstanz_some (m n : Nat) (argTerms : List Term) (φ : Formula)
    (callerSig entrySig : Signature) (vc : VC)
    (h : brauchtVCInstanz m n argTerms φ callerSig entrySig = some vc) :
    (argTerms.all fun t => intTermOkB t) = true ∧
    (argTerms.all fun t => (fVT t).all (· < m)) = true ∧
    ∃ ψ, ersetzeArgumente m n argTerms φ = some ψ ∧ intFormOkB ψ.body = true ∧
      vc = ⟨.requires, ⟨⟨callerSig.vars ++ entrySig.vars, []⟩, ψ.body⟩⟩ := by
  have h1 : (argTerms.all fun t => intTermOkB t) = true := by
    cases hg : (argTerms.all fun t => intTermOkB t) with
    | true => rfl
    | false =>
        have hcond : (!(argTerms.all fun t => intTermOkB t)) = true := by
          simp only [hg, Bool.not_false]
        have hnone : brauchtVCInstanz m n argTerms φ callerSig entrySig = none := by
          unfold brauchtVCInstanz
          rw [if_pos hcond]
        rw [hnone] at h
        cases h
  have h2 : (argTerms.all fun t => (fVT t).all (· < m)) = true := by
    cases hg : (argTerms.all fun t => (fVT t).all (· < m)) with
    | true => rfl
    | false =>
        have hcond : (!(argTerms.all fun t => (fVT t).all (· < m))) = true := by
          simp only [hg, Bool.not_false]
        have hneg1 : ¬ ((!(argTerms.all fun t => intTermOkB t)) = true) := by
          intro hcon
          rw [h1] at hcon
          exact Bool.false_ne_true (Bool.not_true.symm.trans hcon)
        have hnone : brauchtVCInstanz m n argTerms φ callerSig entrySig = none := by
          unfold brauchtVCInstanz
          rw [if_neg hneg1, if_pos hcond]
        rw [hnone] at h
        cases h
  refine ⟨h1, h2, ?_⟩
  unfold brauchtVCInstanz at h
  have hneg1 : ¬ ((!(argTerms.all fun t => intTermOkB t)) = true) := by
    intro hcon
    rw [h1] at hcon
    exact Bool.false_ne_true (Bool.not_true.symm.trans hcon)
  have hneg2 : ¬ ((!(argTerms.all fun t => (fVT t).all (· < m))) = true) := by
    intro hcon
    rw [h2] at hcon
    exact Bool.false_ne_true (Bool.not_true.symm.trans hcon)
  rw [if_neg hneg1, if_neg hneg2] at h
  cases hers : ersetzeArgumente m n argTerms φ with
  | none =>
      try rw [hers] at h
      try dsimp only [] at h
      have h' : (none : Option VC) = some vc := h
      cases h'
  | some ψ =>
      cases hg : intFormOkB ψ.body with
      | false =>
          have h' : (none : Option VC) = some vc := h
          cases h'
      | true =>
          have h' : (⟨.requires, ⟨⟨callerSig.vars ++ entrySig.vars, []⟩, ψ.body⟩⟩ : VC) =
              some vc := h
          obtain rfl := Option.some_inj.mp h'
          exact ⟨_, hers, hg, rfl⟩

/-- A translated precondition carries its guards. -/
theorem brauchtFormel_some {scope : Scope} (parameters : List (Parameter scope))
    (v : FnVertrag scope parameters) (φ : Formula)
    (h : brauchtFormel parameters v = some φ) :
    intFormOkB φ.body = true ∧ (fVForm φ.body).all (· < parameters.length) = true := by
  unfold brauchtFormel at h
  cases hb : v.braucht with
  | none =>
      try rw [hb] at h
      try dsimp only [] at h
      have h' : (some ⟨⟨[], []⟩, .truth⟩ : Option Formula) = some φ := h
      obtain rfl := Option.some_inj.mp h'
      exact ⟨rfl, rfl⟩
  | some e =>
      cases hbed : bedingungFormel parameters e with
      | none =>
          try rw [hbed] at h
          try dsimp only [] at h
          have h' : (none : Option Formula) = some φ := h
          cases h'
      | some φ' =>
          cases hg : (intFormOkB φ'.body && (fVForm φ'.body).all (· < parameters.length)) with
          | false =>
              have h' : (none : Option Formula) = some φ := h
              cases h'
          | true =>
              have h' : (some φ' : Option Formula) = some φ := h
              obtain rfl := Option.some_inj.mp h'
              exact ((Bool.and_eq_true_iff.mp hg).1, (Bool.and_eq_true_iff.mp hg).2)

/-- A decided condition is valid. -/
theorem entscheidetGueltig_gueltig (φ : Formula) (h : entscheidetGueltig φ = true) :
    Gabbro.Core.Annahme.Klausel.decide φ = .valid := by
  unfold entscheidetGueltig at h
  cases hdec : Gabbro.Core.Annahme.Klausel.decide φ with
  | valid => rfl
  | counterexample e => exact (Bool.false_ne_true h).elim

/-- Every collected condition of an accepted unit decides valid. -/
theorem vertragVCs_gueltig (u : Ast.Unit) (h : pruefeVertrag u = true) :
    ∃ ncs gs, brauchtVCs u = some ncs ∧ gibtVCs u = some gs ∧
      (∀ vc ∈ ncs, entscheidetGueltig vc.formula = true) ∧
      (∀ vc ∈ gs, entscheidetGueltig vc.formula = true) := by
  unfold pruefeVertrag at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, hmatch⟩ := h
  cases hn : brauchtVCs u with
  | none =>
      try rw [hn] at h
      try dsimp only [] at h
      have hs : sammleVCs u = none := by
        unfold sammleVCs
        rw [hn]
      rw [hs] at hmatch
      have hfalse : (false : Bool) = true := hmatch
      exact (Bool.false_ne_true hfalse).elim
  | some ns =>
      cases hg : gibtVCs u with
      | none =>
          try rw [hg] at h
          try dsimp only [] at h
          have hs : sammleVCs u = none := by
            unfold sammleVCs
            rw [hn, hg]
          rw [hs] at hmatch
          have hfalse : (false : Bool) = true := hmatch
          exact (Bool.false_ne_true hfalse).elim
      | some gs =>
          try rw [hg] at h
          try dsimp only [] at h
          have hs : sammleVCs u = some (ns ++ gs) := by
            unfold sammleVCs
            rw [hn, hg]
          rw [hs] at hmatch
          have htrue : ((ns ++ gs).all (fun vc => entscheidetGueltig vc.formula) &&
              keepsGehen u.2 && pruefeDrops u) = true := hmatch
          have h1 := Bool.and_eq_true_iff.mp htrue
          have h2 := Bool.and_eq_true_iff.mp h1.1
          refine ⟨ns, gs, hn, hg, ?_, ?_⟩
          · intro vc hmem
            have := (List.all_eq_true.mp h2.1) vc (List.mem_append.mpr (Or.inl hmem))
            exact this
          · intro vc hmem
            have := (List.all_eq_true.mp h2.1) vc (List.mem_append.mpr (Or.inr hmem))
            exact this

/-- The ensures data of the named function: parameter count with the
    requires/ensures pair and its condition, walked in parallel with the collector. -/
def suchtGibt : UnitBody before after → Identifier → Option (Nat × Formula × Formula × VC)
  | .done, _ => none
  | .step (.function name _ params _ _ _ body _ _ _ vertrag) rest, target =>
      if name.val == target.val then
        if vertragLeer vertrag then suchtGibt rest target
        else
          match brauchtFormel params vertrag, gibtFormel params vertrag with
          | some braucht, some gibt =>
              match gibtVC params body braucht gibt with
              | none => none
              | some vc => some (params.length, braucht, gibt, vc)
          | _, _ => none
      else suchtGibt rest target
  | .step (.asyncFunction args) rest, target =>
      if args.1.name.val == target.val then
        if vertragLeer args.1.vertrag then suchtGibt rest target
        else
          match brauchtFormel args.1.parameters args.1.vertrag,
              gibtFormel args.1.parameters args.1.vertrag with
          | some braucht, some gibt =>
              match gibtVC args.1.parameters args.1.body braucht gibt with
              | none => none
              | some vc => some (args.1.parameters.length, braucht, gibt, vc)
          | _, _ => none
      else suchtGibt rest target
  | .step (.constant ..) rest, target | .step (.record ..) rest, target
  | .step (.tagged ..) rest, target | .step (.table ..) rest, target
  | .step (.effectGroup ..) rest, target | .step (.environment ..) rest, target =>
      suchtGibt rest target

/-- A found ensures condition is among the collected ones. -/
theorem suchtGibt_mem {before after : Scope} (u : UnitBody before after) (out : List VC)
    (hout : gibtVCsGehen u = some out) (target : Identifier)
    (n : Nat) (braucht gibt : Formula) (vc : VC)
    (hsucht : suchtGibt u target = some (n, braucht, gibt, vc)) : vc ∈ out := by
  revert out hout hsucht
  induction u with
  | done =>
      intro out hout hsucht
      simp only [suchtGibt] at hsucht
      cases hsucht
  | step d rest' ih =>
      intro out hout hsucht
      cases d with
      | function name _ params _ _ _ body _ _ _ vertrag =>
          by_cases hmatch : (name.val == target.val) = true
          · simp only [suchtGibt] at hsucht
            rw [if_pos hmatch] at hsucht
            by_cases hleer : (vertragLeer vertrag) = true
            · rw [if_pos hleer] at hsucht
              cases htail : gibtVCsGehen rest' with
              | none =>
                  simp only [gibtVCsGehen, htail] at hout
                  cases hout
              | some tail =>
                  simp only [gibtVCsGehen, htail] at hout
                  rw [if_pos hleer] at hout
                  obtain rfl := Option.some_inj.mp hout
                  exact ih tail htail hsucht
            · rw [if_neg hleer] at hsucht
              cases hb : brauchtFormel params vertrag with
              | none =>
                  simp only [hb] at hsucht
                  cases hsucht
              | some braucht' =>
                  cases hg : gibtFormel params vertrag with
                  | none =>
                      simp only [hb, hg] at hsucht
                      cases hsucht
                  | some gibt' =>
                      simp only [hb, hg] at hsucht
                      cases hv : gibtVC params body braucht' gibt' with
                      | none =>
                          simp only [hv] at hsucht
                          cases hsucht
                      | some vc' =>
                          simp only [hv] at hsucht
                          obtain ⟨rfl, rfl, rfl, rfl⟩ := Option.some_inj.mp hsucht
                          cases htail : gibtVCsGehen rest' with
                          | none =>
                              simp only [gibtVCsGehen, htail] at hout
                              cases hout
                          | some tail =>
                              simp only [gibtVCsGehen, htail, if_neg hleer, hb, hg, hv] at hout
                              obtain rfl := Option.some_inj.mp hout
                              exact List.mem_cons.mpr (Or.inl rfl)
          · simp only [suchtGibt] at hsucht
            rw [if_neg hmatch] at hsucht
            cases htail : gibtVCsGehen rest' with
            | none =>
                simp only [gibtVCsGehen, htail] at hout
                cases hout
            | some tail =>
                try rw [htail] at h
                try dsimp only [] at h
                have hsub : ∀ x ∈ tail, x ∈ out := by
                  intro x hmem
                  simp only [gibtVCsGehen, htail] at hout
                  by_cases hleer : (vertragLeer vertrag) = true
                  · rw [if_pos hleer] at hout
                    obtain rfl := Option.some_inj.mp hout
                    exact hmem
                  · rw [if_neg hleer] at hout
                    cases hb : brauchtFormel params vertrag with
                    | none =>
                        simp only [hb] at hout
                        cases hout
                    | some braucht' =>
                        cases hg : gibtFormel params vertrag with
                        | none =>
                            simp only [hb, hg] at hout
                            cases hout
                        | some gibt' =>
                            cases hv : gibtVC params body braucht' gibt' with
                            | none =>
                                simp only [hb, hg, hv] at hout
                                cases hout
                            | some vc' =>
                                simp only [hb, hg, hv] at hout
                                obtain rfl := Option.some_inj.mp hout
                                exact List.mem_cons.mpr (Or.inr hmem)
                exact hsub _ (ih tail htail hsucht)
      | asyncFunction args =>
          by_cases hmatch : (args.1.name.val == target.val) = true
          · simp only [suchtGibt] at hsucht
            rw [if_pos hmatch] at hsucht
            by_cases hleer : (vertragLeer args.1.vertrag) = true
            · rw [if_pos hleer] at hsucht
              cases htail : gibtVCsGehen rest' with
              | none =>
                  simp only [gibtVCsGehen, htail] at hout
                  cases hout
              | some tail =>
                  simp only [gibtVCsGehen, htail] at hout
                  rw [if_pos hleer] at hout
                  obtain rfl := Option.some_inj.mp hout
                  exact ih tail htail hsucht
            · rw [if_neg hleer] at hsucht
              cases hb : brauchtFormel args.1.parameters args.1.vertrag with
              | none =>
                  simp only [hb] at hsucht
                  cases hsucht
              | some braucht' =>
                  cases hg : gibtFormel args.1.parameters args.1.vertrag with
                  | none =>
                      simp only [hb, hg] at hsucht
                      cases hsucht
                  | some gibt' =>
                      simp only [hb, hg] at hsucht
                      cases hv : gibtVC args.1.parameters args.1.body braucht' gibt' with
                      | none =>
                          simp only [hv] at hsucht
                          cases hsucht
                      | some vc' =>
                          simp only [hv] at hsucht
                          obtain ⟨rfl, rfl, rfl, rfl⟩ := Option.some_inj.mp hsucht
                          cases htail : gibtVCsGehen rest' with
                          | none =>
                              simp only [gibtVCsGehen, htail] at hout
                              cases hout
                          | some tail =>
                              simp only [gibtVCsGehen, htail, if_neg hleer, hb, hg, hv] at hout
                              obtain rfl := Option.some_inj.mp hout
                              exact List.mem_cons.mpr (Or.inl rfl)
          · simp only [suchtGibt] at hsucht
            rw [if_neg hmatch] at hsucht
            cases htail : gibtVCsGehen rest' with
            | none =>
                simp only [gibtVCsGehen, htail] at hout
                cases hout
            | some tail =>
                try rw [htail] at h
                try dsimp only [] at h
                have hsub : ∀ x ∈ tail, x ∈ out := by
                  intro x hmem
                  simp only [gibtVCsGehen, htail] at hout
                  by_cases hleer : (vertragLeer args.1.vertrag) = true
                  · rw [if_pos hleer] at hout
                    obtain rfl := Option.some_inj.mp hout
                    exact hmem
                  · rw [if_neg hleer] at hout
                    cases hb : brauchtFormel args.1.parameters args.1.vertrag with
                    | none =>
                        simp only [hb] at hout
                        cases hout
                    | some braucht' =>
                        cases hg : gibtFormel args.1.parameters args.1.vertrag with
                        | none =>
                            simp only [hb, hg] at hout
                            cases hout
                        | some gibt' =>
                            cases hv : gibtVC args.1.parameters args.1.body braucht' gibt' with
                            | none =>
                                simp only [hb, hg, hv] at hout
                                cases hout
                            | some vc' =>
                                simp only [hb, hg, hv] at hout
                                obtain rfl := Option.some_inj.mp hout
                                exact List.mem_cons.mpr (Or.inr hmem)
                exact hsub _ (ih tail htail hsucht)
      | constant | record | tagged | table | effectGroup | environment =>
          simp only [suchtGibt] at hsucht
          simp only [gibtVCsGehen] at hout
          exact ih out hout hsucht

/-- The written names and kept names of the named function. -/
def suchtKeeps : UnitBody before after → Identifier → Option (List (List Char) × List Identifier)
  | .done, _ => none
  | .step (.function name _ _ _ _ _ body _ _ _ vertrag) rest, target =>
      if name.val == target.val then
        some (schreibtNamenRumpf body, vertrag.haelt.map (fun n => n.val))
      else suchtKeeps rest target
  | .step (.asyncFunction args) rest, target =>
      if args.1.name.val == target.val then
        some (schreibtNamenRumpf args.1.body, args.1.vertrag.haelt.map (fun n => n.val))
      else suchtKeeps rest target
  | .step (.constant ..) rest, target | .step (.record ..) rest, target
  | .step (.tagged ..) rest, target | .step (.table ..) rest, target
  | .step (.effectGroup ..) rest, target | .step (.environment ..) rest, target =>
      suchtKeeps rest target

/-- Boolean frame check at the value level. -/
def haeltGeprueftVal (geschrieben : List (List Char)) (k : List Char) : Bool :=
  !geschrieben.contains k

/-- The value-level check is the name-level check. -/
theorem haeltGeprueft_val (geschrieben : List (List Char)) (n : Identifier) :
    haeltGeprueft geschrieben n = haeltGeprueftVal geschrieben n.val := by
  rfl

/-- A found keeps entry passes the frame check of an accepted unit. -/
theorem suchtKeeps_mem {before after : Scope} (u : UnitBody before after)
    (target : Identifier) (geschr : List (List Char)) (geh : List Identifier)
    (hsucht : suchtKeeps u target = some (geschr, geh))
    (hkeeps : keepsGehen u = true) (k : Identifier) (hmem : k ∈ geh) :
    haeltGeprueftVal geschr k.val = true := by
  revert hsucht hkeeps hmem
  induction u with
  | done =>
      intro hsucht _ _
      simp only [suchtKeeps] at hsucht
      cases hsucht
  | step d rest' ih =>
      intro hsucht hkeeps hmem
      cases d with
      | function name _ _ _ _ _ body _ _ _ vertrag =>
          by_cases hmatch : (name.val == target.val) = true
          · simp only [suchtKeeps] at hsucht
            rw [if_pos hmatch] at hsucht
            have hgeschr : schreibtNamenRumpf body = geschr :=
              congrArg Prod.fst (Option.some_inj.mp hsucht)
            have hgeh : vertrag.haelt.map (fun n => n.val) = geh :=
              congrArg Prod.snd (Option.some_inj.mp hsucht)
            simp only [keepsGehen, Bool.and_eq_true] at hkeeps
            obtain ⟨hhead, _⟩ := hkeeps
            rw [hgeschr] at hhead
            rw [← hgeh] at hmem
            obtain ⟨n, hmemN, heq⟩ := List.mem_map.mp hmem
            have h1 := (List.all_eq_true.mp hhead) n hmemN
            have h2 : haeltGeprueftVal geschr (n.val).val = true := by
              rw [← haeltGeprueft_val geschr (n.val)]
              exact h1
            rw [← heq]
            exact h2
          · simp only [suchtKeeps] at hsucht
            rw [if_neg hmatch] at hsucht
            simp only [keepsGehen, Bool.and_eq_true] at hkeeps
            exact ih hsucht hkeeps.2 hmem
      | asyncFunction args =>
          by_cases hmatch : (args.1.name.val == target.val) = true
          · simp only [suchtKeeps] at hsucht
            rw [if_pos hmatch] at hsucht
            have hgeschr : schreibtNamenRumpf args.1.body = geschr :=
              congrArg Prod.fst (Option.some_inj.mp hsucht)
            have hgeh : args.1.vertrag.haelt.map (fun n => n.val) = geh :=
              congrArg Prod.snd (Option.some_inj.mp hsucht)
            simp only [keepsGehen, Bool.and_eq_true] at hkeeps
            obtain ⟨hhead, _⟩ := hkeeps
            rw [hgeschr] at hhead
            rw [← hgeh] at hmem
            obtain ⟨n, hmemN, heq⟩ := List.mem_map.mp hmem
            have h1 := (List.all_eq_true.mp hhead) n hmemN
            have h2 : haeltGeprueftVal geschr (n.val).val = true := by
              rw [← haeltGeprueft_val geschr (n.val)]
              exact h1
            rw [← heq]
            exact h2
          · simp only [suchtKeeps] at hsucht
            rw [if_neg hmatch] at hsucht
            simp only [keepsGehen, Bool.and_eq_true] at hkeeps
            exact ih hsucht hkeeps.2 hmem
      | constant | record | tagged | table | effectGroup | environment =>
          simp only [suchtKeeps] at hsucht
          simp only [keepsGehen] at hkeeps
          exact ih hsucht hkeeps hmem

/-- An accepted unit passes every frame check. -/
theorem vertragKeeps (u : Ast.Unit) (h : pruefeVertrag u = true) :
    keepsGehen u.2 = true := by
  unfold pruefeVertrag at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, hmatch⟩ := h
  cases hn : brauchtVCs u with
  | none =>
      try rw [hn] at h
      try dsimp only [] at h
      have hs : sammleVCs u = none := by
        unfold sammleVCs
        rw [hn]
      rw [hs] at hmatch
      have hfalse : (false : Bool) = true := hmatch
      exact (Bool.false_ne_true hfalse).elim
  | some ns =>
      cases hg : gibtVCs u with
      | none =>
          try rw [hg] at h
          try dsimp only [] at h
          have hs : sammleVCs u = none := by
            unfold sammleVCs
            rw [hn, hg]
          rw [hs] at hmatch
          have hfalse : (false : Bool) = true := hmatch
          exact (Bool.false_ne_true hfalse).elim
      | some gs =>
          try rw [hg] at h
          try dsimp only [] at h
          have hs : sammleVCs u = some (ns ++ gs) := by
            unfold sammleVCs
            rw [hn, hg]
          rw [hs] at hmatch
          have htrue : ((ns ++ gs).all (fun vc => entscheidetGueltig vc.formula) &&
              keepsGehen u.2 && pruefeDrops u) = true := hmatch
          have h1 := Bool.and_eq_true_iff.mp htrue
          have h2 := Bool.and_eq_true_iff.mp h1.1
          exact h2.2

end Gabbro.Core.Annahme.Klausel.Vertrag
