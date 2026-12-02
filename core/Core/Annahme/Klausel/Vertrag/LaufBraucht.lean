module

public import Core.Annahme.Klausel.Vertrag.Pruefung
public import Core.Ast.Program.Progress

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vertrag

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme.Klausel
open Vc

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
      intro out hfold site hmem e he φ hφ argTerms hargs entrySig hentry vc hvc
      exact (List.not_mem_nil hmem).elim
  | cons hd tl ih =>
      intro out hfold site hmem e he φ hφ argTerms hargs entrySig hentry vc hvc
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
      simp only [hers] at h
      cases h
  | some ψ =>
      simp only [hers] at h
      cases hg : intFormOkB ψ.body with
      | false =>
          simp only [hg] at h
          cases h
      | true =>
          simp only [hg] at h
          obtain rfl := Option.some_inj.mp h
          exact ⟨ψ, rfl, hg, rfl⟩

/-- A translated precondition carries its guards. -/
theorem brauchtFormel_some {scope : Scope} (parameters : List (Parameter scope))
    (v : FnVertrag scope parameters) (φ : Formula)
    (h : brauchtFormel parameters v = some φ) :
    intFormOkB φ.body = true ∧ (fVForm φ.body).all (· < parameters.length) = true := by
  unfold brauchtFormel at h
  cases hb : v.braucht with
  | none =>
      simp only [hb] at h
      obtain rfl := Option.some_inj.mp h
      exact ⟨rfl, rfl⟩
  | some e =>
      simp only [hb] at h
      cases hbed : bedingungFormel parameters e with
      | none =>
          simp only [hbed] at h
          cases h
      | some φ' =>
          simp only [hbed] at h
          cases hg : (intFormOkB φ'.body && (fVForm φ'.body).all (· < parameters.length)) with
          | false =>
              simp only [hg] at h
              cases h
          | true =>
              simp only [hg] at h
              obtain rfl := Option.some_inj.mp h
              exact Bool.and_eq_true_iff.mp hg

/-- A decided condition is valid. -/
theorem entscheidetGueltig_gueltig (φ : Formula) (h : entscheidetGueltig φ = true) :
    Gabbro.Core.Annahme.Klausel.decide φ = .valid := by
  unfold entscheidetGueltig at h
  cases hdec : Gabbro.Core.Annahme.Klausel.decide φ with
  | valid => rfl
  | counterexample e =>
      simp only [hdec] at h
      exact (Bool.false_ne_true h).elim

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
          refine ⟨ns, gs, rfl, rfl, ?_, ?_⟩
          · intro vc hmem
            have := (List.all_eq_true.mp h2.1) vc (List.mem_append.mpr (Or.inl hmem))
            exact this
          · intro vc hmem
            have := (List.all_eq_true.mp h2.1) vc (List.mem_append.mpr (Or.inr hmem))
            exact this

end Gabbro.Core.Annahme.Klausel.Vertrag
