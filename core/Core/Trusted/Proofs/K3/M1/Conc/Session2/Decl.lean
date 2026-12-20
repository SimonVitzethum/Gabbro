module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.Code

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The declarations of the output-first session program `p_sessC`: every field at
  its default of an empty header except `session`, which is channel `0` with
  question `0`, side `false` (as for `p_sessA`), over the two self-loop
  transitions `[(0,false,0,0),(0,true,0,0)]`.
-/

/-- The session declaration of `p_sessC` at every channel. -/
theorem pSessC_sessionIf : ∀ ch, (Decl.ofText p_sessC).session ch =
    if ch = 0 then some (0, false, [(0, false, 0, 0), (0, true, 0, 0)]) else none := by
  intro ch
  by_cases hch : ch = 0
  · subst hch
    simp only [↓reduceIte]
    exact pSessC_decl
  · simp only [hch, ↓reduceIte]
    have hdl : declLines p_sessC = pSessCD := pSessC_text.1
    simp only [Decl.ofText, hdl, pSessCD, m1RowDecls_eq, List.cons_append, List.nil_append,
      List.foldl_cons, List.foldl_nil]
    simp only [show ¬ ((0 : Nat) = ch) by omega, ↓reduceIte]

/-- The declarations of `p_sessC`: every field at its default. -/
theorem pSessC_declSess : (∀ c, (Decl.ofText p_sessC).outside c = false) ∧
    (∀ c, (Decl.ofText p_sessC).clearance c = 0) ∧ (∀ d, (Decl.ofText p_sessC).level d = 0) ∧
    (∀ q, (Decl.ofText p_sessC).qlabel q = 0) ∧ (Decl.ofText p_sessC).deterministic = false ∧
    (Decl.ofText p_sessC).faults = none ∧ (∀ q, (Decl.ofText p_sessC).random q = []) ∧
    (Decl.ofText p_sessC).ends = [] ∧ (∀ c, (Decl.ofText p_sessC).terminates c = false) ∧
    (∀ c, (Decl.ofText p_sessC).expected c = none) ∧
    (∀ q, (Decl.ofText p_sessC).privacy q = none) ∧ (∀ q, (Decl.ofText p_sessC).guess q = none) ∧
    (∀ ch, (Decl.ofText p_sessC).protocol ch = none) ∧ (∀ c, (Decl.ofText p_sessC).reach c = none) ∧
    (∀ d, (Decl.ofText p_sessC).share d = none) ∧
    (∀ d, (Decl.ofText p_sessC).budget d = none) ∧ (∀ d, (Decl.ofText p_sessC).memLimit d = none) ∧
    (∀ l, (Decl.ofText p_sessC).holdLimit l = none) ∧
    (Decl.ofText p_sessC).constDuration = none ∧
    (∀ w, (Decl.ofText p_sessC).recover w = true) ∧
    (∀ c ch, (Decl.ofText p_sessC).release c ch = false) ∧
    (∀ d e, (Decl.ofText p_sessC).switches d e = decide (d = e)) ∧
    (∀ c, (Decl.ofText p_sessC).device c = false) ∧ durableOfText p_sessC = none ∧
    (∀ c, domainsOfText p_sessC c = 0) ∧ (∀ q, labelOfText p_sessC q = 0) := by
  have hdl : declLines p_sessC = pSessCD := pSessC_text.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Decl.ofText, hdl, domainsOfText, labelOfText, durableOfText, pSessCD, m1RowDecls_eq,
      List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, List.any_cons,
      List.any_nil, List.all_cons, List.all_nil,
      List.filterMap_cons, List.filterMap_nil, Bool.false_or, Bool.or_false, Bool.false_eq_true,
      ite_false] <;>
    first
      | exact True.intro
      | rfl
      | (intro _; first | exact True.intro | rfl)
      | (intro _ _; first | exact True.intro | rfl)

/-- The `SessFactsOut` of `p_sessC` under an `elaborateText` model. -/
theorem sessFactsOut_p_sessC {M : CodeModel} (hE : M.elaborate = elaborateText) :
    SessFactsOut M p_sessC pSessCD.length := by
  obtain ⟨hout, hclear, hlevel, hqlab, hdet, hf, hrand, hends, hterm, hexp, hpriv, hguess,
    hproto, hreach, hshare, hbudget, hmem, hhold, hconst, hrecover, hrelease, hswitches,
    hdeviceDecl, -, hdomains, -⟩ := pSessC_declSess
  have hcode := pSessC_code_eq hE
  refine ⟨hcode, pSessC_entry hE, ?_, ?_, ?_, ?_, ?_, fun pc i hi => pSessC_instr_cases hE hi,
    ?_, ?_, hout, hqlab, hproto, hreach, hbudget, hmem, hhold, hrecover, hconst, hdet, hf,
    hrand, hends, hterm, hexp, hpriv, hguess, hshare, hclear, hlevel, hrelease, hswitches,
    hdeviceDecl, hdomains, pSessC_text.2.2.2.2⟩
  · rw [pSessC_instr hE]; rfl
  · rw [pSessC_instr hE]; rfl
  · rw [pSessC_instr hE]; rfl
  · rw [pSessC_instr hE]; rfl
  · rw [pSessC_instr hE]; rfl
  · intro pc hpc
    rw [pSessC_instr hE]
    simp only [show ¬ (pc = pSessCD.length) by omega,
      show ¬ (pc = pSessCD.length + 1) by omega, show ¬ (pc = pSessCD.length + 2) by omega,
      show ¬ (pc = pSessCD.length + 3) by omega, show ¬ (pc = pSessCD.length + 4) by omega,
      ↓reduceIte]
  · intro pc hpc
    rw [pSessC_instr hE]
    simp only [show ¬ (pc = pSessCD.length) by omega,
      show ¬ (pc = pSessCD.length + 1) by omega, show ¬ (pc = pSessCD.length + 2) by omega,
      show ¬ (pc = pSessCD.length + 3) by omega, show ¬ (pc = pSessCD.length + 4) by omega,
      ↓reduceIte]

end Gabbro.Core.Goal.M1.Session2
