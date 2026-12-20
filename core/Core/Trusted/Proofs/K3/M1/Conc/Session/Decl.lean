module

public import Core.Trusted.Proofs.K3.M1.Conc.Session.Code

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The declarations of the session pair (assignment K3-W5): every field at its default of an
  empty header except `session`, which is channel `0` with question `0`, side `false` for
  `p_sessA` and side `true` for `p_sessB`, over the two self-loop transitions
  `[(0,false,0,0),(0,true,0,0)]` (the `FamB` pattern over `Decl.ofText` folds).
-/

/-- The session declaration of `p_sessA` at every channel. -/
theorem pSessA_sessionIf : ∀ ch, (Decl.ofText p_sessA).session ch =
    if ch = 0 then some (0, false, [(0, false, 0, 0), (0, true, 0, 0)]) else none := by
  intro ch
  by_cases hch : ch = 0
  · subst hch
    simp only [↓reduceIte]
    exact pSessA_decl
  · simp only [hch, ↓reduceIte]
    have hdl : declLines p_sessA = pSessAD := pSessA_text.1
    simp only [Decl.ofText, hdl, pSessAD, m1RowDecls_eq, List.cons_append, List.nil_append,
      List.foldl_cons, List.foldl_nil]
    simp only [show ¬ ((0 : Nat) = ch) by omega, ↓reduceIte]

/-- The session declaration of `p_sessB` at every channel. -/
theorem pSessB_sessionIf : ∀ ch, (Decl.ofText p_sessB).session ch =
    if ch = 0 then some (0, true, [(0, false, 0, 0), (0, true, 0, 0)]) else none := by
  intro ch
  by_cases hch : ch = 0
  · subst hch
    simp only [↓reduceIte]
    exact pSessB_decl
  · simp only [hch, ↓reduceIte]
    have hdl : declLines p_sessB = pSessBD := pSessB_text.1
    simp only [Decl.ofText, hdl, pSessBD, m1RowDecls_eq, List.cons_append, List.nil_append,
      List.foldl_cons, List.foldl_nil]
    simp only [show ¬ ((0 : Nat) = ch) by omega, ↓reduceIte]

/-- The declarations of `p_sessA`: every field at its default. -/
theorem pSessA_declSess : (∀ c, (Decl.ofText p_sessA).outside c = false) ∧
    (∀ c, (Decl.ofText p_sessA).clearance c = 0) ∧ (∀ d, (Decl.ofText p_sessA).level d = 0) ∧
    (∀ q, (Decl.ofText p_sessA).qlabel q = 0) ∧ (Decl.ofText p_sessA).deterministic = false ∧
    (Decl.ofText p_sessA).faults = none ∧ (∀ q, (Decl.ofText p_sessA).random q = []) ∧
    (Decl.ofText p_sessA).ends = [] ∧ (∀ c, (Decl.ofText p_sessA).terminates c = false) ∧
    (∀ c, (Decl.ofText p_sessA).expected c = none) ∧
    (∀ q, (Decl.ofText p_sessA).privacy q = none) ∧ (∀ q, (Decl.ofText p_sessA).guess q = none) ∧
    (∀ ch, (Decl.ofText p_sessA).protocol ch = none) ∧ (∀ c, (Decl.ofText p_sessA).reach c = none) ∧
    (∀ d, (Decl.ofText p_sessA).share d = none) ∧
    (∀ d, (Decl.ofText p_sessA).budget d = none) ∧ (∀ d, (Decl.ofText p_sessA).memLimit d = none) ∧
    (∀ l, (Decl.ofText p_sessA).holdLimit l = none) ∧
    (Decl.ofText p_sessA).constDuration = none ∧
    (∀ w, (Decl.ofText p_sessA).recover w = true) ∧
    (∀ c ch, (Decl.ofText p_sessA).release c ch = false) ∧
    (∀ d e, (Decl.ofText p_sessA).switches d e = decide (d = e)) ∧
    (∀ c, (Decl.ofText p_sessA).device c = false) ∧ durableOfText p_sessA = none ∧
    (∀ c, domainsOfText p_sessA c = 0) ∧ (∀ q, labelOfText p_sessA q = 0) := by
  have hdl : declLines p_sessA = pSessAD := pSessA_text.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Decl.ofText, hdl, domainsOfText, labelOfText, durableOfText, pSessAD, m1RowDecls_eq,
      List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, List.any_cons,
      List.any_nil, List.all_cons, List.all_nil,
      List.filterMap_cons, List.filterMap_nil, Bool.false_or, Bool.or_false, Bool.false_eq_true,
      ite_false] <;>
    first
      | exact True.intro
      | rfl
      | (intro _; first | exact True.intro | rfl)
      | (intro _ _; first | exact True.intro | rfl)

/-- The declarations of `p_sessB`: every field at its default. -/
theorem pSessB_declSess : (∀ c, (Decl.ofText p_sessB).outside c = false) ∧
    (∀ c, (Decl.ofText p_sessB).clearance c = 0) ∧ (∀ d, (Decl.ofText p_sessB).level d = 0) ∧
    (∀ q, (Decl.ofText p_sessB).qlabel q = 0) ∧ (Decl.ofText p_sessB).deterministic = false ∧
    (Decl.ofText p_sessB).faults = none ∧ (∀ q, (Decl.ofText p_sessB).random q = []) ∧
    (Decl.ofText p_sessB).ends = [] ∧ (∀ c, (Decl.ofText p_sessB).terminates c = false) ∧
    (∀ c, (Decl.ofText p_sessB).expected c = none) ∧
    (∀ q, (Decl.ofText p_sessB).privacy q = none) ∧ (∀ q, (Decl.ofText p_sessB).guess q = none) ∧
    (∀ ch, (Decl.ofText p_sessB).protocol ch = none) ∧ (∀ c, (Decl.ofText p_sessB).reach c = none) ∧
    (∀ d, (Decl.ofText p_sessB).share d = none) ∧
    (∀ d, (Decl.ofText p_sessB).budget d = none) ∧ (∀ d, (Decl.ofText p_sessB).memLimit d = none) ∧
    (∀ l, (Decl.ofText p_sessB).holdLimit l = none) ∧
    (Decl.ofText p_sessB).constDuration = none ∧
    (∀ w, (Decl.ofText p_sessB).recover w = true) ∧
    (∀ c ch, (Decl.ofText p_sessB).release c ch = false) ∧
    (∀ d e, (Decl.ofText p_sessB).switches d e = decide (d = e)) ∧
    (∀ c, (Decl.ofText p_sessB).device c = false) ∧ durableOfText p_sessB = none ∧
    (∀ c, domainsOfText p_sessB c = 0) ∧ (∀ q, labelOfText p_sessB q = 0) := by
  have hdl : declLines p_sessB = pSessBD := pSessB_text.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Decl.ofText, hdl, domainsOfText, labelOfText, durableOfText, pSessBD, m1RowDecls_eq,
      List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, List.any_cons,
      List.any_nil, List.all_cons, List.all_nil,
      List.filterMap_cons, List.filterMap_nil, Bool.false_or, Bool.or_false, Bool.false_eq_true,
      ite_false] <;>
    first
      | exact True.intro
      | rfl
      | (intro _; first | exact True.intro | rfl)
      | (intro _ _; first | exact True.intro | rfl)

/-- The `SessFacts` of `p_sessA` under an `elaborateText` model. -/
theorem sessFacts_p_sessA {M : CodeModel} (hE : M.elaborate = elaborateText) :
    SessFacts M p_sessA pSessAD.length := by
  obtain ⟨hout, hclear, hlevel, hqlab, hdet, hf, hrand, hends, hterm, hexp, hpriv, hguess,
    hproto, hreach, hshare, hbudget, hmem, hhold, hconst, hrecover, hrelease, hswitches,
    hdeviceDecl, -, hdomains, -⟩ := pSessA_declSess
  have hcode := pSessA_code_eq hE
  refine ⟨hcode, pSessA_entry hE, ?_, ?_, ?_, ?_, ?_, fun pc i hi => pSessA_instr_cases hE hi,
    ?_, ?_, hout, hqlab, hproto, hreach, hbudget, hmem, hhold, hrecover, hconst, hdet, hf,
    hrand, hends, hterm, hexp, hpriv, hguess, hshare, hclear, hlevel, hrelease, hswitches,
    hdeviceDecl, hdomains, pSessA_text.2.2.2.2⟩
  · rw [pSessA_instr hE]; rfl
  · rw [pSessA_instr hE]; rfl
  · rw [pSessA_instr hE]; rfl
  · rw [pSessA_instr hE]; rfl
  · rw [pSessA_instr hE]; rfl
  · intro pc hpc
    rw [pSessA_instr hE]
    simp only [show ¬ (pc = pSessAD.length) by omega,
      show ¬ (pc = pSessAD.length + 1) by omega, show ¬ (pc = pSessAD.length + 2) by omega,
      show ¬ (pc = pSessAD.length + 3) by omega, show ¬ (pc = pSessAD.length + 4) by omega,
      ↓reduceIte]
  · intro pc hpc
    rw [pSessA_instr hE]
    simp only [show ¬ (pc = pSessAD.length) by omega,
      show ¬ (pc = pSessAD.length + 1) by omega, show ¬ (pc = pSessAD.length + 2) by omega,
      show ¬ (pc = pSessAD.length + 3) by omega, show ¬ (pc = pSessAD.length + 4) by omega,
      ↓reduceIte]

/-- The `SessFacts` of `p_sessB` under an `elaborateText` model. -/
theorem sessFacts_p_sessB {M : CodeModel} (hE : M.elaborate = elaborateText) :
    SessFacts M p_sessB pSessBD.length := by
  obtain ⟨hout, hclear, hlevel, hqlab, hdet, hf, hrand, hends, hterm, hexp, hpriv, hguess,
    hproto, hreach, hshare, hbudget, hmem, hhold, hconst, hrecover, hrelease, hswitches,
    hdeviceDecl, -, hdomains, -⟩ := pSessB_declSess
  have hcode := pSessB_code_eq hE
  refine ⟨hcode, pSessB_entry hE, ?_, ?_, ?_, ?_, ?_, fun pc i hi => pSessB_instr_cases hE hi,
    ?_, ?_, hout, hqlab, hproto, hreach, hbudget, hmem, hhold, hrecover, hconst, hdet, hf,
    hrand, hends, hterm, hexp, hpriv, hguess, hshare, hclear, hlevel, hrelease, hswitches,
    hdeviceDecl, hdomains, pSessB_text.2.2.2.2⟩
  · rw [pSessB_instr hE]; rfl
  · rw [pSessB_instr hE]; rfl
  · rw [pSessB_instr hE]; rfl
  · rw [pSessB_instr hE]; rfl
  · rw [pSessB_instr hE]; rfl
  · intro pc hpc
    rw [pSessB_instr hE]
    simp only [show ¬ (pc = pSessBD.length) by omega,
      show ¬ (pc = pSessBD.length + 1) by omega, show ¬ (pc = pSessBD.length + 2) by omega,
      show ¬ (pc = pSessBD.length + 3) by omega, show ¬ (pc = pSessBD.length + 4) by omega,
      ↓reduceIte]
  · intro pc hpc
    rw [pSessB_instr hE]
    simp only [show ¬ (pc = pSessBD.length) by omega,
      show ¬ (pc = pSessBD.length + 1) by omega, show ¬ (pc = pSessBD.length + 2) by omega,
      show ¬ (pc = pSessBD.length + 3) by omega, show ¬ (pc = pSessBD.length + 4) by omega,
      ↓reduceIte]

end Gabbro.Core.Goal.M1.Session
