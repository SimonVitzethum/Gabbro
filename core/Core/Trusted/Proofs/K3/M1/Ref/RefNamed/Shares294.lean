module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The shares refuter over A (NV:294): a program declaring a share of `1` for domain
  `0` whose first instruction is a plain constant. At the start state the context
  neither waits (a constant is no waiting instruction) nor synchronises within the
  single step the share allows (its only step there is the constant, with no
  reference step).
-/

/-- The header of the shares refuter: domain `0` has share `1`. -/
def r294D : List DeclLine := [.share 0 1]

/-- Its body: a constant, then back to it. -/
def r294S : List Stmt := [.const (.num 0) 7, .jump 1]

/-- The shares refuter text. -/
def r294 : String := printTextOf r294D r294S

theorem r294_ne : r294D.length + r294S.length ≠ 0 := by
  simp only [r294D, r294S, List.length_cons, List.length_nil]; omega

theorem r294_declPrintable : ∀ d ∈ r294D, DeclPrintable d := by
  intro d hd
  simp only [r294D, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  exact True.intro

theorem r294_textOk : ∀ s ∈ r294S, StmtTextOk s := by
  intro s hs
  simp only [r294S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_jump

theorem r294_h54 : ∀ s ∈ r294S, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r294S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_const, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_jump, printStmt]; rfl

/-- The declarations of `r294` are well formed. -/
theorem r294_decls : DeclsWellFormed r294 := by
  refine declsWellFormed_printTextOf r294_declPrintable r294_textOk r294_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r294_h54 <;>
    ((repeat intro) <;> simp_all only [r294D, r294S, List.mem_cons, List.not_mem_nil, or_false,
      false_or, reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq, DeclLine.deviceBase.injEq,
      DeclLine.entry.injEq, DeclLine.share.injEq, List.length_cons, List.length_nil, exists_false, false_and,
      and_false, not_false_eq_true, List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some,
      List.append_nil, List.nodup_cons, List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (simp only [r294D, List.filterMap_cons, List.filterMap_nil, DeclLine.key,
      Option.toList_some, List.append_nil, List.nodup_cons, List.nodup_nil,
      List.not_mem_nil, not_false_eq_true, and_true])

/-- `r294` is a well-formed text. -/
theorem r294_wellFormed : WellFormedText r294 := by
  refine wellFormedText_printTextOf r294_declPrintable r294_textOk r294_ne r294_decls rfl
    ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r294S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.const.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩
      · simp only [Stmt.jump.injEq] at h
        subst h
        exact Or.inl ⟨by simp only [r294D, List.length_cons, List.length_nil]; omega,
          by simp only [r294D, r294S, List.length_cons, List.length_nil]; omega⟩
      · simp only [Stmt.branch.injEq, reduceCtorEq, or_false] at h
  · intro c l hl
    simp only [r294D, List.mem_cons, List.not_mem_nil, or_false] at hl
    simp only [DeclLine.entry.injEq, reduceCtorEq] at hl

/-- No devices are declared in `r294`. -/
theorem r294_devices : devicesOfText r294 = [] := by
  show devicesOfText (printTextOf r294D r294S) = []
  rw [devicesOfText_printTextOf r294_declPrintable r294_textOk r294_ne]
  rfl

/-- The two instructions of `r294`, at addresses `1` and `2`. -/
theorem r294_code {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ pc, (M.code r294).instr pc =
      if pc = 1 then some (.const 0 7)
      else if pc = 2 then some (.jump 1) else none := by
  intro pc
  have hcode : (M.code r294) = elaborateText (printTextOf r294D r294S) :=
    code_eq_elaborate hE r294_devices
  rw [hcode]
  by_cases h1 : pc = 1
  · subst h1
    have h := elaborateText_printTextOf_instr r294_textOk r294_ne
      (i := 0) (s := .const (.num 0) 7) (by rfl)
    simp only [r294D, List.length_cons, List.length_nil] at h
    simp only [↓reduceIte]
    exact h
  · by_cases h2 : pc = 2
    · subst h2
      have h := elaborateText_printTextOf_instr r294_textOk r294_ne
        (i := 1) (s := .jump 1) (by rfl)
      simp only [r294D, List.length_cons, List.length_nil] at h
      simp only [h1, ↓reduceIte]
      exact h
    · have hnone : (elaborateText (printTextOf r294D r294S)).instr pc = none := by
        by_cases hhead : pc < r294D.length
        · exact elaborateText_printTextOf_instr_header r294_textOk r294_ne hhead
        · refine elaborateText_instr_none_ge r294_textOk r294_ne ?_
          simp only [r294D, r294S, List.length_cons, List.length_nil] at hhead ⊢
          omega
      simp only [h1, h2, ↓reduceIte]
      exact hnone

/-- Every instruction of `r294` is the const or the jump form. -/
theorem r294_code_cases {M : CodeModel} (hE : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hi : (M.code r294).instr pc = some i) :
    (pc = 1 ∧ i = .const 0 7) ∨ (pc = 2 ∧ i = .jump 1) := by
  rw [r294_code hE] at hi
  by_cases h1 : pc = 1
  · subst h1
    simp only [↓reduceIte, Option.some.injEq] at hi
    exact Or.inl ⟨rfl, hi.symm⟩
  · by_cases h2 : pc = 2
    · subst h2
      simp only [h1, ↓reduceIte, Option.some.injEq] at hi
      exact Or.inr ⟨rfl, hi.symm⟩
    · simp only [h1, h2, ↓reduceIte] at hi
      cases hi

/-- `r294` selects rows `7` and `3`. -/
theorem r294_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf r294 = [7, 3] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code r294).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code r294).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code r294).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code r294).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code r294).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := r294_code_cases hE hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code r294).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := r294_code_cases hE hpc <;> cases hcontra
  have hblindgetd : ((S.osCatalogue (osOfText r294)).map
      fun c => c.io.blind).getD false = false := by
    have hos : osOfText r294 = 0 := by
      show osOfText (printTextOf r294D r294S) = 0
      rw [osOfText_printTextOf r294_declPrintable r294_textOk r294_ne]
      rfl
    rw [hos]
    rfl
  have hblind : ¬ ((S.osCatalogue (osOfText r294)).map
      fun c => c.io.blind).getD false = true := by
    rw [hblindgetd]
    exact Bool.false_ne_true
  have hrowsText : rowsOfText r294 = [] := by
    show rowsOfText (printTextOf r294D r294S) = []
    rw [rowsOfText_printTextOf r294_declPrintable r294_textOk r294_ne]
    rfl
  have hf : (M.decl r294).faults = none := by
    show (Decl.ofText (printTextOf r294D r294S)).faults = none
    rw [decl_faults_printTextOf r294_declPrintable r294_textOk r294_ne]
    rfl
  simp only [CodeModel.rowsOf, hrowsText, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf, List.append_nil, List.cons_append, List.nil_append]

/-- A hardware choice satisfying the rows of `r294`. -/
theorem r294_rowsHold {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∃ h, M.rowsHold r294 h ∧ h.cpuFaults = false := by
  obtain ⟨h, hplat, -, hcpuF, -, hblindH, -, -, -, -, -, -, -, -, -, -, hholds⟩ :=
    refHwExists
  refine ⟨h, ⟨?_, hplat, ?_⟩, hcpuF⟩
  · intro i hi
    rw [r294_rowsOf hE] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · have hmem7 : (7 : Nat) ∈ [3, 5, 7, 10, 12, 15] :=
        List.mem_cons_of_mem 3 (List.mem_cons_of_mem 5 List.mem_cons_self)
      exact hholds 7 hmem7
    · have hmem3 : (3 : Nat) ∈ [3, 5, 7, 10, 12, 15] := List.mem_cons_self
      exact hholds 3 hmem3
  · have hos : osOfText r294 = 0 := by
      show osOfText (printTextOf r294D r294S) = 0
      rw [osOfText_printTextOf r294_declPrintable r294_textOk r294_ne]
      rfl
    rw [hblindH, hos]
    rfl

/-- Every context of `r294` starts at address `1`. -/
theorem r294_entry_all {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ c, (M.code r294).entry c = 1 := by
  intro c
  have hcode : (M.code r294) = elaborateText (printTextOf r294D r294S) :=
    code_eq_elaborate hE r294_devices
  rw [hcode]
  have h := entry_printTextOf_default r294_declPrintable r294_textOk r294_ne c (by rfl)
  exact h

/-- NV:294: a refused well-formed text breaking the shares leg over A at its start. -/
theorem k3m1_nv294 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r294 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.cpuFaults = false ∧
      ¬ SharesKept (M.code p) (M.decl p) h (M.init p) (deviceCtx p) := by
  obtain ⟨h, hrows, hcpuF⟩ := r294_rowsHold hE
  refine ⟨r294, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r294_wellFormed, hrows, hcpuF, ?_⟩
  intro hsk
  have hpcAll : ∀ c, ((M.init r294).ctl c).pc = 1 := by
    intro c
    show (Ctl.init (M.code r294) c).pc = 1
    simp only [Ctl.init, r294_entry_all hE c]
  have hcode1 : (M.code r294).instr 1 = some (.const 0 7) := by
    rw [r294_code hE]
    simp only [↓reduceIte]
  have hstarted0 : (M.init r294).ref.started 0 = true := rfl
  have hended0 : (M.init r294).ref.ended 0 = false := rfl
  have hout0 : (M.decl r294).outside 0 = false := by
    show (Decl.ofText (printTextOf r294D r294S)).outside 0 = false
    rw [decl_outside_printTextOf r294_declPrintable r294_textOk r294_ne]
    rfl
  have hdev0 : deviceCtx r294 0 = false := by
    simp only [deviceCtx, r294_devices, List.any_nil]
  have hdom0 : (M.init r294).ref.dom 0 = 0 := by
    show domainsOfText r294 0 = 0
    show domainsOfText (printTextOf r294D r294S) 0 = 0
    rw [domainsOfText_printTextOf r294_declPrintable r294_textOk r294_ne]
    rfl
  have hshare : (M.decl r294).share ((M.init r294).ref.dom 0) = some 1 := by
    rw [hdom0]
    show (Decl.ofText (printTextOf r294D r294S)).share 0 = some 1
    rw [decl_share_printTextOf r294_declPrintable r294_textOk r294_ne]
    rfl
  have hsk1 := hsk.1 [] (M.init r294) 0 1 (ReachesBy.refl _) hstarted0 hout0 hdev0
    hended0 hshare Nat.zero_lt_one
  rcases hsk1 with hw | ⟨es', u', st, v, d, cell, w, rd, t, hreach', hlen, -, hstepf,
    -, -⟩
  · cases hw with
    | answer _ hinstr _ _ _ =>
      rw [hpcAll, hcode1] at hinstr
      simp only [Option.some.injEq, reduceCtorEq] at hinstr
    | lock _ hinstr _ _ =>
      rw [hpcAll, hcode1] at hinstr
      simp only [Option.some.injEq, reduceCtorEq] at hinstr
    | join _ hinstr _ _ =>
      rw [hpcAll, hcode1] at hinstr
      simp only [Option.some.injEq, reduceCtorEq] at hinstr
    | poll _ hinstr _ _ _ _ _ _ _ _ _ =>
      rw [hpcAll, hcode1] at hinstr
      simp only [Option.some.injEq, reduceCtorEq] at hinstr
    | pollAsked _ hinstr _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [hpcAll, hcode1] at hinstr
      simp only [Option.some.injEq, reduceCtorEq] at hinstr
    | preempt _ hinstr _ _ =>
      rw [hpcAll, hcode1] at hinstr
      simp only [Option.some.injEq, reduceCtorEq] at hinstr
  · cases es' with
    | nil =>
      cases hreach' with
      | refl =>
        cases hstepf with
        | act _ _ _ _ hinstrf hexecf =>
          rw [hpcAll, hcode1] at hinstrf
          simp only [Option.some.injEq] at hinstrf
          subst hinstrf
          cases hexecf
    | cons e es'' =>
      simp only [List.length_cons] at hlen
      omega

end Gabbro.Core.Goal.M1.RefNamed
