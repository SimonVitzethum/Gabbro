module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The determinism refuter over A (NV:286): a deterministic program declaring one fault,
  which sets register `0` to `1`, stores it through the initial handle, loads it back,
  sends the loaded value and stops. A fault of the environment writing `9` to the loaded
  word between store and load changes the sent payload, while no input differs.

  Finding (NV:286, fault gadget): the last claim does not hold in the current model.
  `Execution.InputAt` counts a read whose `ReadsFrom` source is a `.fault` event as
  data from outside its start, so the fault trace's load is an input carrying value
  `9` while the fault-free trace's load is no input at all; the two input views differ
  at that position (renaming leaves values unchanged), `InputsAgree` fails for the
  pair, and `DeterministicRuns` is not refuted by it. The same applies to any pair of
  traces whose loads read fault-changed words with different values. A refuter for
  NV:286 therefore needs a course difference that is no input in either trace, for
  instance a race between two contexts of the program on one word (each load then
  reads from a program access). The text and traces here are used by NV:312 instead.
-/

/-- The header of the determinism refuter: deterministic, with one fault and no point. -/
def r286D : List DeclLine := [.deterministic, .faults 1 none]

/-- The body of the determinism refuter. -/
def r286S : List Stmt :=
  [.const (.num 0) 1, .store (.num 0) (.num 2) (.num 0) .rlx 0 8 none,
    .load (.num 1) (.num 0) (.num 2) .rlx 0 8,
    .send (.num 0) (.num 1) 0 0 false none, .stop]

/-- The determinism refuter text. -/
def r286 : String := printTextOf r286D r286S

theorem r286_ne : r286D.length + r286S.length ≠ 0 := by
  simp only [r286D, r286S, List.length_cons, List.length_nil]; omega

theorem r286_declPrintable : ∀ d ∈ r286D, DeclPrintable d := by
  intro d hd
  simp only [r286D, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> exact True.intro

theorem r286_textOk : ∀ s ∈ r286S, StmtTextOk s := by
  intro s hs
  simp only [r286S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_store
  · exact stmtTextOk_load
  · exact stmtTextOk_send_none
  · exact stmtTextOk_stop

theorem r286_h54 : ∀ s ∈ r286S, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r286S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_const, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_store, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_load, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_send_none, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_stop, printStmt]; rfl

/-- The declarations of `r286` are well formed. -/
theorem r286_decls : DeclsWellFormed r286 := by
  refine declsWellFormed_printTextOf (ds := r286D) (ss := r286S)
    r286_declPrintable r286_textOk r286_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r286_h54 <;>
    ((repeat intro) <;> simp_all only [r286D, r286S, List.mem_cons, List.not_mem_nil, or_false,
      false_or, reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq,
      DeclLine.deviceBase.injEq, DeclLine.entry.injEq, DeclLine.share.injEq,
      DeclLine.faults.injEq, List.length_cons, List.length_nil,
      exists_false, false_and, and_false, not_false_eq_true, List.filterMap_cons,
      List.filterMap_nil, DeclLine.key, Option.toList_some, List.append_nil, List.nodup_cons,
      List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (try simp only [List.filterMap_nil, List.nodup_nil, List.foldl_nil]) <;>
    (try refine ⟨by omega, fun o h => h.elim⟩)

/-- `r286` is a well-formed text. -/
theorem r286_wellFormed : WellFormedText r286 := by
  refine wellFormedText_printTextOf (ds := r286D) r286_declPrintable r286_textOk
    r286_ne r286_decls rfl ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r286S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      rcases hst with h | ⟨r, h⟩ <;>
      simp only [Stmt.const.injEq, Stmt.store.injEq, Stmt.load.injEq, Stmt.send.injEq,
        Stmt.jump.injEq, Stmt.branch.injEq, reduceCtorEq, or_false] at h
  · intro c l hl
    simp only [r286D, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h | h <;> simp only [DeclLine.faults.injEq,
      DeclLine.entry.injEq, reduceCtorEq] at h

/-- No devices are declared in `r286`. -/
theorem r286_devices : devicesOfText r286 = [] := by
  show devicesOfText (printTextOf r286D r286S) = []
  rw [devicesOfText_printTextOf r286_declPrintable r286_textOk r286_ne]
  simp only [r286D, List.filterMap_cons, List.filterMap_nil, List.append_nil,
    List.foldl_nil]

/-- The instructions of `r286` (its header occupies addresses `0` and `1`). -/
theorem r286_code {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ pc, (M.code r286).instr pc =
      if pc = 2 then some (.const 0 1)
      else if pc = 3 then some (.store 0 2 0 .rlx 0 8 none)
      else if pc = 4 then some (.load 1 0 2 .rlx 0 8)
      else if pc = 5 then some (.send 0 1 0 0 false none)
      else if pc = 6 then some .stop else none := by
  intro pc
  have hcode : (M.code r286) = elaborateText (printTextOf r286D r286S) :=
    code_eq_elaborate hE r286_devices
  rw [hcode]
  by_cases h2 : pc = 2
  · subst h2
    have h := elaborateText_printTextOf_instr (ds := r286D)
      r286_textOk r286_ne (i := 0) (s := .const (.num 0) 1) (by rfl)
    simp only [r286D, List.length_cons, List.length_nil, ↓reduceIte] at h ⊢
    exact h
  · by_cases h3 : pc = 3
    · subst h3
      have h := elaborateText_printTextOf_instr (ds := r286D)
        r286_textOk r286_ne (i := 1) (s := .store (.num 0) (.num 2) (.num 0) .rlx 0 8 none) (by rfl)
      simp only [r286D, List.length_cons, List.length_nil, h2, ↓reduceIte] at h ⊢
      exact h
    · by_cases h4 : pc = 4
      · subst h4
        have h := elaborateText_printTextOf_instr (ds := r286D)
          r286_textOk r286_ne (i := 2) (s := .load (.num 1) (.num 0) (.num 2) .rlx 0 8) (by rfl)
        simp only [r286D, List.length_cons, List.length_nil, h2, h3, ↓reduceIte] at h ⊢
        exact h
      · by_cases h5 : pc = 5
        · subst h5
          have h := elaborateText_printTextOf_instr (ds := r286D)
            r286_textOk r286_ne (i := 3)
            (s := .send (.num 0) (.num 1) 0 0 false none) (by rfl)
          simp only [r286D, List.length_cons, List.length_nil, h2, h3, h4, ↓reduceIte] at h ⊢
          exact h
        · by_cases h6 : pc = 6
          · subst h6
            have h := elaborateText_printTextOf_instr (ds := r286D)
              r286_textOk r286_ne (i := 4) (s := .stop) (by rfl)
            simp only [r286D, List.length_cons, List.length_nil, h2, h3, h4, h5,
              ↓reduceIte] at h ⊢
            exact h
          · have hnone : (elaborateText (printTextOf r286D r286S)).instr pc = none := by
              by_cases hhead : pc < r286D.length
              · exact elaborateText_printTextOf_instr_header r286_textOk r286_ne hhead
              · refine elaborateText_instr_none_ge r286_textOk r286_ne (pc := pc) ?_
                simp only [r286D, r286S, List.length_cons, List.length_nil] at hhead ⊢
                omega
            simp only [h2, h3, h4, h5, h6, ↓reduceIte]
            exact hnone

/-- Every instruction of `r286` is one of its five body forms. -/
theorem r286_code_cases {M : CodeModel} (hE : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hi : (M.code r286).instr pc = some i) :
    (pc = 2 ∧ i = .const 0 1) ∨ (pc = 3 ∧ i = .store 0 2 0 .rlx 0 8 none) ∨
      (pc = 4 ∧ i = .load 1 0 2 .rlx 0 8) ∨ (pc = 5 ∧ i = .send 0 1 0 0 false none) ∨
      (pc = 6 ∧ i = .stop) := by
  rw [r286_code hE] at hi
  by_cases h2 : pc = 2
  · subst h2
    simp only [↓reduceIte, Option.some.injEq] at hi
    exact Or.inl ⟨rfl, hi.symm⟩
  · by_cases h3 : pc = 3
    · subst h3
      simp only [h2, ↓reduceIte, Option.some.injEq] at hi
      exact Or.inr (Or.inl ⟨rfl, hi.symm⟩)
    · by_cases h4 : pc = 4
      · subst h4
        simp only [h2, h3, ↓reduceIte, Option.some.injEq] at hi
        exact Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))
      · by_cases h5 : pc = 5
        · subst h5
          simp only [h2, h3, h4, ↓reduceIte, Option.some.injEq] at hi
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))
        · by_cases h6 : pc = 6
          · subst h6
            simp only [h2, h3, h4, h5, ↓reduceIte, Option.some.injEq] at hi
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hi.symm⟩)))
          · simp only [h2, h3, h4, h5, h6, ↓reduceIte] at hi
            cases hi

/-- `r286` selects only row `7` (it declares its faults). -/
theorem r286_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf r286 = [7] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code r286).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code r286).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code r286).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code r286).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code r286).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩) :=
        r286_code_cases hE hpc <;> cases h1)
  have hct : ¬ ∃ pc r a b, (M.code r286).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩) :=
      r286_code_cases hE hpc <;> cases h1
  have hblindgetd : ((S.osCatalogue (osOfText r286)).map
      fun c => c.io.blind).getD false = false := by
    have hos : osOfText r286 = 0 := by
      show osOfText (printTextOf r286D r286S) = 0
      rw [osOfText_printTextOf r286_declPrintable r286_textOk r286_ne]
      simp only [r286D, List.foldl_cons, List.foldl_nil]
    rw [hos]
    rfl
  have hblind : ¬ ((S.osCatalogue (osOfText r286)).map
      fun c => c.io.blind).getD false = true := by
    rw [hblindgetd]
    exact Bool.false_ne_true
  have hrowsText : rowsOfText r286 = [] := by
    show rowsOfText (printTextOf r286D r286S) = []
    rw [rowsOfText_printTextOf r286_declPrintable r286_textOk r286_ne]
    simp only [r286D, List.filterMap_cons, List.filterMap_nil, List.append_nil]
  have hf : (M.decl r286).faults = some (1, none) := by
    show (Decl.ofText (printTextOf r286D r286S)).faults = some (1, none)
    rw [decl_faults_printTextOf r286_declPrintable r286_textOk r286_ne]
    simp only [r286D, List.foldl_cons, List.foldl_nil]
  have hfne : ¬ (M.decl r286).faults = none := by
    rw [hf]
    intro h
    cases h
  simp only [CodeModel.rowsOf, hrowsText, if_neg hmac, if_neg hct, if_neg hblind,
    if_neg hfne, List.append_nil, List.cons_append, List.nil_append]

/-- Context `0` of `r286` starts at address `2`. -/
theorem r286_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code r286).entry 0 = 2 := by
  have hcode : (M.code r286) = elaborateText (printTextOf r286D r286S) :=
    code_eq_elaborate hE r286_devices
  rw [hcode]
  have h := entry_printTextOf_default (ds := r286D)
    r286_declPrintable r286_textOk r286_ne 0 (by rfl)
  simpa only [r286D, List.length_cons, List.length_nil] using h

/-- Every context of `r286` starts at address `2`. -/
theorem r286_entry_all {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ c, (M.code r286).entry c = 2 := by
  intro c
  have hcode : (M.code r286) = elaborateText (printTextOf r286D r286S) :=
    code_eq_elaborate hE r286_devices
  rw [hcode]
  have h := entry_printTextOf_default (ds := r286D)
    r286_declPrintable r286_textOk r286_ne c (by rfl)
  simpa only [r286D, List.length_cons, List.length_nil] using h

end Gabbro.Core.Goal.M1.RefNamed
