module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The progresses refuter over A (NV:277): a constant/jump loop. It has a fair infinite
  run in which context `0` acts at every step, but no step is synchronising and the
  context never waits, ends or crashes, so `Progresses` fails on that run.
-/

/-- The body of the progresses refuter: set register `0` to `7`, then back to it. -/
def r277S : List Stmt := [.const (.num 0) 7, .jump 0]

/-- The progresses refuter text (no header). -/
def r277 : String := printTextOf [] r277S

theorem r277_ne : ([] : List DeclLine).length + r277S.length ≠ 0 := by
  simp only [r277S, List.length_cons, List.length_nil]; omega

theorem r277_declPrintable : ∀ d ∈ ([] : List DeclLine), DeclPrintable d :=
  fun d hd => by cases hd

theorem r277_textOk : ∀ s ∈ r277S, StmtTextOk s := by
  intro s hs
  simp only [r277S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_jump

theorem r277_h54 : ∀ s ∈ r277S, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r277S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_const, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_jump, printStmt]; rfl

/-- The declarations of `r277` are well formed (there are none). -/
theorem r277_decls : DeclsWellFormed r277 := by
  refine declsWellFormed_printTextOf (ds := []) (ss := r277S)
    r277_declPrintable r277_textOk r277_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r277_h54 <;>
    ((repeat intro) <;> simp_all only [r277S, List.mem_cons, List.not_mem_nil, or_false, false_or,
      reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq, DeclLine.deviceBase.injEq, DeclLine.entry.injEq,
      DeclLine.share.injEq, List.length_cons, List.length_nil, exists_false, false_and, and_false,
      not_false_eq_true, List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some,
      List.append_nil, List.nodup_cons, List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (simp only [List.filterMap_nil, List.nodup_nil])

/-- `r277` is a well-formed text. -/
theorem r277_wellFormed : WellFormedText r277 := by
  refine wellFormedText_printTextOf (ds := []) r277_declPrintable r277_textOk
    r277_ne r277_decls rfl ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r277S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.const.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩
      · simp only [Stmt.jump.injEq] at h
        subst h
        exact Or.inl ⟨by simp only [List.length_nil]; omega,
          by simp only [r277S, List.length_cons, List.length_nil]; omega⟩
      · simp only [Stmt.branch.injEq, reduceCtorEq, or_false] at h
  · intro c l hl
    cases hl

/-- No devices are declared in `r277`. -/
theorem r277_devices : devicesOfText r277 = [] := by
  show devicesOfText (printTextOf [] r277S) = []
  rw [devicesOfText_printTextOf r277_declPrintable r277_textOk r277_ne]
  rfl

/-- The two instructions of `r277`. -/
theorem r277_code {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ pc, (M.code r277).instr pc =
      if pc = 0 then some (.const 0 7)
      else if pc = 1 then some (.jump 0) else none := by
  intro pc
  have hcode : (M.code r277) = elaborateText (printTextOf [] r277S) :=
    code_eq_elaborate hE r277_devices
  rw [hcode]
  by_cases h0 : pc = 0
  · subst h0
    have h := elaborateText_printTextOf_instr (ds := ([] : List DeclLine))
      r277_textOk r277_ne (i := 0) (s := .const (.num 0) 7) (by rfl)
    simp only [↓reduceIte]
    exact h
  · by_cases h1 : pc = 1
    · subst h1
      have h := elaborateText_printTextOf_instr (ds := ([] : List DeclLine))
        r277_textOk r277_ne (i := 1) (s := .jump 0) (by rfl)
      simp only [h0, ↓reduceIte]
      exact h
    · have hnone := elaborateText_instr_none_ge (ds := ([] : List DeclLine))
        r277_textOk r277_ne (pc := pc) (by simp only [List.length_nil, r277S,
        List.length_cons, List.length_nil]; omega)
      simp only [h0, h1, ↓reduceIte]
      exact hnone

/-- Every instruction of `r277` is the const or the jump form. -/
theorem r277_code_cases {M : CodeModel} (hE : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hi : (M.code r277).instr pc = some i) :
    (pc = 0 ∧ i = .const 0 7) ∨ (pc = 1 ∧ i = .jump 0) := by
  rw [r277_code hE] at hi
  by_cases h0 : pc = 0
  · subst h0
    simp only [↓reduceIte, Option.some.injEq] at hi
    exact Or.inl ⟨rfl, hi.symm⟩
  · by_cases h1 : pc = 1
    · subst h1
      simp only [h0, ↓reduceIte, Option.some.injEq] at hi
      exact Or.inr ⟨rfl, hi.symm⟩
    · simp only [h0, h1, ↓reduceIte] at hi
      cases hi

/-- `r277` selects rows `7` and `3`. -/
theorem r277_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf r277 = [7, 3] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code r277).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code r277).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code r277).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code r277).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code r277).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := r277_code_cases hE hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code r277).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := r277_code_cases hE hpc <;> cases hcontra
  have hblindgetd : ((S.osCatalogue (osOfText r277)).map
      fun c => c.io.blind).getD false = false := by
    have hos : osOfText r277 = 0 := by
      show osOfText (printTextOf [] r277S) = 0
      rw [osOfText_printTextOf r277_declPrintable r277_textOk r277_ne]
      rfl
    rw [hos]
    rfl
  have hblind : ¬ ((S.osCatalogue (osOfText r277)).map
      fun c => c.io.blind).getD false = true := by
    rw [hblindgetd]
    exact Bool.false_ne_true
  have hrowsText : rowsOfText r277 = [] := by
    show rowsOfText (printTextOf [] r277S) = []
    rw [rowsOfText_printTextOf r277_declPrintable r277_textOk r277_ne]
    rfl
  have hf : (M.decl r277).faults = none := by
    show (Decl.ofText (printTextOf [] r277S)).faults = none
    rw [decl_faults_printTextOf r277_declPrintable r277_textOk r277_ne]
    rfl
  simp only [CodeModel.rowsOf, hrowsText, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf, List.append_nil, List.cons_append, List.nil_append]

/-- Context `0` of `r277` starts at address `0`. -/
theorem r277_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code r277).entry 0 = 0 := by
  have hcode : (M.code r277) = elaborateText (printTextOf [] r277S) :=
    code_eq_elaborate hE r277_devices
  rw [hcode]
  have h := entry_printTextOf_default (ds := ([] : List DeclLine))
    r277_declPrintable r277_textOk r277_ne 0 (by rfl)
  simpa only [List.length_nil] using h


end Gabbro.Core.Goal.M1.RefNamed
