module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The mark text for the masked-faults refuter over B (NV:314): it declares a
  fault envelope with detection point `3` and its body marks point `3` and
  jumps back, so every execution of the text — fault-free ones included —
  marks the declared point.
-/

/-- The header of the mark refuter: deterministic, with one fault at point `3`. -/
def r314markD : List DeclLine := [.deterministic, .faults 1 (some 3)]

/-- The body of the mark refuter (its lines are addresses `2` and `3`). -/
def r314markS : List Stmt := [.mark 3, .jump 2]

/-- The mark refuter text. -/
def r314mark : String := printTextOf r314markD r314markS

theorem r314mark_ne : r314markD.length + r314markS.length ≠ 0 := by
  simp only [r314markD, r314markS, List.length_cons, List.length_nil]; omega

theorem r314mark_declPrintable : ∀ d ∈ r314markD, DeclPrintable d := by
  intro d hd
  simp only [r314markD, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> exact True.intro

theorem r314mark_textOk : ∀ s ∈ r314markS, StmtTextOk s := by
  intro s hs
  simp only [r314markS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_mark
  · exact stmtTextOk_jump

theorem r314mark_h54 : ∀ s ∈ r314markS, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r314markS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_mark, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_jump, printStmt]; rfl

/-- The declarations of `r314mark` are well formed. -/
theorem r314mark_decls : DeclsWellFormed r314mark := by
  refine declsWellFormed_printTextOf (ds := r314markD) (ss := r314markS)
    r314mark_declPrintable r314mark_textOk r314mark_ne
    ?_     ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r314mark_h54 <;>
    ((repeat intro) <;> simp_all only [r314markD, r314markS, List.mem_cons, List.not_mem_nil,
      or_false, false_or, reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq,
      DeclLine.deviceBase.injEq, DeclLine.entry.injEq, DeclLine.share.injEq,
      DeclLine.faults.injEq, List.length_cons, List.length_nil, exists_false, false_and,
      and_false, not_false_eq_true, List.filterMap_cons, List.filterMap_nil, DeclLine.key,
      Option.toList_some, List.append_nil, List.nodup_cons, List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (try simp only [List.filterMap_nil, List.nodup_nil, List.foldl_nil]) <;>
    (try refine ⟨by omega, fun o h => by simp only [Option.some.injEq] at h; omega⟩)

/-- `r314mark` is a well-formed text. -/
theorem r314mark_wellFormed : WellFormedText r314mark := by
  refine wellFormedText_printTextOf (ds := r314markD) r314mark_declPrintable r314mark_textOk
    r314mark_ne r314mark_decls ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r314markS, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.mark.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩
      · simp only [Stmt.jump.injEq, reduceCtorEq, or_false] at h
      · simp only [Stmt.jump.injEq] at h
        rw [← h]
        exact Or.inl ⟨by simp only [r314markD, List.length_cons, List.length_nil]; omega,
          by simp only [r314markD, r314markS, List.length_cons, List.length_nil]; omega⟩
  · intro c l hl
    simp only [r314markD, List.mem_cons, List.not_mem_nil, or_false] at hl
    simp only [DeclLine.entry.injEq, DeclLine.faults.injEq, reduceCtorEq, false_or] at hl

/-- No devices are declared in `r314mark`. -/
theorem r314mark_devices : devicesOfText r314mark = [] := by
  show devicesOfText (printTextOf r314markD r314markS) = []
  rw [devicesOfText_printTextOf r314mark_declPrintable r314mark_textOk r314mark_ne]
  simp only [r314markD, List.filterMap_cons, List.filterMap_nil, List.append_nil,
    List.foldl_nil]

/-- The instructions of `r314mark` (its header occupies addresses `0` and `1`). -/
theorem r314mark_code {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ pc, (M.code r314mark).instr pc =
      if pc = 2 then some (.mark 3)
      else if pc = 3 then some (.jump 2) else none := by
  intro pc
  have hcode : (M.code r314mark) = elaborateText (printTextOf r314markD r314markS) :=
    code_eq_elaborate hE r314mark_devices
  rw [hcode]
  by_cases h2 : pc = 2
  · subst h2
    have h := elaborateText_printTextOf_instr (ds := r314markD)
      r314mark_textOk r314mark_ne (i := 0) (s := .mark 3) (by rfl)
    simp only [r314markD, List.length_cons, List.length_nil, ↓reduceIte] at h ⊢
    exact h
  · by_cases h3 : pc = 3
    · subst h3
      have h := elaborateText_printTextOf_instr (ds := r314markD)
        r314mark_textOk r314mark_ne (i := 1) (s := .jump 2) (by rfl)
      simp only [r314markD, List.length_cons, List.length_nil, h2, ↓reduceIte] at h ⊢
      exact h
    · have hnone : (elaborateText (printTextOf r314markD r314markS)).instr pc =
          none := by
        by_cases hhead : pc < r314markD.length
        · exact elaborateText_printTextOf_instr_header r314mark_textOk
            r314mark_ne hhead
        · refine elaborateText_instr_none_ge r314mark_textOk r314mark_ne
            (pc := pc) ?_
          simp only [r314markD, r314markS, List.length_cons,
            List.length_nil] at hhead ⊢
          omega
      simp only [h2, h3, ↓reduceIte]
      exact hnone

/-- Every instruction of `r314mark` is one of its two body forms. -/
theorem r314mark_code_cases {M : CodeModel} (hE : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hi : (M.code r314mark).instr pc = some i) :
    (pc = 2 ∧ i = .mark 3) ∨ (pc = 3 ∧ i = .jump 2) := by
  rw [r314mark_code hE] at hi
  by_cases h2 : pc = 2
  · subst h2
    simp only [↓reduceIte, Option.some.injEq] at hi
    exact Or.inl ⟨rfl, hi.symm⟩
  · by_cases h3 : pc = 3
    · subst h3
      simp only [h2, ↓reduceIte, Option.some.injEq] at hi
      exact Or.inr ⟨rfl, hi.symm⟩
    · simp only [h2, h3, ↓reduceIte] at hi
      cases hi

/-- `r314mark` selects row `7` only (its fault envelope is declared). -/
theorem r314mark_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf r314mark = [7] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code r314mark).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code r314mark).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code r314mark).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code r314mark).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code r314mark).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, h1⟩ | ⟨-, h1⟩) :=
        r314mark_code_cases hE hpc <;> cases h1)
  have hct : ¬ ∃ pc r a b, (M.code r314mark).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, h1⟩ | ⟨-, h1⟩) :=
      r314mark_code_cases hE hpc <;> cases h1
  have hblindgetd : ((S.osCatalogue (osOfText r314mark)).map
      fun c => c.io.blind).getD false = false := by
    have hos : osOfText r314mark = 0 := by
      show osOfText (printTextOf r314markD r314markS) = 0
      rw [osOfText_printTextOf r314mark_declPrintable r314mark_textOk r314mark_ne]
      simp only [r314markD, List.foldl_cons, List.foldl_nil]
    rw [hos]
    rfl
  have hblind : ¬ ((S.osCatalogue (osOfText r314mark)).map
      fun c => c.io.blind).getD false = true := by
    rw [hblindgetd]
    exact Bool.false_ne_true
  have hrowsText : rowsOfText r314mark = [] := by
    show rowsOfText (printTextOf r314markD r314markS) = []
    rw [rowsOfText_printTextOf r314mark_declPrintable r314mark_textOk r314mark_ne]
    simp only [r314markD, List.filterMap_cons, List.filterMap_nil, List.append_nil]
  have hf : (M.decl r314mark).faults = some (1, some 3) := by
    show (Decl.ofText (printTextOf r314markD r314markS)).faults = some (1, some 3)
    rw [decl_faults_printTextOf r314mark_declPrintable r314mark_textOk r314mark_ne]
    simp only [r314markD, List.foldl_cons, List.foldl_nil]
  have hfne : ¬ (M.decl r314mark).faults = none := by
    rw [hf]
    intro h
    cases h
  simp only [CodeModel.rowsOf, hrowsText, if_neg hmac, if_neg hct, if_neg hblind,
    if_neg hfne, List.append_nil, List.cons_append, List.nil_append]

/-- Every context of `r314mark` starts at address `2`. -/
theorem r314mark_entry_all {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ c, (M.code r314mark).entry c = 2 := by
  intro c
  have hcode : (M.code r314mark) = elaborateText (printTextOf r314markD r314markS) :=
    code_eq_elaborate hE r314mark_devices
  rw [hcode]
  have h := entry_printTextOf_default (ds := r314markD)
    r314mark_declPrintable r314mark_textOk r314mark_ne c (by rfl)
  simpa only [r314markD, List.length_cons, List.length_nil] using h

/-- `r314mark` declares no durable region. -/
theorem r314mark_durable_none : durableOfText r314mark = none := by
  show durableOfText (printTextOf r314markD r314markS) = none
  rw [durableOfText_printTextOf r314mark_declPrintable r314mark_textOk r314mark_ne]
  simp only [r314markD, List.foldl_cons, List.foldl_nil]

/-- No context is outside in `r314mark`. -/
theorem r314mark_outside {M : CodeModel} : ∀ c, (M.decl r314mark).outside c = false := by
  intro c
  show (Decl.ofText (printTextOf r314markD r314markS)).outside c = false
  rw [decl_outside_printTextOf r314mark_declPrintable r314mark_textOk r314mark_ne]
  rfl

/-- `r314mark` declares its fault envelope. -/
theorem r314mark_faults {M : CodeModel} :
    (M.decl r314mark).faults = some (1, some 3) := by
  show (Decl.ofText (printTextOf r314markD r314markS)).faults = some (1, some 3)
  rw [decl_faults_printTextOf r314mark_declPrintable r314mark_textOk r314mark_ne]
  simp only [r314markD, List.foldl_cons, List.foldl_nil]

/-- The operating system of `r314mark` is `0`. -/
theorem r314mark_os {M : CodeModel} : osOfText r314mark = 0 := by
  show osOfText (printTextOf r314markD r314markS) = 0
  rw [osOfText_printTextOf r314mark_declPrintable r314mark_textOk r314mark_ne]
  simp only [r314markD, List.foldl_cons, List.foldl_nil]

/-- Every context of `r314mark` starts in domain `0`. -/
theorem r314mark_domains {M : CodeModel} : ∀ c, M.initDom r314mark c = 0 := by
  intro c
  show domainsOfText (printTextOf r314markD r314markS) c = 0
  rw [domainsOfText_printTextOf r314mark_declPrintable r314mark_textOk r314mark_ne]
  simp only [r314markD, List.foldl_cons, List.foldl_nil]

end Gabbro.Core.Goal.M1.RefNamed
