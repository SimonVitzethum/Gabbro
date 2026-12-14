module

public import Core.Trusted.Proofs.K3.M1.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The probabilistic refuter texts over A (NV:290): a constant/jump loop declaring
  exactly one of the probabilistic bounds of kind `0` (`ends`), `1` (`terminates`)
  or `2` (`expected`), and no other probabilistic bound.
-/

/-- The shared body: set register `0` to `7`, then jump back to it (address `1`). -/
def r290S : List Stmt := [.const (.num 0) 7, .jump 1]

/-- The `ends` header of kind `0`. -/
def r290eD : List DeclLine := [.ends 0 10 1 2]

/-- The `ends` refuter text. -/
def r290e : String := printTextOf r290eD r290S

/-- The `terminates` header of kind `1`. -/
def r290tD : List DeclLine := [.terminates 0]

/-- The `terminates` refuter text. -/
def r290t : String := printTextOf r290tD r290S

/-- The `expected` header of kind `2`. -/
def r290xD : List DeclLine := [.expected 0 1]

/-- The `expected` refuter text. -/
def r290x : String := printTextOf r290xD r290S

theorem r290_textOk : ∀ s ∈ r290S, StmtTextOk s := by
  intro s hs
  simp only [r290S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_jump

theorem r290_h54 : ∀ s ∈ r290S, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r290S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_const, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_jump, printStmt]; rfl

theorem r290e_ne : r290eD.length + r290S.length ≠ 0 := by
  simp only [r290eD, r290S, List.length_cons, List.length_nil]; omega

theorem r290e_declPrintable : ∀ d ∈ r290eD, DeclPrintable d := by
  intro d hd
  simp only [r290eD, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  exact True.intro

theorem r290e_decls : DeclsWellFormed r290e := by
  refine declsWellFormed_printTextOf r290e_declPrintable r290_textOk r290e_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r290_h54 <;>
    ((repeat intro) <;> simp_all only [r290eD, r290S, List.mem_cons, List.not_mem_nil, or_false,
      false_or, reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq, DeclLine.deviceBase.injEq,
      DeclLine.entry.injEq, DeclLine.share.injEq, DeclLine.faults.injEq, DeclLine.ends.injEq,
      List.length_cons, List.length_nil, exists_false, false_and, and_false, not_false_eq_true,
      List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some,
      List.append_nil, List.nodup_cons, List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (try simp only [List.filterMap_nil, List.nodup_nil, List.foldl_nil]) <;>
    (try refine ⟨by omega, fun o h => h.elim⟩)

theorem r290e_wellFormed : WellFormedText r290e := by
  refine wellFormedText_printTextOf r290e_declPrintable r290_textOk r290e_ne r290e_decls ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r290S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.const.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩
      · simp only [Stmt.jump.injEq] at h
        subst h
        exact Or.inl ⟨by simp only [r290eD, List.length_cons, List.length_nil]; omega,
          by simp only [r290eD, r290S, List.length_cons, List.length_nil]; omega⟩
      · simp only [Stmt.branch.injEq, reduceCtorEq, or_false] at h
  · intro c l hl
    simp only [r290eD, List.mem_cons, List.not_mem_nil, or_false, DeclLine.entry.injEq,
      reduceCtorEq, false_and] at hl

theorem r290e_devices : devicesOfText r290e = [] := by
  show devicesOfText (printTextOf r290eD r290S) = []
  rw [devicesOfText_printTextOf r290e_declPrintable r290_textOk r290e_ne]
  simp only [r290eD, List.filterMap_cons, List.filterMap_nil, List.append_nil,
    List.foldl_nil]

theorem r290e_code {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ pc, (M.code r290e).instr pc =
      if pc = 1 then some (.const 0 7)
      else if pc = 2 then some (.jump 1) else none := by
  intro pc
  have hcode : (M.code r290e) = elaborateText (printTextOf r290eD r290S) :=
    code_eq_elaborate hE r290e_devices
  rw [hcode]
  by_cases h1 : pc = 1
  · subst h1
    have h := elaborateText_printTextOf_instr (ds := r290eD)
      r290_textOk r290e_ne (i := 0) (s := .const (.num 0) 7) (by rfl)
    simp only [r290eD, List.length_cons, List.length_nil, ↓reduceIte] at h ⊢
    exact h
  · by_cases h2 : pc = 2
    · subst h2
      have h := elaborateText_printTextOf_instr (ds := r290eD)
        r290_textOk r290e_ne (i := 1) (s := .jump 1) (by rfl)
      simp only [r290eD, List.length_cons, List.length_nil, h1, ↓reduceIte] at h ⊢
      exact h
    · by_cases h0 : pc = 0
      · subst h0
        have hhead := elaborateText_printTextOf_instr_header (ds := r290eD)
          r290_textOk r290e_ne (j := 0) (by show (0 : Nat) < 1; omega)
        simp only [h1, h2, ↓reduceIte]
        exact hhead
      · have hnone := elaborateText_instr_none_ge (ds := r290eD)
          r290_textOk r290e_ne (pc := pc) (by
            show 3 ≤ pc; omega)
        simp only [h1, h2, ↓reduceIte]
        exact hnone

theorem r290e_code_cases {M : CodeModel} (hE : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hi : (M.code r290e).instr pc = some i) :
    (pc = 1 ∧ i = .const 0 7) ∨ (pc = 2 ∧ i = .jump 1) := by
  rw [r290e_code hE] at hi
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

theorem r290e_faults_none {M : CodeModel} : (M.decl r290e).faults = none := by
  show (Decl.ofText (printTextOf r290eD r290S)).faults = none
  rw [decl_faults_printTextOf r290e_declPrintable r290_textOk r290e_ne]
  simp only [r290eD, List.foldl_cons, List.foldl_nil]

theorem r290e_outside {M : CodeModel} : ∀ c, (M.decl r290e).outside c = false := by
  intro c
  show (Decl.ofText (printTextOf r290eD r290S)).outside c = false
  rw [decl_outside_printTextOf r290e_declPrintable r290_textOk r290e_ne]
  rfl

theorem r290e_os {M : CodeModel} : osOfText r290e = 0 := by
  show osOfText (printTextOf r290eD r290S) = 0
  rw [osOfText_printTextOf r290e_declPrintable r290_textOk r290e_ne]
  simp only [r290eD, List.foldl_cons, List.foldl_nil]

theorem r290e_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf r290e = [7, 3] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code r290e).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code r290e).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code r290e).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code r290e).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code r290e).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := r290e_code_cases hE hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code r290e).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := r290e_code_cases hE hpc <;> cases hcontra
  have hblindgetd : ((S.osCatalogue (osOfText r290e)).map
      fun c => c.io.blind).getD false = false := by
    rw [r290e_os (M := M)]
    rfl
  have hblind : ¬ ((S.osCatalogue (osOfText r290e)).map
      fun c => c.io.blind).getD false = true := by
    rw [hblindgetd]
    exact Bool.false_ne_true
  have hrowsText : rowsOfText r290e = [] := by
    show rowsOfText (printTextOf r290eD r290S) = []
    rw [rowsOfText_printTextOf r290e_declPrintable r290_textOk r290e_ne]
    simp only [r290eD, List.filterMap_cons, List.filterMap_nil, List.append_nil,
      List.foldl_nil]
  simp only [CodeModel.rowsOf, hrowsText, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos (r290e_faults_none (M := M)), List.append_nil, List.cons_append, List.nil_append]

theorem r290e_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code r290e).entry 0 = 1 := by
  have hcode : (M.code r290e) = elaborateText (printTextOf r290eD r290S) :=
    code_eq_elaborate hE r290e_devices
  rw [hcode]
  have h := entry_printTextOf_default (ds := r290eD)
    r290e_declPrintable r290_textOk r290e_ne 0 (by rfl)
  simpa only [r290eD, List.length_cons, List.length_nil] using h

theorem r290t_ne : r290tD.length + r290S.length ≠ 0 := by
  simp only [r290tD, r290S, List.length_cons, List.length_nil]; omega

theorem r290t_declPrintable : ∀ d ∈ r290tD, DeclPrintable d := by
  intro d hd
  simp only [r290tD, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  exact True.intro

theorem r290t_decls : DeclsWellFormed r290t := by
  refine declsWellFormed_printTextOf r290t_declPrintable r290_textOk r290t_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r290_h54 <;>
    ((repeat intro) <;> simp_all only [r290tD, r290S, List.mem_cons, List.not_mem_nil, or_false,
      false_or, reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq, DeclLine.deviceBase.injEq,
      DeclLine.entry.injEq, DeclLine.share.injEq, DeclLine.faults.injEq, DeclLine.terminates.injEq,
      List.length_cons, List.length_nil, exists_false, false_and, and_false, not_false_eq_true,
      List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some,
      List.append_nil, List.nodup_cons, List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (try simp only [List.filterMap_nil, List.nodup_nil, List.foldl_nil]) <;>
    (try refine ⟨by omega, fun o h => h.elim⟩)

theorem r290t_wellFormed : WellFormedText r290t := by
  refine wellFormedText_printTextOf r290t_declPrintable r290_textOk r290t_ne r290t_decls ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r290S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.const.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩
      · simp only [Stmt.jump.injEq] at h
        subst h
        exact Or.inl ⟨by simp only [r290tD, List.length_cons, List.length_nil]; omega,
          by simp only [r290tD, r290S, List.length_cons, List.length_nil]; omega⟩
      · simp only [Stmt.branch.injEq, reduceCtorEq, or_false] at h
  · intro c l hl
    simp only [r290tD, List.mem_cons, List.not_mem_nil, or_false, DeclLine.entry.injEq,
      reduceCtorEq, false_and] at hl

theorem r290t_devices : devicesOfText r290t = [] := by
  show devicesOfText (printTextOf r290tD r290S) = []
  rw [devicesOfText_printTextOf r290t_declPrintable r290_textOk r290t_ne]
  simp only [r290tD, List.filterMap_cons, List.filterMap_nil, List.append_nil,
    List.foldl_nil]

theorem r290t_code {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ pc, (M.code r290t).instr pc =
      if pc = 1 then some (.const 0 7)
      else if pc = 2 then some (.jump 1) else none := by
  intro pc
  have hcode : (M.code r290t) = elaborateText (printTextOf r290tD r290S) :=
    code_eq_elaborate hE r290t_devices
  rw [hcode]
  by_cases h1 : pc = 1
  · subst h1
    have h := elaborateText_printTextOf_instr (ds := r290tD)
      r290_textOk r290t_ne (i := 0) (s := .const (.num 0) 7) (by rfl)
    simp only [r290tD, List.length_cons, List.length_nil, ↓reduceIte] at h ⊢
    exact h
  · by_cases h2 : pc = 2
    · subst h2
      have h := elaborateText_printTextOf_instr (ds := r290tD)
        r290_textOk r290t_ne (i := 1) (s := .jump 1) (by rfl)
      simp only [r290tD, List.length_cons, List.length_nil, h1, ↓reduceIte] at h ⊢
      exact h
    · by_cases h0 : pc = 0
      · subst h0
        have hhead := elaborateText_printTextOf_instr_header (ds := r290tD)
          r290_textOk r290t_ne (j := 0) (by show (0 : Nat) < 1; omega)
        simp only [h1, h2, ↓reduceIte]
        exact hhead
      · have hnone := elaborateText_instr_none_ge (ds := r290tD)
          r290_textOk r290t_ne (pc := pc) (by
            show 3 ≤ pc; omega)
        simp only [h1, h2, ↓reduceIte]
        exact hnone

theorem r290t_code_cases {M : CodeModel} (hE : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hi : (M.code r290t).instr pc = some i) :
    (pc = 1 ∧ i = .const 0 7) ∨ (pc = 2 ∧ i = .jump 1) := by
  rw [r290t_code hE] at hi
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

theorem r290t_faults_none {M : CodeModel} : (M.decl r290t).faults = none := by
  show (Decl.ofText (printTextOf r290tD r290S)).faults = none
  rw [decl_faults_printTextOf r290t_declPrintable r290_textOk r290t_ne]
  simp only [r290tD, List.foldl_cons, List.foldl_nil]

theorem r290t_outside {M : CodeModel} : ∀ c, (M.decl r290t).outside c = false := by
  intro c
  show (Decl.ofText (printTextOf r290tD r290S)).outside c = false
  rw [decl_outside_printTextOf r290t_declPrintable r290_textOk r290t_ne]
  rfl

theorem r290t_os {M : CodeModel} : osOfText r290t = 0 := by
  show osOfText (printTextOf r290tD r290S) = 0
  rw [osOfText_printTextOf r290t_declPrintable r290_textOk r290t_ne]
  simp only [r290tD, List.foldl_cons, List.foldl_nil]

theorem r290t_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf r290t = [7, 3] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code r290t).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code r290t).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code r290t).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code r290t).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code r290t).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := r290t_code_cases hE hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code r290t).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := r290t_code_cases hE hpc <;> cases hcontra
  have hblindgetd : ((S.osCatalogue (osOfText r290t)).map
      fun c => c.io.blind).getD false = false := by
    rw [r290t_os (M := M)]
    rfl
  have hblind : ¬ ((S.osCatalogue (osOfText r290t)).map
      fun c => c.io.blind).getD false = true := by
    rw [hblindgetd]
    exact Bool.false_ne_true
  have hrowsText : rowsOfText r290t = [] := by
    show rowsOfText (printTextOf r290tD r290S) = []
    rw [rowsOfText_printTextOf r290t_declPrintable r290_textOk r290t_ne]
    simp only [r290tD, List.filterMap_cons, List.filterMap_nil, List.append_nil,
      List.foldl_nil]
  simp only [CodeModel.rowsOf, hrowsText, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos (r290t_faults_none (M := M)), List.append_nil, List.cons_append, List.nil_append]

theorem r290t_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code r290t).entry 0 = 1 := by
  have hcode : (M.code r290t) = elaborateText (printTextOf r290tD r290S) :=
    code_eq_elaborate hE r290t_devices
  rw [hcode]
  have h := entry_printTextOf_default (ds := r290tD)
    r290t_declPrintable r290_textOk r290t_ne 0 (by rfl)
  simpa only [r290tD, List.length_cons, List.length_nil] using h

theorem r290x_ne : r290xD.length + r290S.length ≠ 0 := by
  simp only [r290xD, r290S, List.length_cons, List.length_nil]; omega

theorem r290x_declPrintable : ∀ d ∈ r290xD, DeclPrintable d := by
  intro d hd
  simp only [r290xD, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  exact True.intro

theorem r290x_decls : DeclsWellFormed r290x := by
  refine declsWellFormed_printTextOf r290x_declPrintable r290_textOk r290x_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r290_h54 <;>
    ((repeat intro) <;> simp_all only [r290xD, r290S, List.mem_cons, List.not_mem_nil, or_false,
      false_or, reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq, DeclLine.deviceBase.injEq,
      DeclLine.entry.injEq, DeclLine.share.injEq, DeclLine.faults.injEq, DeclLine.expected.injEq,
      List.length_cons, List.length_nil, exists_false, false_and, and_false, not_false_eq_true,
      List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some,
      List.append_nil, List.nodup_cons, List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (try simp only [List.filterMap_nil, List.nodup_nil, List.foldl_nil]) <;>
    (try refine ⟨by omega, fun o h => h.elim⟩)

theorem r290x_wellFormed : WellFormedText r290x := by
  refine wellFormedText_printTextOf r290x_declPrintable r290_textOk r290x_ne r290x_decls ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r290S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.const.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩
      · simp only [Stmt.jump.injEq] at h
        subst h
        exact Or.inl ⟨by simp only [r290xD, List.length_cons, List.length_nil]; omega,
          by simp only [r290xD, r290S, List.length_cons, List.length_nil]; omega⟩
      · simp only [Stmt.branch.injEq, reduceCtorEq, or_false] at h
  · intro c l hl
    simp only [r290xD, List.mem_cons, List.not_mem_nil, or_false, DeclLine.entry.injEq,
      reduceCtorEq, false_and] at hl

theorem r290x_devices : devicesOfText r290x = [] := by
  show devicesOfText (printTextOf r290xD r290S) = []
  rw [devicesOfText_printTextOf r290x_declPrintable r290_textOk r290x_ne]
  simp only [r290xD, List.filterMap_cons, List.filterMap_nil, List.append_nil,
    List.foldl_nil]

theorem r290x_code {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ pc, (M.code r290x).instr pc =
      if pc = 1 then some (.const 0 7)
      else if pc = 2 then some (.jump 1) else none := by
  intro pc
  have hcode : (M.code r290x) = elaborateText (printTextOf r290xD r290S) :=
    code_eq_elaborate hE r290x_devices
  rw [hcode]
  by_cases h1 : pc = 1
  · subst h1
    have h := elaborateText_printTextOf_instr (ds := r290xD)
      r290_textOk r290x_ne (i := 0) (s := .const (.num 0) 7) (by rfl)
    simp only [r290xD, List.length_cons, List.length_nil, ↓reduceIte] at h ⊢
    exact h
  · by_cases h2 : pc = 2
    · subst h2
      have h := elaborateText_printTextOf_instr (ds := r290xD)
        r290_textOk r290x_ne (i := 1) (s := .jump 1) (by rfl)
      simp only [r290xD, List.length_cons, List.length_nil, h1, ↓reduceIte] at h ⊢
      exact h
    · by_cases h0 : pc = 0
      · subst h0
        have hhead := elaborateText_printTextOf_instr_header (ds := r290xD)
          r290_textOk r290x_ne (j := 0) (by show (0 : Nat) < 1; omega)
        simp only [h1, h2, ↓reduceIte]
        exact hhead
      · have hnone := elaborateText_instr_none_ge (ds := r290xD)
          r290_textOk r290x_ne (pc := pc) (by
            show 3 ≤ pc; omega)
        simp only [h1, h2, ↓reduceIte]
        exact hnone

theorem r290x_code_cases {M : CodeModel} (hE : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hi : (M.code r290x).instr pc = some i) :
    (pc = 1 ∧ i = .const 0 7) ∨ (pc = 2 ∧ i = .jump 1) := by
  rw [r290x_code hE] at hi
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

theorem r290x_faults_none {M : CodeModel} : (M.decl r290x).faults = none := by
  show (Decl.ofText (printTextOf r290xD r290S)).faults = none
  rw [decl_faults_printTextOf r290x_declPrintable r290_textOk r290x_ne]
  simp only [r290xD, List.foldl_cons, List.foldl_nil]

theorem r290x_outside {M : CodeModel} : ∀ c, (M.decl r290x).outside c = false := by
  intro c
  show (Decl.ofText (printTextOf r290xD r290S)).outside c = false
  rw [decl_outside_printTextOf r290x_declPrintable r290_textOk r290x_ne]
  rfl

theorem r290x_os {M : CodeModel} : osOfText r290x = 0 := by
  show osOfText (printTextOf r290xD r290S) = 0
  rw [osOfText_printTextOf r290x_declPrintable r290_textOk r290x_ne]
  simp only [r290xD, List.foldl_cons, List.foldl_nil]

theorem r290x_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf r290x = [7, 3] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code r290x).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code r290x).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code r290x).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code r290x).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code r290x).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := r290x_code_cases hE hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code r290x).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := r290x_code_cases hE hpc <;> cases hcontra
  have hblindgetd : ((S.osCatalogue (osOfText r290x)).map
      fun c => c.io.blind).getD false = false := by
    rw [r290x_os (M := M)]
    rfl
  have hblind : ¬ ((S.osCatalogue (osOfText r290x)).map
      fun c => c.io.blind).getD false = true := by
    rw [hblindgetd]
    exact Bool.false_ne_true
  have hrowsText : rowsOfText r290x = [] := by
    show rowsOfText (printTextOf r290xD r290S) = []
    rw [rowsOfText_printTextOf r290x_declPrintable r290_textOk r290x_ne]
    simp only [r290xD, List.filterMap_cons, List.filterMap_nil, List.append_nil,
      List.foldl_nil]
  simp only [CodeModel.rowsOf, hrowsText, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos (r290x_faults_none (M := M)), List.append_nil, List.cons_append, List.nil_append]

theorem r290x_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code r290x).entry 0 = 1 := by
  have hcode : (M.code r290x) = elaborateText (printTextOf r290xD r290S) :=
    code_eq_elaborate hE r290x_devices
  rw [hcode]
  have h := entry_printTextOf_default (ds := r290xD)
    r290x_declPrintable r290_textOk r290x_ne 0 (by rfl)
  simpa only [r290xD, List.length_cons, List.length_nil] using h

end Gabbro.Core.Goal.M1.RefNamed
