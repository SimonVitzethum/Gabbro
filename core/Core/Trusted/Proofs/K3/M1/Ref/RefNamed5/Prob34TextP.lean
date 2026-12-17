module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The privacy refuter text for NV:290/292 kind `3`: the shared ask/take/payload/
  send body, declaring a privacy bound on question `0` only (parameters `(4, 2)`)
  and label `1` for its answers, where the body instructions sit at addresses
  `2` to `6`. The guessing refuter of kind `4` follows in `Prob34TextG`.
-/

/-- The shared body: ask question `0`, take its answer, read the payload into
    register `2`, send it, and jump back to the send. -/
def r34S : List Stmt :=
  [.ask (.num 0), .take (.num 1) (.num 0), .msgPayload (.num 2) (.num 1),
    .send (.num 0) (.num 2) 0 0 false none, .jump 5]

/-- The privacy header: a privacy bound `(4, 2)` on question `0`, answers there
    labelled `1`. -/
def r34pD : List DeclLine := [.privacy 0 4 2, .label 0 1]

/-- The privacy refuter text. -/
def r34p : String := printTextOf r34pD r34S

theorem r34_textOk : ∀ s ∈ r34S, StmtTextOk s := by
  intro s hs
  simp only [r34S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_ask
  · exact stmtTextOk_take
  · exact stmtTextOk_msgPayload
  · exact stmtTextOk_send_none
  · exact stmtTextOk_jump

theorem r34_h54 : ∀ s ∈ r34S, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r34S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_ask, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_take, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_msgPayload, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_send_none, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_jump, printStmt]; rfl

theorem r34p_ne : r34pD.length + r34S.length ≠ 0 := by
  simp only [r34pD, r34S, List.length_cons, List.length_nil]; omega

theorem r34p_declPrintable : ∀ d ∈ r34pD, DeclPrintable d := by
  intro d hd
  simp only [r34pD, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact True.intro
  · exact True.intro

theorem r34p_labelOfText0 : labelOfText r34p 0 = 1 := by
  show labelOfText (printTextOf r34pD r34S) 0 = 1
  simp only [labelOfText, declLines_printTextOf r34p_declPrintable r34_textOk r34p_ne]
  simp only [r34pD, List.foldl_cons, List.foldl_nil, ↓reduceIte]

theorem r34p_decls : DeclsWellFormed r34p := by
  refine declsWellFormed_printTextOf r34p_declPrintable r34_textOk r34p_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r34_h54 <;>
    ((repeat intro) <;> simp_all only [r34pD, r34S, List.mem_cons, List.not_mem_nil, or_false,
      false_or, reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq, DeclLine.deviceBase.injEq,
      DeclLine.entry.injEq, DeclLine.share.injEq, DeclLine.faults.injEq, DeclLine.privacy.injEq,
      DeclLine.label.injEq, List.length_cons, List.length_nil, exists_false, false_and,
      and_false, not_false_eq_true, List.filterMap_cons, List.filterMap_nil, DeclLine.key,
      Option.toList_some, List.append_nil, List.nodup_cons, List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (try simp only [List.filterMap_nil, List.nodup_nil, List.foldl_nil]) <;>
    (try refine ⟨by omega, fun o h => h.elim⟩)
  · intro h
    simp only [Prod.mk.injEq] at h
    omega
  · obtain ⟨hq0, -, -⟩ := (by assumption : _ ∧ _ ∧ _)
    subst hq0
    have hlab : labelOfText (printTextOf [DeclLine.privacy 0 4 2, DeclLine.label 0 1]
        [.ask (.num 0), .take (.num 1) (.num 0), .msgPayload (.num 2) (.num 1),
          .send (.num 0) (.num 2) 0 0 false none, .jump 5]) 0 = 1 := r34p_labelOfText0
    simp_all only [hlab, Flows, show ((1 : Nat) &&& 0) = 0 from rfl, reduceCtorEq]

theorem r34p_wellFormed : WellFormedText r34p := by
  refine wellFormedText_printTextOf r34p_declPrintable r34_textOk r34p_ne r34p_decls rfl ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r34S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.ask.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.take.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.msgPayload.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.send.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩
      · simp only [Stmt.jump.injEq] at h
        subst h
        exact Or.inl ⟨by simp only [r34pD, List.length_cons, List.length_nil]; omega,
          by simp only [r34pD, r34S, List.length_cons, List.length_nil]; omega⟩
      · simp only [Stmt.branch.injEq, reduceCtorEq, or_false] at h
  · intro c l hl
    simp only [r34pD, List.mem_cons, List.not_mem_nil, or_false] at hl
    simp only [DeclLine.entry.injEq, reduceCtorEq, false_and, false_or] at hl

theorem r34p_devices : devicesOfText r34p = [] := by
  show devicesOfText (printTextOf r34pD r34S) = []
  rw [devicesOfText_printTextOf r34p_declPrintable r34_textOk r34p_ne]
  simp only [r34pD, List.filterMap_cons, List.filterMap_nil, List.append_nil,
    List.foldl_nil]

theorem r34p_code {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ pc, (M.code r34p).instr pc =
      if pc = 2 then some (.ask 0)
      else if pc = 3 then some (.take 1 0)
      else if pc = 4 then some (.msgPayload 2 1)
      else if pc = 5 then some (.send 0 2 0 0 false none)
      else if pc = 6 then some (.jump 5) else none := by
  intro pc
  have hcode : (M.code r34p) = elaborateText (printTextOf r34pD r34S) :=
    code_eq_elaborate hE r34p_devices
  rw [hcode]
  by_cases h2 : pc = 2
  · subst h2
    have h := elaborateText_printTextOf_instr (ds := r34pD)
      r34_textOk r34p_ne (i := 0) (s := .ask (.num 0)) (by rfl)
    simp only [r34pD, List.length_cons, List.length_nil, ↓reduceIte] at h ⊢
    exact h
  · by_cases h3 : pc = 3
    · subst h3
      have h := elaborateText_printTextOf_instr (ds := r34pD)
        r34_textOk r34p_ne (i := 1) (s := .take (.num 1) (.num 0)) (by rfl)
      simp only [r34pD, List.length_cons, List.length_nil, h2, ↓reduceIte] at h ⊢
      exact h
    · by_cases h4 : pc = 4
      · subst h4
        have h := elaborateText_printTextOf_instr (ds := r34pD)
          r34_textOk r34p_ne (i := 2) (s := .msgPayload (.num 2) (.num 1)) (by rfl)
        simp only [r34pD, List.length_cons, List.length_nil, h2, h3, ↓reduceIte] at h ⊢
        exact h
      · by_cases h5 : pc = 5
        · subst h5
          have h := elaborateText_printTextOf_instr (ds := r34pD)
            r34_textOk r34p_ne (i := 3) (s := .send (.num 0) (.num 2) 0 0 false none) (by rfl)
          simp only [r34pD, List.length_cons, List.length_nil, h2, h3, h4, ↓reduceIte] at h ⊢
          exact h
        · by_cases h6 : pc = 6
          · subst h6
            have h := elaborateText_printTextOf_instr (ds := r34pD)
              r34_textOk r34p_ne (i := 4) (s := .jump 5) (by rfl)
            simp only [r34pD, List.length_cons, List.length_nil, h2, h3, h4, h5,
              ↓reduceIte] at h ⊢
            exact h
          · by_cases hlt : pc < 2
            · have hhead := elaborateText_printTextOf_instr_header (ds := r34pD)
                r34_textOk r34p_ne (j := pc) (by
                  show pc < 2; exact hlt)
              simp only [h2, h3, h4, h5, h6, ↓reduceIte]
              exact hhead
            · have hnone := elaborateText_instr_none_ge (ds := r34pD)
                r34_textOk r34p_ne (pc := pc) (by
                  show 7 ≤ pc; omega)
              simp only [h2, h3, h4, h5, h6, ↓reduceIte]
              exact hnone

theorem r34p_code_cases {M : CodeModel} (hE : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hi : (M.code r34p).instr pc = some i) :
    (pc = 2 ∧ i = .ask 0) ∨ (pc = 3 ∧ i = .take 1 0) ∨
    (pc = 4 ∧ i = .msgPayload 2 1) ∨ (pc = 5 ∧ i = .send 0 2 0 0 false none) ∨
    (pc = 6 ∧ i = .jump 5) := by
  rw [r34p_code hE] at hi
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

theorem r34p_faults_none {M : CodeModel} : (M.decl r34p).faults = none := by
  show (Decl.ofText (printTextOf r34pD r34S)).faults = none
  rw [decl_faults_printTextOf r34p_declPrintable r34_textOk r34p_ne]
  simp only [r34pD, List.foldl_cons, List.foldl_nil]

theorem r34p_outside {M : CodeModel} : ∀ c, (M.decl r34p).outside c = false := by
  intro c
  show (Decl.ofText (printTextOf r34pD r34S)).outside c = false
  rw [decl_outside_printTextOf r34p_declPrintable r34_textOk r34p_ne]
  rfl

theorem r34p_os {M : CodeModel} : osOfText r34p = 0 := by
  show osOfText (printTextOf r34pD r34S) = 0
  rw [osOfText_printTextOf r34p_declPrintable r34_textOk r34p_ne]
  simp only [r34pD, List.foldl_cons, List.foldl_nil]

theorem r34p_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf r34p = [7, 3] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code r34p).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code r34p).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code r34p).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code r34p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code r34p).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) :=
        r34p_code_cases hE hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code r34p).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) :=
      r34p_code_cases hE hpc <;> cases hcontra
  have hblindgetd : ((S.osCatalogue (osOfText r34p)).map
      fun c => c.io.blind).getD false = false := by
    rw [r34p_os (M := M)]
    rfl
  have hblind : ¬ ((S.osCatalogue (osOfText r34p)).map
      fun c => c.io.blind).getD false = true := by
    rw [hblindgetd]
    exact Bool.false_ne_true
  have hrowsText : rowsOfText r34p = [] := by
    show rowsOfText (printTextOf r34pD r34S) = []
    rw [rowsOfText_printTextOf r34p_declPrintable r34_textOk r34p_ne]
    simp only [r34pD, List.filterMap_cons, List.filterMap_nil, List.append_nil,
      List.foldl_nil]
  simp only [CodeModel.rowsOf, hrowsText, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos (r34p_faults_none (M := M)), List.append_nil, List.cons_append, List.nil_append]

theorem r34p_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ c, (M.code r34p).entry c = 2 := by
  intro c
  have hcode : (M.code r34p) = elaborateText (printTextOf r34pD r34S) :=
    code_eq_elaborate hE r34p_devices
  rw [hcode]
  have h := entry_printTextOf_default (ds := r34pD)
    r34p_declPrintable r34_textOk r34p_ne c (by rfl)
  simpa only [r34pD, List.length_cons, List.length_nil] using h

theorem r34p_domains {M : CodeModel} : ∀ c, M.initDom r34p c = 0 := by
  intro c
  show domainsOfText (printTextOf r34pD r34S) c = 0
  rw [domainsOfText_printTextOf r34p_declPrintable r34_textOk r34p_ne]
  simp only [r34pD, List.foldl_cons, List.foldl_nil]

theorem r34p_durable_none : durableOfText r34p = none := by
  show durableOfText (printTextOf r34pD r34S) = none
  rw [durableOfText_printTextOf r34p_declPrintable r34_textOk r34p_ne]
  simp only [r34pD, List.foldl_cons, List.foldl_nil]

theorem r34p_qlabel {M : CodeModel} : ∀ q, (M.decl r34p).qlabel q = if q = 0 then 1 else 0 := by
  intro q
  show (Decl.ofText r34p).qlabel q = if q = 0 then 1 else 0
  simp only [r34p, decl_qlabel_printTextOf r34p_declPrintable r34_textOk r34p_ne]
  simp only [r34pD, List.foldl_cons, List.foldl_nil]
  by_cases hq : q = 0
  · subst hq
    rfl
  · simp only [hq, show ¬ ((0 : Nat) = q) from fun hh => hq hh.symm, ↓reduceIte]

end Gabbro.Core.Goal.M1.RefNamed
