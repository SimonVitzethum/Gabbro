module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed5.Prob34TextP

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The guessing refuter text for NV:290/292 kind `4`: question `0` is a fair coin
  and declared guessable with parameters `(1, 2, 2)`, answers labelled `1`; the
  shared body asks, takes, sends the payload and jumps back to the send, here
  at addresses `3` to `7` (the header occupies `0`, `1` and `2`).
-/

/-- The guessing header: a fair coin on question `0`, a guessing bound, and
    label `1` for its answers. -/
def r34gD : List DeclLine := [.random 0 [1, 1], .guess 0 1 2 2, .label 0 1]

/-- The guessing body: shared with the privacy text, jumping back to its send. -/
def r34gS : List Stmt :=
  [.ask (.num 0), .take (.num 1) (.num 0), .msgPayload (.num 2) (.num 1),
    .send (.num 0) (.num 2) 0 0 false none, .jump 6]

/-- The guessing refuter text. -/
def r34g : String := printTextOf r34gD r34gS

theorem r34g_textOk : ∀ s ∈ r34gS, StmtTextOk s := by
  intro s hs
  simp only [r34gS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_ask
  · exact stmtTextOk_take
  · exact stmtTextOk_msgPayload
  · exact stmtTextOk_send_none
  · exact stmtTextOk_jump

theorem r34g_h54 : ∀ s ∈ r34gS, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r34gS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_ask, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_take, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_msgPayload, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_send_none, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_jump, printStmt]; rfl

theorem r34g_ne : r34gD.length + r34gS.length ≠ 0 := by
  simp only [r34gD, r34gS, List.length_cons, List.length_nil]; omega

theorem r34g_declPrintable : ∀ d ∈ r34gD, DeclPrintable d := by
  intro d hd
  simp only [r34gD, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact List.cons_ne_nil _ _
  · exact True.intro
  · exact True.intro

theorem r34g_labelOfText0 : labelOfText r34g 0 = 1 := by
  show labelOfText (printTextOf r34gD r34gS) 0 = 1
  simp only [labelOfText, declLines_printTextOf r34g_declPrintable r34g_textOk r34g_ne]
  simp only [r34gD, List.foldl_cons, List.foldl_nil, ↓reduceIte]

theorem r34g_decls : DeclsWellFormed r34g := by
  refine declsWellFormed_printTextOf r34g_declPrintable r34g_textOk r34g_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r34g_h54 <;>
    ((repeat intro) <;> simp_all only [r34gD, r34gS, List.mem_cons, List.not_mem_nil, or_false,
      false_or, reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq, DeclLine.deviceBase.injEq,
      DeclLine.entry.injEq, DeclLine.share.injEq, DeclLine.faults.injEq, DeclLine.guess.injEq,
      DeclLine.random.injEq, DeclLine.label.injEq, List.length_cons, List.length_nil,
      exists_false, false_and, and_false, not_false_eq_true, List.filterMap_cons,
      List.filterMap_nil, DeclLine.key, Option.toList_some, List.append_nil, List.nodup_cons,
      List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (try simp only [List.filterMap_nil, List.nodup_nil, List.foldl_nil]) <;>
    (try refine ⟨by omega, fun o h => h.elim⟩)
  · simp only [List.sum_cons, List.sum_nil]
    omega
  · exact ⟨[1, 1], True.intro, rfl⟩
  · refine ⟨by omega, ?_⟩
    intro w hw
    rcases hw with rfl | rfl <;> omega
  · constructor
    · intro h
      simp only [Prod.mk.injEq] at h
      omega
    · intro h
      simp only [Prod.mk.injEq] at h
      omega
  · obtain ⟨g0, hq0, -, -, -⟩ := (by assumption : ∃ _ : Nat, _ ∧ _ ∧ _ ∧ _)
    subst hq0
    have hlab : labelOfText (printTextOf
        [DeclLine.random 0 [1, 1], DeclLine.guess 0 1 2 2, DeclLine.label 0 1]
        [.ask (.num 0), .take (.num 1) (.num 0), .msgPayload (.num 2) (.num 1),
          .send (.num 0) (.num 2) 0 0 false none, .jump 6]) 0 = 1 := r34g_labelOfText0
    simp_all only [hlab, Flows, show ((1 : Nat) &&& 0) = 0 from rfl, reduceCtorEq]

theorem r34g_wellFormed : WellFormedText r34g := by
  refine wellFormedText_printTextOf r34g_declPrintable r34g_textOk r34g_ne r34g_decls rfl ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r34gS, List.mem_cons, List.not_mem_nil, or_false] at hs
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
        exact Or.inl ⟨by simp only [r34gD, List.length_cons, List.length_nil]; omega,
          by simp only [r34gD, r34gS, List.length_cons, List.length_nil]; omega⟩
      · simp only [Stmt.branch.injEq, reduceCtorEq, or_false] at h
  · intro c l hl
    simp only [r34gD, List.mem_cons, List.not_mem_nil, or_false] at hl
    simp only [DeclLine.entry.injEq, reduceCtorEq, false_and, false_or] at hl

theorem r34g_devices : devicesOfText r34g = [] := by
  show devicesOfText (printTextOf r34gD r34gS) = []
  rw [devicesOfText_printTextOf r34g_declPrintable r34g_textOk r34g_ne]
  simp only [r34gD, List.filterMap_cons, List.filterMap_nil, List.append_nil,
    List.foldl_nil]

theorem r34g_code {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ pc, (M.code r34g).instr pc =
      if pc = 3 then some (.ask 0)
      else if pc = 4 then some (.take 1 0)
      else if pc = 5 then some (.msgPayload 2 1)
      else if pc = 6 then some (.send 0 2 0 0 false none)
      else if pc = 7 then some (.jump 6) else none := by
  intro pc
  have hcode : (M.code r34g) = elaborateText (printTextOf r34gD r34gS) :=
    code_eq_elaborate hE r34g_devices
  rw [hcode]
  by_cases h3 : pc = 3
  · subst h3
    have h := elaborateText_printTextOf_instr (ds := r34gD)
      r34g_textOk r34g_ne (i := 0) (s := .ask (.num 0)) (by rfl)
    simp only [r34gD, List.length_cons, List.length_nil, ↓reduceIte] at h ⊢
    exact h
  · by_cases h4 : pc = 4
    · subst h4
      have h := elaborateText_printTextOf_instr (ds := r34gD)
        r34g_textOk r34g_ne (i := 1) (s := .take (.num 1) (.num 0)) (by rfl)
      simp only [r34gD, List.length_cons, List.length_nil, h3, ↓reduceIte] at h ⊢
      exact h
    · by_cases h5 : pc = 5
      · subst h5
        have h := elaborateText_printTextOf_instr (ds := r34gD)
          r34g_textOk r34g_ne (i := 2) (s := .msgPayload (.num 2) (.num 1)) (by rfl)
        simp only [r34gD, List.length_cons, List.length_nil, h3, h4, ↓reduceIte] at h ⊢
        exact h
      · by_cases h6 : pc = 6
        · subst h6
          have h := elaborateText_printTextOf_instr (ds := r34gD)
            r34g_textOk r34g_ne (i := 3) (s := .send (.num 0) (.num 2) 0 0 false none) (by rfl)
          simp only [r34gD, List.length_cons, List.length_nil, h3, h4, h5, ↓reduceIte] at h ⊢
          exact h
        · by_cases h7 : pc = 7
          · subst h7
            have h := elaborateText_printTextOf_instr (ds := r34gD)
              r34g_textOk r34g_ne (i := 4) (s := .jump 6) (by rfl)
            simp only [r34gD, List.length_cons, List.length_nil, h3, h4, h5, h6,
              ↓reduceIte] at h ⊢
            exact h
          · by_cases hlt : pc < 3
            · have hhead := elaborateText_printTextOf_instr_header (ds := r34gD)
                r34g_textOk r34g_ne (j := pc) (by
                  show pc < 3; exact hlt)
              simp only [h3, h4, h5, h6, h7, ↓reduceIte]
              exact hhead
            · have hnone := elaborateText_instr_none_ge (ds := r34gD)
                r34g_textOk r34g_ne (pc := pc) (by
                  show 8 ≤ pc; omega)
              simp only [h3, h4, h5, h6, h7, ↓reduceIte]
              exact hnone

theorem r34g_code_cases {M : CodeModel} (hE : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hi : (M.code r34g).instr pc = some i) :
    (pc = 3 ∧ i = .ask 0) ∨ (pc = 4 ∧ i = .take 1 0) ∨
    (pc = 5 ∧ i = .msgPayload 2 1) ∨ (pc = 6 ∧ i = .send 0 2 0 0 false none) ∨
    (pc = 7 ∧ i = .jump 6) := by
  rw [r34g_code hE] at hi
  by_cases h3 : pc = 3
  · subst h3
    simp only [↓reduceIte, Option.some.injEq] at hi
    exact Or.inl ⟨rfl, hi.symm⟩
  · by_cases h4 : pc = 4
    · subst h4
      simp only [h3, ↓reduceIte, Option.some.injEq] at hi
      exact Or.inr (Or.inl ⟨rfl, hi.symm⟩)
    · by_cases h5 : pc = 5
      · subst h5
        simp only [h3, h4, ↓reduceIte, Option.some.injEq] at hi
        exact Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))
      · by_cases h6 : pc = 6
        · subst h6
          simp only [h3, h4, h5, ↓reduceIte, Option.some.injEq] at hi
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))
        · by_cases h7 : pc = 7
          · subst h7
            simp only [h3, h4, h5, h6, ↓reduceIte, Option.some.injEq] at hi
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hi.symm⟩)))
          · simp only [h3, h4, h5, h6, h7, ↓reduceIte] at hi
            cases hi

theorem r34g_faults_none {M : CodeModel} : (M.decl r34g).faults = none := by
  show (Decl.ofText (printTextOf r34gD r34gS)).faults = none
  rw [decl_faults_printTextOf r34g_declPrintable r34g_textOk r34g_ne]
  simp only [r34gD, List.foldl_cons, List.foldl_nil]

theorem r34g_outside {M : CodeModel} : ∀ c, (M.decl r34g).outside c = false := by
  intro c
  show (Decl.ofText (printTextOf r34gD r34gS)).outside c = false
  rw [decl_outside_printTextOf r34g_declPrintable r34g_textOk r34g_ne]
  rfl

theorem r34g_os {M : CodeModel} : osOfText r34g = 0 := by
  show osOfText (printTextOf r34gD r34gS) = 0
  rw [osOfText_printTextOf r34g_declPrintable r34g_textOk r34g_ne]
  simp only [r34gD, List.foldl_cons, List.foldl_nil]

theorem r34g_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf r34g = [7, 3] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code r34g).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code r34g).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code r34g).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code r34g).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code r34g).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) :=
        r34g_code_cases hE hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code r34g).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) :=
      r34g_code_cases hE hpc <;> cases hcontra
  have hblindgetd : ((S.osCatalogue (osOfText r34g)).map
      fun c => c.io.blind).getD false = false := by
    rw [r34g_os (M := M)]
    rfl
  have hblind : ¬ ((S.osCatalogue (osOfText r34g)).map
      fun c => c.io.blind).getD false = true := by
    rw [hblindgetd]
    exact Bool.false_ne_true
  have hrowsText : rowsOfText r34g = [] := by
    show rowsOfText (printTextOf r34gD r34gS) = []
    rw [rowsOfText_printTextOf r34g_declPrintable r34g_textOk r34g_ne]
    simp only [r34gD, List.filterMap_cons, List.filterMap_nil, List.append_nil,
      List.foldl_nil]
  simp only [CodeModel.rowsOf, hrowsText, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos (r34g_faults_none (M := M)), List.append_nil, List.cons_append, List.nil_append]

theorem r34g_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ c, (M.code r34g).entry c = 3 := by
  intro c
  have hcode : (M.code r34g) = elaborateText (printTextOf r34gD r34gS) :=
    code_eq_elaborate hE r34g_devices
  rw [hcode]
  have h := entry_printTextOf_default (ds := r34gD)
    r34g_declPrintable r34g_textOk r34g_ne c (by rfl)
  simpa only [r34gD, List.length_cons, List.length_nil] using h

theorem r34g_domains {M : CodeModel} : ∀ c, M.initDom r34g c = 0 := by
  intro c
  show domainsOfText (printTextOf r34gD r34gS) c = 0
  rw [domainsOfText_printTextOf r34g_declPrintable r34g_textOk r34g_ne]
  simp only [r34gD, List.foldl_cons, List.foldl_nil]

theorem r34g_durable_none : durableOfText r34g = none := by
  show durableOfText (printTextOf r34gD r34gS) = none
  rw [durableOfText_printTextOf r34g_declPrintable r34g_textOk r34g_ne]
  simp only [r34gD, List.foldl_cons, List.foldl_nil]

theorem r34g_qlabel {M : CodeModel} : ∀ q, (M.decl r34g).qlabel q = if q = 0 then 1 else 0 := by
  intro q
  show (Decl.ofText r34g).qlabel q = if q = 0 then 1 else 0
  simp only [r34g, decl_qlabel_printTextOf r34g_declPrintable r34g_textOk r34g_ne]
  simp only [r34gD, List.foldl_cons, List.foldl_nil]
  by_cases hq : q = 0
  · subst hq
    rfl
  · simp only [hq, show ¬ ((0 : Nat) = q) from fun hh => hq hh.symm, ↓reduceIte]

end Gabbro.Core.Goal.M1.RefNamed
