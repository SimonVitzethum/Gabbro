module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The stale-answer text for the current-answers refuter over A (NV:309): context `0`
  asks question `7`, the environment answers with payload `1`, the context takes the
  answer, reads its payload into register `4`, the environment answers the same
  question again with payload `2`, the context takes the newer answer — and then
  stores register `4`, which still depends on the older answer. The store rests on
  a copy a newer take replaced.
-/

/-- The header of the stale-answer refuter: deterministic, and nothing else. -/
def r309staleD : List DeclLine := [.deterministic]

/-- The body of the stale-answer refuter (its lines are addresses `1` to `7`). -/
def r309staleS : List Stmt :=
  [.const (.num 3) 7, .ask (.num 3), .take (.num 9) (.num 3),
    .msgPayload (.num 4) (.num 9), .take (.num 9) (.num 3),
    .store (.num 0) (.num 5) (.num 4) .rlx 0 8 none, .stop]

/-- The stale-answer refuter text. -/
def r309stale : String := printTextOf r309staleD r309staleS

theorem r309stale_ne : r309staleD.length + r309staleS.length ≠ 0 := by
  simp only [r309staleD, r309staleS, List.length_cons, List.length_nil]; omega

theorem r309stale_declPrintable : ∀ d ∈ r309staleD, DeclPrintable d := by
  intro d hd
  simp only [r309staleD, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  exact True.intro

theorem r309stale_textOk : ∀ s ∈ r309staleS, StmtTextOk s := by
  intro s hs
  simp only [r309staleS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_ask
  · exact stmtTextOk_take
  · exact stmtTextOk_msgPayload
  · exact stmtTextOk_take
  · exact stmtTextOk_store
  · exact stmtTextOk_stop

theorem r309stale_h54 : ∀ s ∈ r309staleS, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r309staleS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_const, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_ask, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_take, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_msgPayload, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_take, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_store, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_stop, printStmt]; rfl

/-- The declarations of `r309stale` are well formed. -/
theorem r309stale_decls : DeclsWellFormed r309stale := by
  refine declsWellFormed_printTextOf (ds := r309staleD) (ss := r309staleS)
    r309stale_declPrintable r309stale_textOk r309stale_ne
    ?_     ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r309stale_h54 <;>
    ((repeat intro) <;> simp_all only [r309staleD, r309staleS, List.mem_cons, List.not_mem_nil,
      or_false, false_or, reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq,
      DeclLine.deviceBase.injEq, DeclLine.entry.injEq, DeclLine.share.injEq,
      DeclLine.faults.injEq, List.length_cons, List.length_nil, exists_false, false_and,
      and_false, not_false_eq_true, List.filterMap_cons, List.filterMap_nil, DeclLine.key,
      Option.toList_some, List.append_nil, List.nodup_cons, List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (try simp only [List.filterMap_nil, List.nodup_nil, List.foldl_nil]) <;>
    (try refine ⟨by omega, fun o h => h.elim⟩)

/-- `r309stale` is a well-formed text. -/
theorem r309stale_wellFormed : WellFormedText r309stale := by
  refine wellFormedText_printTextOf (ds := r309staleD) r309stale_declPrintable r309stale_textOk
    r309stale_ne r309stale_decls rfl ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r309staleS, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.const.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.ask.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.take.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.msgPayload.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.take.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.store.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [reduceCtorEq, or_false] at h
  · intro c l hl
    simp only [r309staleD, List.mem_cons, List.not_mem_nil, or_false] at hl
    simp only [DeclLine.entry.injEq, reduceCtorEq] at hl

/-- No devices are declared in `r309stale`. -/
theorem r309stale_devices : devicesOfText r309stale = [] := by
  show devicesOfText (printTextOf r309staleD r309staleS) = []
  rw [devicesOfText_printTextOf r309stale_declPrintable r309stale_textOk r309stale_ne]
  simp only [r309staleD, List.filterMap_cons, List.filterMap_nil, List.append_nil,
    List.foldl_nil]

/-- The instructions of `r309stale` (its header occupies address `0`). -/
theorem r309stale_code {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ pc, (M.code r309stale).instr pc =
      if pc = 1 then some (.const 3 7)
      else if pc = 2 then some (.ask 3)
      else if pc = 3 then some (.take 9 3)
      else if pc = 4 then some (.msgPayload 4 9)
      else if pc = 5 then some (.take 9 3)
      else if pc = 6 then some (.store 0 5 4 .rlx 0 8 none)
      else if pc = 7 then some .stop else none := by
  intro pc
  have hcode : (M.code r309stale) = elaborateText (printTextOf r309staleD r309staleS) :=
    code_eq_elaborate hE r309stale_devices
  rw [hcode]
  by_cases h1 : pc = 1
  · subst h1
    have h := elaborateText_printTextOf_instr (ds := r309staleD)
      r309stale_textOk r309stale_ne (i := 0) (s := .const (.num 3) 7) (by rfl)
    simp only [r309staleD, List.length_cons, List.length_nil, ↓reduceIte] at h ⊢
    exact h
  · by_cases h2 : pc = 2
    · subst h2
      have h := elaborateText_printTextOf_instr (ds := r309staleD)
        r309stale_textOk r309stale_ne (i := 1)
        (s := .ask (.num 3)) (by rfl)
      simp only [r309staleD, List.length_cons, List.length_nil, h1, ↓reduceIte] at h ⊢
      exact h
    · by_cases h3 : pc = 3
      · subst h3
        have h := elaborateText_printTextOf_instr (ds := r309staleD)
          r309stale_textOk r309stale_ne (i := 2) (s := .take (.num 9) (.num 3)) (by rfl)
        simp only [r309staleD, List.length_cons, List.length_nil, h1, h2, ↓reduceIte] at h ⊢
        exact h
      · by_cases h4 : pc = 4
        · subst h4
          have h := elaborateText_printTextOf_instr (ds := r309staleD)
            r309stale_textOk r309stale_ne (i := 3)
            (s := .msgPayload (.num 4) (.num 9)) (by rfl)
          simp only [r309staleD, List.length_cons, List.length_nil, h1, h2, h3,
            ↓reduceIte] at h ⊢
          exact h
        · by_cases h5 : pc = 5
          · subst h5
            have h := elaborateText_printTextOf_instr (ds := r309staleD)
              r309stale_textOk r309stale_ne (i := 4)
              (s := .take (.num 9) (.num 3)) (by rfl)
            simp only [r309staleD, List.length_cons, List.length_nil, h1, h2, h3, h4,
              ↓reduceIte] at h ⊢
            exact h
          · by_cases h6 : pc = 6
            · subst h6
              have h := elaborateText_printTextOf_instr (ds := r309staleD)
                r309stale_textOk r309stale_ne (i := 5)
                (s := .store (.num 0) (.num 5) (.num 4) .rlx 0 8 none) (by rfl)
              simp only [r309staleD, List.length_cons, List.length_nil, h1, h2, h3, h4, h5,
                ↓reduceIte] at h ⊢
              exact h
            · by_cases h7 : pc = 7
              · subst h7
                have h := elaborateText_printTextOf_instr (ds := r309staleD)
                  r309stale_textOk r309stale_ne (i := 6) (s := .stop) (by rfl)
                simp only [r309staleD, List.length_cons, List.length_nil, h1, h2, h3, h4,
                  h5, h6, ↓reduceIte] at h ⊢
                exact h
              · have hnone : (elaborateText (printTextOf r309staleD r309staleS)).instr pc =
                    none := by
                  by_cases hhead : pc < r309staleD.length
                  · exact elaborateText_printTextOf_instr_header r309stale_textOk
                      r309stale_ne hhead
                  · refine elaborateText_instr_none_ge r309stale_textOk r309stale_ne
                      (pc := pc) ?_
                    simp only [r309staleD, r309staleS, List.length_cons,
                      List.length_nil] at hhead ⊢
                    omega
                simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
                exact hnone

/-- Every instruction of `r309stale` is one of its seven body forms. -/
theorem r309stale_code_cases {M : CodeModel} (hE : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hi : (M.code r309stale).instr pc = some i) :
    (pc = 1 ∧ i = .const 3 7) ∨ (pc = 2 ∧ i = .ask 3) ∨
      (pc = 3 ∧ i = .take 9 3) ∨ (pc = 4 ∧ i = .msgPayload 4 9) ∨
      (pc = 5 ∧ i = .take 9 3) ∨ (pc = 6 ∧ i = .store 0 5 4 .rlx 0 8 none) ∨
      (pc = 7 ∧ i = .stop) := by
  rw [r309stale_code hE] at hi
  by_cases h1 : pc = 1
  · subst h1
    simp only [↓reduceIte, Option.some.injEq] at hi
    exact Or.inl ⟨rfl, hi.symm⟩
  · by_cases h2 : pc = 2
    · subst h2
      simp only [h1, ↓reduceIte, Option.some.injEq] at hi
      exact Or.inr (Or.inl ⟨rfl, hi.symm⟩)
    · by_cases h3 : pc = 3
      · subst h3
        simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hi
        exact Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))
      · by_cases h4 : pc = 4
        · subst h4
          simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq] at hi
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))
        · by_cases h5 : pc = 5
          · subst h5
            simp only [h1, h2, h3, h4, ↓reduceIte, Option.some.injEq] at hi
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))))
          · by_cases h6 : pc = 6
            · subst h6
              simp only [h1, h2, h3, h4, h5, ↓reduceIte, Option.some.injEq] at hi
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))))
            · by_cases h7 : pc = 7
              · subst h7
                simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, Option.some.injEq] at hi
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hi.symm⟩)))))
              · simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte] at hi
                cases hi

/-- `r309stale` selects rows `7` and `3` (no fault envelope, nothing else). -/
theorem r309stale_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf r309stale = [7, 3] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code r309stale).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code r309stale).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code r309stale).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code r309stale).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code r309stale).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩) :=
        r309stale_code_cases hE hpc <;> cases h1)
  have hct : ¬ ∃ pc r a b, (M.code r309stale).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩) :=
      r309stale_code_cases hE hpc <;> cases h1
  have hblindgetd : ((S.osCatalogue (osOfText r309stale)).map
      fun c => c.io.blind).getD false = false := by
    have hos : osOfText r309stale = 0 := by
      show osOfText (printTextOf r309staleD r309staleS) = 0
      rw [osOfText_printTextOf r309stale_declPrintable r309stale_textOk r309stale_ne]
      simp only [r309staleD, List.foldl_cons, List.foldl_nil]
    rw [hos]
    rfl
  have hblind : ¬ ((S.osCatalogue (osOfText r309stale)).map
      fun c => c.io.blind).getD false = true := by
    rw [hblindgetd]
    exact Bool.false_ne_true
  have hrowsText : rowsOfText r309stale = [] := by
    show rowsOfText (printTextOf r309staleD r309staleS) = []
    rw [rowsOfText_printTextOf r309stale_declPrintable r309stale_textOk r309stale_ne]
    simp only [r309staleD, List.filterMap_cons, List.filterMap_nil, List.append_nil]
  have hf : (M.decl r309stale).faults = none := by
    show (Decl.ofText (printTextOf r309staleD r309staleS)).faults = none
    rw [decl_faults_printTextOf r309stale_declPrintable r309stale_textOk r309stale_ne]
    simp only [r309staleD, List.foldl_cons, List.foldl_nil]
  simp only [CodeModel.rowsOf, hrowsText, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf, List.append_nil, List.cons_append, List.nil_append]

/-- Every context of `r309stale` starts at address `1`. -/
theorem r309stale_entry_all {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ c, (M.code r309stale).entry c = 1 := by
  intro c
  have hcode : (M.code r309stale) = elaborateText (printTextOf r309staleD r309staleS) :=
    code_eq_elaborate hE r309stale_devices
  rw [hcode]
  have h := entry_printTextOf_default (ds := r309staleD)
    r309stale_declPrintable r309stale_textOk r309stale_ne c (by rfl)
  simpa only [r309staleD, List.length_cons, List.length_nil] using h

/-- `r309stale` declares no durable region. -/
theorem r309stale_durable_none : durableOfText r309stale = none := by
  show durableOfText (printTextOf r309staleD r309staleS) = none
  rw [durableOfText_printTextOf r309stale_declPrintable r309stale_textOk r309stale_ne]
  simp only [r309staleD, List.foldl_cons, List.foldl_nil]

/-- No context is outside in `r309stale`. -/
theorem r309stale_outside {M : CodeModel} : ∀ c, (M.decl r309stale).outside c = false := by
  intro c
  show (Decl.ofText (printTextOf r309staleD r309staleS)).outside c = false
  rw [decl_outside_printTextOf r309stale_declPrintable r309stale_textOk r309stale_ne]
  rfl

/-- `r309stale` is deterministic. -/
theorem r309stale_deterministic {M : CodeModel} :
    (M.decl r309stale).deterministic = true := by
  show (Decl.ofText (printTextOf r309staleD r309staleS)).deterministic = true
  rw [decl_deterministic_printTextOf r309stale_declPrintable r309stale_textOk r309stale_ne]
  rfl

/-- The operating system of `r309stale` is `0`. -/
theorem r309stale_os {M : CodeModel} : osOfText r309stale = 0 := by
  show osOfText (printTextOf r309staleD r309staleS) = 0
  rw [osOfText_printTextOf r309stale_declPrintable r309stale_textOk r309stale_ne]
  simp only [r309staleD, List.foldl_cons, List.foldl_nil]

/-- Every context of `r309stale` starts in domain `0`. -/
theorem r309stale_domains {M : CodeModel} : ∀ c, M.initDom r309stale c = 0 := by
  intro c
  show domainsOfText (printTextOf r309staleD r309staleS) c = 0
  rw [domainsOfText_printTextOf r309stale_declPrintable r309stale_textOk r309stale_ne]
  simp only [r309staleD, List.foldl_cons, List.foldl_nil]

/-- The starting state of `r309stale`, read concretely. -/
theorem r309stale_start {M : CodeModel} :
    M.start r309stale = State.empty (fun _ => 0) none := by
  show State.empty (M.initDom r309stale) (durableOfText r309stale) =
    State.empty (fun _ => 0) none
  rw [r309stale_durable_none]
  congr 1
  funext c
  exact r309stale_domains c

/-- Answers to question `7` of `r309stale` carry label `0`. -/
theorem r309stale_qlabel {M : CodeModel} : (M.decl r309stale).qlabel 7 = 0 := by
  show (Decl.ofText r309stale).qlabel 7 = 0
  simp only [r309stale, decl_qlabel_printTextOf r309stale_declPrintable r309stale_textOk
    r309stale_ne]
  simp only [r309staleD, List.foldl_cons, List.foldl_nil]

end Gabbro.Core.Goal.M1.RefNamed
