module

public import Core.Trusted.Proofs.K3.M1.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The race text for the determinism refuter over A (NV:286): a deterministic program.
  Every context sets register `0` to `1`, loads word `0` through the initial handle into
  register `1` and branches on it. On the fall-through (loaded `0`) it stores `1` to the
  word, spawns context `1`, loads the word again, sends register `1` and stops; on the
  taken branch (loaded `1`) it loads again, sends and stops. If context `1` starts while
  the word is still `0` it takes the long fall-through; if context `0` finishes first,
  context `1` loads `1` and takes the short branch. Every load reads from a program store
  or from nothing, so no event is an input in either run, while the courses of context `1`
  differ.
-/

/-- The header of the race refuter: deterministic, and nothing else. -/
def r286raceD : List DeclLine := [.deterministic]

/-- The body of the race refuter (its lines are addresses `1` to `11`). -/
def r286raceS : List Stmt :=
  [.const (.num 0) 1, .load (.num 1) (.num 0) (.num 2) .rlx 0 8,
    .branch (.num 1) 9, .store (.num 0) (.num 2) (.num 0) .rlx 0 8 none,
    .spawn (.num 0) 0, .load (.num 1) (.num 0) (.num 2) .rlx 0 8,
    .send (.num 3) (.num 1) 0 0 false none, .stop,
    .load (.num 1) (.num 0) (.num 2) .rlx 0 8,
    .send (.num 3) (.num 1) 0 0 false none, .stop]

/-- The race refuter text. -/
def r286race : String := printTextOf r286raceD r286raceS

theorem r286race_ne : r286raceD.length + r286raceS.length ≠ 0 := by
  simp only [r286raceD, r286raceS, List.length_cons, List.length_nil]; omega

theorem r286race_declPrintable : ∀ d ∈ r286raceD, DeclPrintable d := by
  intro d hd
  simp only [r286raceD, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  exact True.intro

theorem r286race_textOk : ∀ s ∈ r286raceS, StmtTextOk s := by
  intro s hs
  simp only [r286raceS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_load
  · exact stmtTextOk_branch
  · exact stmtTextOk_store
  · exact stmtTextOk_spawn
  · exact stmtTextOk_load
  · exact stmtTextOk_send_none
  · exact stmtTextOk_stop
  · exact stmtTextOk_load
  · exact stmtTextOk_send_none
  · exact stmtTextOk_stop

theorem r286race_h54 : ∀ s ∈ r286raceS, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r286raceS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_const, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_load, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_branch, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_store, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_spawn, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_load, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_send_none, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_stop, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_load, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_send_none, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_stop, printStmt]; rfl

/-- The declarations of `r286race` are well formed. -/
theorem r286race_decls : DeclsWellFormed r286race := by
  refine declsWellFormed_printTextOf (ds := r286raceD) (ss := r286raceS)
    r286race_declPrintable r286race_textOk r286race_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r286race_h54 <;>
    ((repeat intro) <;> simp_all only [r286raceD, r286raceS, List.mem_cons, List.not_mem_nil,
      or_false, false_or, reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq,
      DeclLine.deviceBase.injEq, DeclLine.entry.injEq, DeclLine.share.injEq,
      DeclLine.faults.injEq, List.length_cons, List.length_nil, exists_false, false_and,
      and_false, not_false_eq_true, List.filterMap_cons, List.filterMap_nil, DeclLine.key,
      Option.toList_some, List.append_nil, List.nodup_cons, List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (try simp only [List.filterMap_nil, List.nodup_nil, List.foldl_nil]) <;>
    (try refine ⟨by omega, fun o h => h.elim⟩)

/-- `r286race` is a well-formed text. -/
theorem r286race_wellFormed : WellFormedText r286race := by
  refine wellFormedText_printTextOf (ds := r286raceD) r286race_declPrintable r286race_textOk
    r286race_ne r286race_decls ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r286raceS, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.const.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.load.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩
      · simp only [Stmt.branch.injEq, reduceCtorEq, or_false] at h
      · simp only [Stmt.branch.injEq] at h
        obtain ⟨-, ht9⟩ := h
        subst ht9
        exact Or.inl ⟨by simp only [r286raceD, List.length_cons, List.length_nil]; omega,
          by simp only [r286raceD, r286raceS, List.length_cons, List.length_nil]; omega⟩
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.store.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.spawn.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.load.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.send.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.stop.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.load.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.send.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.stop.injEq, reduceCtorEq, or_false] at h
  · intro c l hl
    simp only [r286raceD, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h <;> simp only [DeclLine.entry.injEq, reduceCtorEq] at h

/-- No devices are declared in `r286race`. -/
theorem r286race_devices : devicesOfText r286race = [] := by
  show devicesOfText (printTextOf r286raceD r286raceS) = []
  rw [devicesOfText_printTextOf r286race_declPrintable r286race_textOk r286race_ne]
  simp only [r286raceD, List.filterMap_cons, List.filterMap_nil, List.append_nil,
    List.foldl_nil]

/-- The instructions of `r286race` (its header occupies address `0`). -/
theorem r286race_code {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ pc, (M.code r286race).instr pc =
      if pc = 1 then some (.const 0 1)
      else if pc = 2 then some (.load 1 0 2 .rlx 0 8)
      else if pc = 3 then some (.branch 1 9)
      else if pc = 4 then some (.store 0 2 0 .rlx 0 8 none)
      else if pc = 5 then some (.spawn 0 0)
      else if pc = 6 then some (.load 1 0 2 .rlx 0 8)
      else if pc = 7 then some (.send 3 1 0 0 false none)
      else if pc = 8 then some .stop
      else if pc = 9 then some (.load 1 0 2 .rlx 0 8)
      else if pc = 10 then some (.send 3 1 0 0 false none)
      else if pc = 11 then some .stop else none := by
  intro pc
  have hcode : (M.code r286race) = elaborateText (printTextOf r286raceD r286raceS) :=
    code_eq_elaborate hE r286race_devices
  rw [hcode]
  by_cases h1 : pc = 1
  · subst h1
    have h := elaborateText_printTextOf_instr (ds := r286raceD)
      r286race_textOk r286race_ne (i := 0) (s := .const (.num 0) 1) (by rfl)
    simp only [r286raceD, List.length_cons, List.length_nil, ↓reduceIte] at h ⊢
    exact h
  · by_cases h2 : pc = 2
    · subst h2
      have h := elaborateText_printTextOf_instr (ds := r286raceD)
        r286race_textOk r286race_ne (i := 1)
        (s := .load (.num 1) (.num 0) (.num 2) .rlx 0 8) (by rfl)
      simp only [r286raceD, List.length_cons, List.length_nil, h1, ↓reduceIte] at h ⊢
      exact h
    · by_cases h3 : pc = 3
      · subst h3
        have h := elaborateText_printTextOf_instr (ds := r286raceD)
          r286race_textOk r286race_ne (i := 2) (s := .branch (.num 1) 9) (by rfl)
        simp only [r286raceD, List.length_cons, List.length_nil, h1, h2, ↓reduceIte] at h ⊢
        exact h
      · by_cases h4 : pc = 4
        · subst h4
          have h := elaborateText_printTextOf_instr (ds := r286raceD)
            r286race_textOk r286race_ne (i := 3)
            (s := .store (.num 0) (.num 2) (.num 0) .rlx 0 8 none) (by rfl)
          simp only [r286raceD, List.length_cons, List.length_nil, h1, h2, h3,
            ↓reduceIte] at h ⊢
          exact h
        · by_cases h5 : pc = 5
          · subst h5
            have h := elaborateText_printTextOf_instr (ds := r286raceD)
              r286race_textOk r286race_ne (i := 4) (s := .spawn (.num 0) 0) (by rfl)
            simp only [r286raceD, List.length_cons, List.length_nil, h1, h2, h3, h4,
              ↓reduceIte] at h ⊢
            exact h
          · by_cases h6 : pc = 6
            · subst h6
              have h := elaborateText_printTextOf_instr (ds := r286raceD)
                r286race_textOk r286race_ne (i := 5)
                (s := .load (.num 1) (.num 0) (.num 2) .rlx 0 8) (by rfl)
              simp only [r286raceD, List.length_cons, List.length_nil, h1, h2, h3, h4, h5,
                ↓reduceIte] at h ⊢
              exact h
            · by_cases h7 : pc = 7
              · subst h7
                have h := elaborateText_printTextOf_instr (ds := r286raceD)
                  r286race_textOk r286race_ne (i := 6)
                  (s := .send (.num 3) (.num 1) 0 0 false none) (by rfl)
                simp only [r286raceD, List.length_cons, List.length_nil, h1, h2, h3, h4, h5,
                  h6, ↓reduceIte] at h ⊢
                exact h
              · by_cases h8 : pc = 8
                · subst h8
                  have h := elaborateText_printTextOf_instr (ds := r286raceD)
                    r286race_textOk r286race_ne (i := 7) (s := .stop) (by rfl)
                  simp only [r286raceD, List.length_cons, List.length_nil, h1, h2, h3, h4,
                    h5, h6, h7, ↓reduceIte] at h ⊢
                  exact h
                · by_cases h9 : pc = 9
                  · subst h9
                    have h := elaborateText_printTextOf_instr (ds := r286raceD)
                      r286race_textOk r286race_ne (i := 8)
                      (s := .load (.num 1) (.num 0) (.num 2) .rlx 0 8) (by rfl)
                    simp only [r286raceD, List.length_cons, List.length_nil, h1, h2, h3, h4,
                      h5, h6, h7, h8, ↓reduceIte] at h ⊢
                    exact h
                  · by_cases h10 : pc = 10
                    · subst h10
                      have h := elaborateText_printTextOf_instr (ds := r286raceD)
                        r286race_textOk r286race_ne (i := 9)
                        (s := .send (.num 3) (.num 1) 0 0 false none) (by rfl)
                      simp only [r286raceD, List.length_cons, List.length_nil, h1, h2, h3,
                        h4, h5, h6, h7, h8, h9, ↓reduceIte] at h ⊢
                      exact h
                    · by_cases h11 : pc = 11
                      · subst h11
                        have h := elaborateText_printTextOf_instr (ds := r286raceD)
                          r286race_textOk r286race_ne (i := 10) (s := .stop) (by rfl)
                        simp only [r286raceD, List.length_cons, List.length_nil, h1, h2, h3,
                          h4, h5, h6, h7, h8, h9, h10, ↓reduceIte] at h ⊢
                        exact h
                      · have hnone : (elaborateText (printTextOf r286raceD r286raceS)).instr pc =
                            none := by
                          by_cases hhead : pc < r286raceD.length
                          · exact elaborateText_printTextOf_instr_header r286race_textOk
                              r286race_ne hhead
                          · refine elaborateText_instr_none_ge r286race_textOk r286race_ne
                              (pc := pc) ?_
                            simp only [r286raceD, r286raceS, List.length_cons,
                              List.length_nil] at hhead ⊢
                            omega
                        simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
                          ↓reduceIte]
                        exact hnone

/-- Every instruction of `r286race` is one of its eleven body forms. -/
theorem r286race_code_cases {M : CodeModel} (hE : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hi : (M.code r286race).instr pc = some i) :
    (pc = 1 ∧ i = .const 0 1) ∨ (pc = 2 ∧ i = .load 1 0 2 .rlx 0 8) ∨
      (pc = 3 ∧ i = .branch 1 9) ∨ (pc = 4 ∧ i = .store 0 2 0 .rlx 0 8 none) ∨
      (pc = 5 ∧ i = .spawn 0 0) ∨ (pc = 6 ∧ i = .load 1 0 2 .rlx 0 8) ∨
      (pc = 7 ∧ i = .send 3 1 0 0 false none) ∨ (pc = 8 ∧ i = .stop) ∨
      (pc = 9 ∧ i = .load 1 0 2 .rlx 0 8) ∨
      (pc = 10 ∧ i = .send 3 1 0 0 false none) ∨ (pc = 11 ∧ i = .stop) := by
  rw [r286race_code hE] at hi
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
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
                  hi.symm⟩))))))
              · by_cases h8 : pc = 8
                · subst h8
                  simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, Option.some.injEq] at hi
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨rfl, hi.symm⟩)))))))
                · by_cases h9 : pc = 9
                  · subst h9
                    simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte,
                      Option.some.injEq] at hi
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (Or.inl ⟨rfl, hi.symm⟩))))))))
                  · by_cases h10 : pc = 10
                    · subst h10
                      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte,
                        Option.some.injEq] at hi
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))))))))
                    · by_cases h11 : pc = 11
                      · subst h11
                        simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ↓reduceIte,
                          Option.some.injEq] at hi
                        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                          (Or.inr (Or.inr (Or.inr ⟨rfl, hi.symm⟩)))))))))
                      · simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
                          ↓reduceIte] at hi
                        cases hi

/-- `r286race` selects rows `7` and `3` (no fault envelope, nothing else). -/
theorem r286race_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf r286race = [7, 3] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code r286race).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code r286race).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code r286race).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code r286race).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code r286race).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ |
        ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩) :=
        r286race_code_cases hE hpc <;> cases h1)
  have hct : ¬ ∃ pc r a b, (M.code r286race).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ |
      ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩) :=
      r286race_code_cases hE hpc <;> cases h1
  have hblindgetd : ((S.osCatalogue (osOfText r286race)).map
      fun c => c.io.blind).getD false = false := by
    have hos : osOfText r286race = 0 := by
      show osOfText (printTextOf r286raceD r286raceS) = 0
      rw [osOfText_printTextOf r286race_declPrintable r286race_textOk r286race_ne]
      simp only [r286raceD, List.foldl_cons, List.foldl_nil]
    rw [hos]
    rfl
  have hblind : ¬ ((S.osCatalogue (osOfText r286race)).map
      fun c => c.io.blind).getD false = true := by
    rw [hblindgetd]
    exact Bool.false_ne_true
  have hrowsText : rowsOfText r286race = [] := by
    show rowsOfText (printTextOf r286raceD r286raceS) = []
    rw [rowsOfText_printTextOf r286race_declPrintable r286race_textOk r286race_ne]
    simp only [r286raceD, List.filterMap_cons, List.filterMap_nil, List.append_nil]
  have hf : (M.decl r286race).faults = none := by
    show (Decl.ofText (printTextOf r286raceD r286raceS)).faults = none
    rw [decl_faults_printTextOf r286race_declPrintable r286race_textOk r286race_ne]
    simp only [r286raceD, List.foldl_cons, List.foldl_nil]
  simp only [CodeModel.rowsOf, hrowsText, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf, List.append_nil, List.cons_append, List.nil_append]

/-- Every context of `r286race` starts at address `1`. -/
theorem r286race_entry_all {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ c, (M.code r286race).entry c = 1 := by
  intro c
  have hcode : (M.code r286race) = elaborateText (printTextOf r286raceD r286raceS) :=
    code_eq_elaborate hE r286race_devices
  rw [hcode]
  have h := entry_printTextOf_default (ds := r286raceD)
    r286race_declPrintable r286race_textOk r286race_ne c (by rfl)
  simpa only [r286raceD, List.length_cons, List.length_nil] using h

/-- `r286race` declares no durable region. -/
theorem r286race_durable_none : durableOfText r286race = none := by
  show durableOfText (printTextOf r286raceD r286raceS) = none
  rw [durableOfText_printTextOf r286race_declPrintable r286race_textOk r286race_ne]
  simp only [r286raceD, List.foldl_cons, List.foldl_nil]

/-- No context is outside in `r286race`. -/
theorem r286race_outside {M : CodeModel} : ∀ c, (M.decl r286race).outside c = false := by
  intro c
  show (Decl.ofText (printTextOf r286raceD r286raceS)).outside c = false
  rw [decl_outside_printTextOf r286race_declPrintable r286race_textOk r286race_ne]
  rfl

/-- `r286race` is deterministic. -/
theorem r286race_deterministic {M : CodeModel} :
    (M.decl r286race).deterministic = true := by
  show (Decl.ofText (printTextOf r286raceD r286raceS)).deterministic = true
  rw [decl_deterministic_printTextOf r286race_declPrintable r286race_textOk r286race_ne]
  rfl

/-- The operating system of `r286race` is `0`. -/
theorem r286race_os {M : CodeModel} : osOfText r286race = 0 := by
  show osOfText (printTextOf r286raceD r286raceS) = 0
  rw [osOfText_printTextOf r286race_declPrintable r286race_textOk r286race_ne]
  simp only [r286raceD, List.foldl_cons, List.foldl_nil]

/-- Every context of `r286race` starts in domain `0`. -/
theorem r286race_domains {M : CodeModel} : ∀ c, M.initDom r286race c = 0 := by
  intro c
  show domainsOfText (printTextOf r286raceD r286raceS) c = 0
  rw [domainsOfText_printTextOf r286race_declPrintable r286race_textOk r286race_ne]
  simp only [r286raceD, List.foldl_cons, List.foldl_nil]

/-- The starting state of `r286race`, read concretely. -/
theorem r286race_start {M : CodeModel} :
    M.start r286race = State.empty (fun _ => 0) none := by
  show State.empty (M.initDom r286race) (durableOfText r286race) =
    State.empty (fun _ => 0) none
  rw [r286race_durable_none]
  congr 1
  funext c
  exact r286race_domains c

end Gabbro.Core.Goal.M1.RefNamed
