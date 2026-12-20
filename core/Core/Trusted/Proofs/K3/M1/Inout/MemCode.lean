module

public import Core.Trusted.Proofs.K3.M1.Inout.Code

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Code and declaration facts for `p_mem` (assignment K3-W2): the body elaborates at
  addresses `0` to `10` to `const 0 512; allocS 1 8 0 0 0 0; branch 8 4; jump 9;
  const 2 7; const 4 0; store 1 4 2 sc; load 3 1 4 sc; arith add 3 3 2;
  send 0 0 0 0; jump 9`,
  every context enters at `0`, no device is declared, and the declarations are those
  of an empty header. The offset register `4` holds `0`, so store and load stay
  inside the 512-word cell (register `0` holds the size).
-/

/-- The facts about a code model at `p_mem` that the A/B legs read. -/
structure MemFacts (M : CodeModel) (txt : String) (base : Nat) : Prop where
  codeEq : M.code txt = elaborateText txt
  entryEq : ∀ c, (M.code txt).entry c = base
  instrConst0 : (M.code txt).instr base = some (.const 0 512)
  instrAlloc : (M.code txt).instr (base + 1) =
    some (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false)
  instrBranch : (M.code txt).instr (base + 2) = some (.branch 8 (base + 4))
  instrJumpFail : (M.code txt).instr (base + 3) = some (.jump (base + 9))
  instrConst2 : (M.code txt).instr (base + 4) = some (.const 2 7)
  instrConst4 : (M.code txt).instr (base + 5) = some (.const 4 0)
  instrStore : (M.code txt).instr (base + 6) = some (.store 1 4 2 .sc 0 1 none)
  instrLoad : (M.code txt).instr (base + 7) = some (.load 3 1 4 .sc 0 1)
  instrArith : (M.code txt).instr (base + 8) = some (.arith .add 3 3 2)
  instrSend : (M.code txt).instr (base + 9) = some (.send 0 0 0 0 false none)
  instrJump : (M.code txt).instr (base + 10) = some (.jump (base + 9))
  instrCases : ∀ pc i, (M.code txt).instr pc = some i →
    (pc = base ∧ i = .const 0 512) ∨
    (pc = base + 1 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = base + 2 ∧ i = .branch 8 (base + 4)) ∨
    (pc = base + 3 ∧ i = .jump (base + 9)) ∨
    (pc = base + 4 ∧ i = .const 2 7) ∨
    (pc = base + 5 ∧ i = .const 4 0) ∨
    (pc = base + 6 ∧ i = .store 1 4 2 .sc 0 1 none) ∨
    (pc = base + 7 ∧ i = .load 3 1 4 .sc 0 1) ∨
    (pc = base + 8 ∧ i = .arith .add 3 3 2) ∨
    (pc = base + 9 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = base + 10 ∧ i = .jump (base + 9))
  instrNoneAbove : ∀ pc, base + 11 ≤ pc → (M.code txt).instr pc = none
  outsideF : ∀ c, (M.decl txt).outside c = false
  qlabelF : ∀ q, (M.decl txt).qlabel q = 0
  protocolF : ∀ ch, (M.decl txt).protocol ch = none
  reachF : ∀ c, (M.decl txt).reach c = none
  budgetF : ∀ d, (M.decl txt).budget d = none
  memLimitF : ∀ d, (M.decl txt).memLimit d = none
  holdLimitF : ∀ l, (M.decl txt).holdLimit l = none
  recoverF : ∀ w, (M.decl txt).recover w = true
  constDurationF : (M.decl txt).constDuration = none
  deterministicF : (M.decl txt).deterministic = false
  faultsF : (M.decl txt).faults = none
  randomF : ∀ q, (M.decl txt).random q = []
  endsF : (M.decl txt).ends = []
  terminatesF : ∀ c, (M.decl txt).terminates c = false
  expectedF : ∀ c, (M.decl txt).expected c = none
  privacyF : ∀ q, (M.decl txt).privacy q = none
  guessF : ∀ q, (M.decl txt).guess q = none
  shareF : ∀ d, (M.decl txt).share d = none
  domainsF : ∀ c, M.initDom txt c = 0
  durableF : durableOfText txt = none
  devicesF : devicesOfText txt = []
  rowsFF : ∀ h, M.rowsHold txt h → h.faults = false ∧ h.cpuFaults = false

/-- Every instruction of `p_mem` is one of its eleven body forms. -/
theorem mem_elaborate_instr_cases {pc : Nat} {i : Instr}
    (hi : (elaborateText p_mem).instr pc = some i) :
    (pc = pMemD.length ∧ i = .const 0 512) ∨
    (pc = pMemD.length + 1 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
    (pc = pMemD.length + 2 ∧ i = .branch 8 (pMemD.length + 4)) ∨
    (pc = pMemD.length + 3 ∧ i = .jump (pMemD.length + 9)) ∨
    (pc = pMemD.length + 4 ∧ i = .const 2 7) ∨
    (pc = pMemD.length + 5 ∧ i = .const 4 0) ∨
    (pc = pMemD.length + 6 ∧ i = .store 1 4 2 .sc 0 1 none) ∨
    (pc = pMemD.length + 7 ∧ i = .load 3 1 4 .sc 0 1) ∨
    (pc = pMemD.length + 8 ∧ i = .arith .add 3 3 2) ∨
    (pc = pMemD.length + 9 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = pMemD.length + 10 ∧ i = .jump (pMemD.length + 9)) := by
  have hpcases : pc = pMemD.length ∨ pc = pMemD.length + 1 ∨ pc = pMemD.length + 2 ∨
      pc = pMemD.length + 3 ∨ pc = pMemD.length + 4 ∨ pc = pMemD.length + 5 ∨
      pc = pMemD.length + 6 ∨ pc = pMemD.length + 7 ∨ pc = pMemD.length + 8 ∨
      pc = pMemD.length + 9 ∨ pc = pMemD.length + 10 := by
    by_contra hcon
    push_neg at hcon
    have hnone : (elaborateText p_mem).instr pc = none := by
      by_cases hlt : pc < pMemD.length
      · exact elaborateText_printTextOf_instr_header (ds := pMemD) (ss := pMemS)
          pMem_textOk pMem_ne (j := pc) hlt
      · have hplaced := placed_printTextOf (ds := pMemD) (ss := pMemS)
          pMem_textOk pMem_ne
        have hplen : (placed p_mem).length = pMemD.length + 11 := by
          show (placed (printTextOf pMemD pMemS)).length = pMemD.length + 11
          rw [hplaced]
          simp only [pMemS, List.length_map, List.length_range, List.length_cons,
            List.length_nil]
        have hpc8 : pMemD.length + 11 ≤ pc := by omega
        simp only [elaborateText]
        rw [List.getElem?_eq_none_iff.mpr (by omega)]
        rfl
    rw [hnone] at hi
    cases hi
  rcases hpcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := pMem_code 0 (.const (.num 0) 512) rfl
    simp only [Nat.add_zero, elaborateStmt, elaborateOperand]
      at h
    exact Or.inl ⟨rfl, Option.some.inj (hi.symm.trans h)⟩
  · have h := pMem_code 1 (.allocS (.num 1) (.num 8) (.num 0) 0 0 0 false) rfl
    simp only [elaborateStmt, elaborateOperand, Nat.zero_add]
      at h
    exact Or.inr (Or.inl ⟨rfl, Option.some.inj (hi.symm.trans h)⟩)
  · have h := pMem_code 2 (.branch (.num 8) (pMemD.length + 4)) rfl
    simp only [elaborateStmt, elaborateOperand, Nat.zero_add]
      at h
    exact Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj (hi.symm.trans h)⟩))
  · have h := pMem_code 3 (.jump (pMemD.length + 9)) rfl
    simp only [elaborateStmt, elaborateOperand, Nat.zero_add]
    at h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj (hi.symm.trans h)⟩)))
  · have h := pMem_code 4 (.const (.num 2) 7) rfl
    simp only [elaborateStmt, elaborateOperand, Nat.zero_add]
    at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
      Option.some.inj (hi.symm.trans h)⟩))))
  · have h := pMem_code 5 (.const (.num 4) 0) rfl
    simp only [elaborateStmt, elaborateOperand, Nat.zero_add]
    at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
      Option.some.inj (hi.symm.trans h)⟩)))))
  · have h := pMem_code 6 (.store (.num 1) (.num 4) (.num 2) .sc 0 1 none) rfl
    simp only [elaborateStmt, elaborateOperand, Nat.zero_add, Option.map_none] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
      Option.some.inj (hi.symm.trans h)⟩))))))
  · have h := pMem_code 7 (.load (.num 3) (.num 1) (.num 4) .sc 0 1) rfl
    simp only [elaborateStmt, elaborateOperand, Nat.zero_add]
    at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
      Option.some.inj (hi.symm.trans h)⟩)))))))
  · have h := pMem_code 8 (.arith .add (.num 3) (.num 3) (.num 2)) rfl
    simp only [elaborateStmt, elaborateOperand, Nat.zero_add]
    at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
      Option.some.inj (hi.symm.trans h)⟩))))))))
  · have h := pMem_code 9 (.send (.num 0) (.num 0) 0 0 false none) rfl
    simp only [elaborateStmt, elaborateOperand, Nat.zero_add, Option.map_none] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, Option.some.inj (hi.symm.trans h)⟩)))))))))
  · have h := pMem_code 10 (.jump (pMemD.length + 9)) rfl
    simp only [elaborateStmt, elaborateOperand, Nat.zero_add]
    at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨rfl, Option.some.inj (hi.symm.trans h)⟩)))))))))

/-- No instruction of `p_mem` stands at or above `pMemD.length + 11`. -/
theorem mem_elaborate_instr_none_above {pc : Nat} (hpc : pMemD.length + 11 ≤ pc) :
    (elaborateText p_mem).instr pc = none := by
  have hplaced := placed_printTextOf (ds := pMemD) (ss := pMemS)
    pMem_textOk pMem_ne
  have hplen : (placed p_mem).length = pMemD.length + 11 := by
    show (placed (printTextOf pMemD pMemS)).length = pMemD.length + 11
    rw [hplaced]
    simp only [pMemS, List.length_map, List.length_range, List.length_cons,
      List.length_nil]
  simp only [elaborateText]
  rw [List.getElem?_eq_none_iff.mpr (by omega)]
  rfl

/-- The facts of `p_mem` under a model elaborating by `elaborateText`. -/
theorem memFacts_p_mem {M : CodeModel} (hE : M.elaborate = elaborateText) :
    MemFacts M p_mem pMemD.length := by
  have hdev : devicesOfText p_mem = [] := by
    show devicesOfText (printTextOf pMemD pMemS) = []
    rw [devicesOfText_printTextOf pMem_declPrintable pMem_textOk pMem_ne]
    simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append, List.filterMap_cons,
      List.filterMap_nil, List.foldl_cons, List.foldl_nil]
  have hcode : M.code p_mem = elaborateText p_mem := by
    simp only [CodeModel.code, hE, hdev, Gabbro.Core.LibAB.withDevices]
  have hentry : ∀ c, (elaborateText p_mem).entry c = pMemD.length := by
    intro c
    have h := entry_printTextOf_default pMem_declPrintable pMem_textOk pMem_ne c (by
      simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append, List.filterMap_cons,
        List.filterMap_nil, List.find?_nil])
    exact h
  have hcases : ∀ pc i, (elaborateText p_mem).instr pc = some i →
      (pc = pMemD.length ∧ i = .const 0 512) ∨
      (pc = pMemD.length + 1 ∧ i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) ∨
      (pc = pMemD.length + 2 ∧ i = .branch 8 (pMemD.length + 4)) ∨
      (pc = pMemD.length + 3 ∧ i = .jump (pMemD.length + 9)) ∨
      (pc = pMemD.length + 4 ∧ i = .const 2 7) ∨
      (pc = pMemD.length + 5 ∧ i = .const 4 0) ∨
      (pc = pMemD.length + 6 ∧ i = .store 1 4 2 .sc 0 1 none) ∨
      (pc = pMemD.length + 7 ∧ i = .load 3 1 4 .sc 0 1) ∨
      (pc = pMemD.length + 8 ∧ i = .arith .add 3 3 2) ∨
      (pc = pMemD.length + 9 ∧ i = .send 0 0 0 0 false none) ∨
      (pc = pMemD.length + 10 ∧ i = .jump (pMemD.length + 9)) :=
    fun pc i hi => mem_elaborate_instr_cases hi
  have hrows : M.rowsOf p_mem = [7, 3, 18] ++ m1Rows := by
    have hno : ¬ ((∃ pc r k d pu, (M.code p_mem).instr pc = some (.mac r k d pu)) ∨
        (∃ pc k n pu al, (M.code p_mem).instr pc = some (.crypto k n pu al)) ∨
        (∃ pc k d, (M.code p_mem).instr pc = some (.wrap k d)) ∨
        (∃ pc k sz lb pu ly ex, (M.code p_mem).instr pc =
          some (.alloc k sz lb 1 pu ly ex)) ∨
        ∃ pc k st sz lb pu ly ex, (M.code p_mem).instr pc =
          some (.allocS k st sz lb 1 pu ly ex)) := by
      rw [hcode]
      rintro (⟨pc, r, k, d, pu, hi⟩ | ⟨pc, k, n, pu, al, hi⟩ | ⟨pc, k, d, hi⟩ |
        ⟨pc, k, sz, lb, pu, ly, ex, hi⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hi⟩) <;>
        rcases hcases pc _ hi with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ |
          ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
    have hnoct : ¬ ∃ pc r a b, (M.code p_mem).instr pc = some (.ctEq r a b) := by
      rw [hcode]
      rintro ⟨pc, r, a, b, hi⟩
      rcases hcases pc _ hi with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ |
        ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
    have hblind : ((S.osCatalogue (osOfText p_mem)).map fun c => c.io.blind).getD
        false = false := by
      rw [pMem_text.2.2.1]
      rfl
    have hfaults : (M.decl p_mem).faults = none := pMem_decl.2
    exact pMem_text.2.1
  have hi0 : (elaborateText p_mem).instr pMemD.length = some (.const 0 512) := by
    have h := pMem_code 0 (.const (.num 0) 512) rfl
    simpa only [Nat.add_zero, elaborateStmt, elaborateOperand] using h
  have hi1 : (elaborateText p_mem).instr (pMemD.length + 1) =
      some (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) := by
    have h := pMem_code 1 (.allocS (.num 1) (.num 8) (.num 0) 0 0 0 false) rfl
    simpa only [Nat.zero_add, elaborateStmt, elaborateOperand]
      using h
  have hib : (elaborateText p_mem).instr (pMemD.length + 2) =
      some (.branch 8 (pMemD.length + 4)) := by
    have h := pMem_code 2 (.branch (.num 8) (pMemD.length + 4)) rfl
    simpa only [Nat.zero_add, elaborateStmt, elaborateOperand]
      using h
  have hij : (elaborateText p_mem).instr (pMemD.length + 3) =
      some (.jump (pMemD.length + 9)) := by
    have h := pMem_code 3 (.jump (pMemD.length + 9)) rfl
    simpa only [Nat.zero_add, elaborateStmt, elaborateOperand]
      using h
  have hi2 : (elaborateText p_mem).instr (pMemD.length + 4) = some (.const 2 7) := by
    have h := pMem_code 4 (.const (.num 2) 7) rfl
    simpa only [Nat.zero_add, elaborateStmt, elaborateOperand]
      using h
  have hi3 : (elaborateText p_mem).instr (pMemD.length + 5) = some (.const 4 0) := by
    have h := pMem_code 5 (.const (.num 4) 0) rfl
    simpa only [Nat.zero_add, elaborateStmt, elaborateOperand]
      using h
  have hi4 : (elaborateText p_mem).instr (pMemD.length + 6) =
      some (.store 1 4 2 .sc 0 1 none) := by
    have h := pMem_code 6 (.store (.num 1) (.num 4) (.num 2) .sc 0 1 none) rfl
    simpa only [Nat.zero_add, elaborateStmt, elaborateOperand, Option.map_none] using h
  have hi5 : (elaborateText p_mem).instr (pMemD.length + 7) =
      some (.load 3 1 4 .sc 0 1) := by
    have h := pMem_code 7 (.load (.num 3) (.num 1) (.num 4) .sc 0 1) rfl
    simpa only [Nat.zero_add, elaborateStmt, elaborateOperand]
      using h
  have hi6 : (elaborateText p_mem).instr (pMemD.length + 8) =
      some (.arith .add 3 3 2) := by
    have h := pMem_code 8 (.arith .add (.num 3) (.num 3) (.num 2)) rfl
    simpa only [Nat.zero_add, elaborateStmt, elaborateOperand]
      using h
  have hi7 : (elaborateText p_mem).instr (pMemD.length + 9) =
      some (.send 0 0 0 0 false none) := by
    have h := pMem_code 9 (.send (.num 0) (.num 0) 0 0 false none) rfl
    simpa only [Nat.zero_add, elaborateStmt, elaborateOperand, Option.map_none] using h
  have hi8 : (elaborateText p_mem).instr (pMemD.length + 10) =
      some (.jump (pMemD.length + 9)) := by
    have h := pMem_code 10 (.jump (pMemD.length + 9)) rfl
    simpa only [Nat.zero_add, elaborateStmt, elaborateOperand]
      using h
  refine ⟨hcode, fun c => by rw [hcode]; exact hentry c, by rw [hcode]; exact hi0,
    by rw [hcode]; exact hi1, by rw [hcode]; exact hib, by rw [hcode]; exact hij,
    by rw [hcode]; exact hi2, by rw [hcode]; exact hi3, by rw [hcode]; exact hi4,
    by rw [hcode]; exact hi5, by rw [hcode]; exact hi6, by rw [hcode]; exact hi7,
    by rw [hcode]; exact hi8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pc i hi
    rw [hcode] at hi
    exact hcases pc i hi
  · intro pc hpc
    rw [hcode]
    exact mem_elaborate_instr_none_above hpc
  · intro c
    show (Decl.ofText (printTextOf pMemD pMemS)).outside c = false
    rw [decl_outside_printTextOf pMem_declPrintable pMem_textOk pMem_ne]
    simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append, List.any_cons, List.any_nil, Bool.false_or]
  · intro q
    show (Decl.ofText (printTextOf pMemD pMemS)).qlabel q = 0
    rw [decl_qlabel_printTextOf pMem_declPrintable pMem_textOk pMem_ne]
    simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
  · intro ch
    show (Decl.ofText (printTextOf pMemD pMemS)).protocol ch = none
    rw [decl_protocol_printTextOf pMem_declPrintable pMem_textOk pMem_ne]
    simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
  · intro c
    show (Decl.ofText (printTextOf pMemD pMemS)).reach c = none
    rw [decl_reach_printTextOf pMem_declPrintable pMem_textOk pMem_ne]
    simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append, List.any_cons,
      List.any_nil, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  · intro d
    show (Decl.ofText (printTextOf pMemD pMemS)).budget d = none
    rw [decl_budget_printTextOf pMem_declPrintable pMem_textOk pMem_ne]
    simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
  · intro d
    show (Decl.ofText (printTextOf pMemD pMemS)).memLimit d = none
    rw [decl_memLimit_printTextOf pMem_declPrintable pMem_textOk pMem_ne]
    simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
  · intro l
    show (Decl.ofText (printTextOf pMemD pMemS)).holdLimit l = none
    rw [decl_holdLimit_printTextOf pMem_declPrintable pMem_textOk pMem_ne]
    simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
  · intro w
    show (Decl.ofText (printTextOf pMemD pMemS)).recover w = true
    rw [decl_recover_printTextOf pMem_declPrintable pMem_textOk pMem_ne]
    simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append, List.all_cons, List.all_nil, Bool.true_and]
  · show (Decl.ofText (printTextOf pMemD pMemS)).constDuration = none
    rw [decl_constDuration_printTextOf pMem_declPrintable pMem_textOk pMem_ne]
    simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
  · exact pMem_decl.1
  · exact pMem_decl.2
  · intro q
    show (Decl.ofText (printTextOf pMemD pMemS)).random q = []
    rw [decl_random_printTextOf pMem_declPrintable pMem_textOk pMem_ne]
    simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
  · show (Decl.ofText (printTextOf pMemD pMemS)).ends = []
    rw [decl_ends_printTextOf pMem_declPrintable pMem_textOk pMem_ne]
    simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append, List.filterMap_cons, List.filterMap_nil]
  · intro c
    show (Decl.ofText (printTextOf pMemD pMemS)).terminates c = false
    rw [decl_terminates_printTextOf pMem_declPrintable pMem_textOk pMem_ne]
    simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append, List.any_cons, List.any_nil, Bool.false_or]
  · intro c
    show (Decl.ofText (printTextOf pMemD pMemS)).expected c = none
    rw [decl_expected_printTextOf pMem_declPrintable pMem_textOk pMem_ne]
    simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
  · intro q
    show (Decl.ofText (printTextOf pMemD pMemS)).privacy q = none
    rw [decl_privacy_printTextOf pMem_declPrintable pMem_textOk pMem_ne]
    simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
  · intro q
    show (Decl.ofText (printTextOf pMemD pMemS)).guess q = none
    rw [decl_guess_printTextOf pMem_declPrintable pMem_textOk pMem_ne]
    simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
  · intro d
    show (Decl.ofText (printTextOf pMemD pMemS)).share d = none
    rw [decl_share_printTextOf pMem_declPrintable pMem_textOk pMem_ne]
    simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
  · intro c
    show domainsOfText (printTextOf pMemD pMemS) c = 0
    rw [domainsOfText_printTextOf pMem_declPrintable pMem_textOk pMem_ne]
    simp only [pMemD, m1RowDecls_eq, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
  · exact pMem_text.2.2.2.2
  · exact hdev
  · intro h hr
    have h7 : (catalogue 7).holds h := hr.1 7 (by rw [hrows]; exact List.mem_cons_self)
    have h3 : (catalogue 3).holds h :=
      hr.1 3 (by rw [hrows]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨h3, h7⟩

end Gabbro.Core.Goal.M1.Inout
