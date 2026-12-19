module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The device-tail and last-instruction named refuters (NV:337, NV:338, NV:340,
  NV:342): instructions at or past the device base, jump and branch targets not
  below it, and a sending form just before it.
-/

/-- The header of the device-tail refuters: devices start at line `1`. -/
def r337D : List DeclLine := [.deviceBase 1]

/-- Their body: the sending loop from line `1`. -/
def r337S : List Stmt := [p0Send, .jump 1]

/-- The device-tail refuter text (NV:337 and NV:338 share the body shape; NV:338 uses
    `r338` below). -/
def r337 : String := printTextOf r337D r337S

theorem r337_ne : r337D.length + r337S.length ≠ 0 := by
  simp only [r337D, r337S, List.length_cons, List.length_nil]; omega

theorem r337_declPrintable : ∀ d ∈ r337D, DeclPrintable d := by
  intro d hd
  simp only [r337D, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  exact True.intro

theorem r337_textOk : ∀ s ∈ r337S, StmtTextOk s := by
  intro s hs
  simp only [r337S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_p0Send
  · exact stmtTextOk_jump

theorem r337_h54 : ∀ s ∈ r337S, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r337S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_p0Send, p0Send, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_jump, printStmt]; rfl

/-- The declarations of `r337` are well formed. -/
theorem r337_decls : DeclsWellFormed r337 := by
  refine declsWellFormed_printTextOf r337_declPrintable r337_textOk r337_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r337_h54 <;>
    ((repeat intro) <;> simp_all only [r337D, r337S, List.mem_cons, List.not_mem_nil, or_false,
      false_or, reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq, DeclLine.deviceBase.injEq,
      DeclLine.entry.injEq, DeclLine.share.injEq, List.length_cons, List.length_nil, exists_false, false_and,
      and_false, not_false_eq_true, List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some,
      List.append_nil, List.nodup_cons, List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (simp only [r337D, List.filterMap_cons, List.filterMap_nil, DeclLine.key,
      Option.toList_some, List.append_nil, List.nodup_cons, List.nodup_nil,
      List.not_mem_nil, not_false_eq_true, and_true])

/-- `r337` is a well-formed text. -/
theorem r337_wellFormed : WellFormedText r337 := by
  refine wellFormedText_printTextOf r337_declPrintable r337_textOk r337_ne r337_decls rfl
    ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r337S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [p0Send, Stmt.send.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩
      · simp only [Stmt.jump.injEq] at h
        subst h
        exact ⟨by simp only [r337D, List.length_cons, List.length_nil]; omega,
          by simp only [r337D, r337S, List.length_cons, List.length_nil]; omega⟩
      · simp only [Stmt.branch.injEq, reduceCtorEq, or_false] at h
  · intro c l hl
    simp only [r337D, List.mem_cons, List.not_mem_nil, or_false] at hl
    simp only [DeclLine.entry.injEq, reduceCtorEq] at hl

/-- The device base of `r337` is `1`. -/
theorem r337_base : deviceBaseOfText r337 = 1 := by
  show deviceBaseOfText (printTextOf r337D r337S) = 1
  rw [deviceBaseOfText_printTextOf r337_declPrintable r337_textOk r337_ne]
  rfl

/-- NV:337: a refused well-formed text with an instruction at or past its device base. -/
theorem k3m1_nv337 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r337 = false) :
    ∃ p, ¬ M.accepts p ∧ WellFormedText p ∧
      ¬ (∀ a, deviceBaseOfText p ≤ a → (M.elaborate p).instr a = none) := by
  refine ⟨r337, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r337_wellFormed, ?_⟩
  intro hall
  have hinstr := elaborateText_printTextOf_instr r337_textOk r337_ne
    (i := 0) (s := p0Send) (by rfl)
  simp only [r337D, List.length_cons, List.length_nil, elaborateStmt_p0Send] at hinstr
  rw [hE] at hall
  have hinstr' : (elaborateText r337).instr 1 = some (.send 0 0 0 0 false none) :=
    hinstr
  have hnone := hall 1 (by rw [r337_base])
  rw [hinstr'] at hnone
  cases hnone

/-- The jump-target refuter header: devices start at line `3`. -/
def r338D : List DeclLine := [.deviceBase 3]

/-- Its body: a jump to line `3` (the device base), then a sending form. -/
def r338S : List Stmt := [.jump 3, p0Send, p0Send, .stop]

/-- The jump-target refuter text. -/
def r338 : String := printTextOf r338D r338S

theorem r338_ne : r338D.length + r338S.length ≠ 0 := by
  simp only [r338D, r338S, List.length_cons, List.length_nil]; omega

theorem r338_declPrintable : ∀ d ∈ r338D, DeclPrintable d := by
  intro d hd
  simp only [r338D, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  exact True.intro

theorem r338_textOk : ∀ s ∈ r338S, StmtTextOk s := by
  intro s hs
  simp only [r338S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact stmtTextOk_jump
  · exact stmtTextOk_p0Send
  · exact stmtTextOk_p0Send
  · exact stmtTextOk_stop

theorem r338_h54 : ∀ s ∈ r338S, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r338S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_jump, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_p0Send, p0Send, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_p0Send, p0Send, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_stop, printStmt]; rfl

/-- The declarations of `r338` are well formed. -/
theorem r338_decls : DeclsWellFormed r338 := by
  refine declsWellFormed_printTextOf r338_declPrintable r338_textOk r338_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r338_h54 <;>
    ((repeat intro) <;> simp_all only [r338D, r338S, List.mem_cons, List.not_mem_nil, or_false,
      false_or, reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq, DeclLine.deviceBase.injEq,
      DeclLine.entry.injEq, DeclLine.share.injEq, List.length_cons, List.length_nil, exists_false, false_and,
      and_false, not_false_eq_true, List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some,
      List.append_nil, List.nodup_cons, List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (simp only [r338D, List.filterMap_cons, List.filterMap_nil, DeclLine.key,
      Option.toList_some, List.append_nil, List.nodup_cons, List.nodup_nil,
      List.not_mem_nil, not_false_eq_true, and_true])

/-- `r338` is a well-formed text: its jump targets the last line, at the device base. -/
theorem r338_wellFormed : WellFormedText r338 := by
  refine wellFormedText_printTextOf r338_declPrintable r338_textOk r338_ne r338_decls rfl
    ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r338S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · rcases hst with h | ⟨r, h⟩
      · simp only [Stmt.jump.injEq] at h
        subst h
        exact ⟨show (1 : Nat) ≤ 3 by omega, show (3 : Nat) < 1 + 4 by omega⟩
      · simp only [Stmt.branch.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [p0Send, Stmt.send.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [p0Send, Stmt.send.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;> simp only [reduceCtorEq] at h
  · intro c l hl
    simp only [r338D, List.mem_cons, List.not_mem_nil, or_false] at hl
    simp only [DeclLine.entry.injEq, reduceCtorEq] at hl

/-- The device base of `r338` is `3`. -/
theorem r338_base : deviceBaseOfText r338 = 3 := by
  show deviceBaseOfText (printTextOf r338D r338S) = 3
  rw [deviceBaseOfText_printTextOf r338_declPrintable r338_textOk r338_ne]
  rfl

/-- No devices are declared in `r338`. -/
theorem r338_devices : devicesOfText r338 = [] := by
  show devicesOfText (printTextOf r338D r338S) = []
  rw [devicesOfText_printTextOf r338_declPrintable r338_textOk r338_ne]
  rfl

/-- NV:338: a refused well-formed text with a jump below the device base to the base. -/
theorem k3m1_nv338 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r338 = false) :
    ∃ p, ¬ M.accepts p ∧ WellFormedText p ∧
      ¬ (∀ pc t, pc < deviceBaseOfText p → (M.code p).instr pc = some (.jump t) →
        t < deviceBaseOfText p) := by
  refine ⟨r338, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r338_wellFormed, ?_⟩
  intro hall
  have hinstr : (M.code r338).instr 1 = some (.jump 3) := by
    show (M.code (printTextOf r338D r338S)).instr 1 = some (.jump 3)
    rw [code_eq_elaborate hE r338_devices]
    have h := elaborateText_printTextOf_instr r338_textOk r338_ne
      (i := 0) (s := .jump 3) (by rfl)
    simp only [r338D, List.length_cons, List.length_nil] at h
    exact h
  have hlt := hall 1 3 (by rw [r338_base]; omega) hinstr
  rw [r338_base] at hlt
  omega

/-- The branch-target refuter body: a branch to line `3`, then a sending form. -/
def r340S : List Stmt := [.branch (.num 0) 3, p0Send, p0Send, .stop]

/-- The branch-target refuter text (header as `r338`). -/
def r340 : String := printTextOf r338D r340S

theorem r340_ne : r338D.length + r340S.length ≠ 0 := by
  simp only [r338D, r340S, List.length_cons, List.length_nil]; omega

theorem r340_textOk : ∀ s ∈ r340S, StmtTextOk s := by
  intro s hs
  simp only [r340S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact stmtTextOk_branch
  · exact stmtTextOk_p0Send
  · exact stmtTextOk_p0Send
  · exact stmtTextOk_stop

theorem r340_h54 : ∀ s ∈ r340S, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r340S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_branch, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_p0Send, p0Send, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_p0Send, p0Send, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_stop, printStmt]; rfl

/-- The declarations of `r340` are well formed. -/
theorem r340_decls : DeclsWellFormed r340 := by
  refine declsWellFormed_printTextOf r338_declPrintable r340_textOk r340_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r340_h54 <;>
    ((repeat intro) <;> simp_all only [r338D, r340S, List.mem_cons, List.not_mem_nil, or_false,
      false_or, reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq, DeclLine.deviceBase.injEq,
      DeclLine.entry.injEq, DeclLine.share.injEq, List.length_cons, List.length_nil, exists_false, false_and,
      and_false, not_false_eq_true, List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some,
      List.append_nil, List.nodup_cons, List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (simp only [r338D, List.filterMap_cons, List.filterMap_nil, DeclLine.key,
      Option.toList_some, List.append_nil, List.nodup_cons, List.nodup_nil,
      List.not_mem_nil, not_false_eq_true, and_true])

/-- `r340` is a well-formed text: its branch targets the halt address at its end. -/
theorem r340_wellFormed : WellFormedText r340 := by
  refine wellFormedText_printTextOf r338_declPrintable r340_textOk r340_ne r340_decls rfl
    ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r340S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · rcases hst with h | ⟨r, h⟩
      · simp only [Stmt.jump.injEq, reduceCtorEq, or_false] at h
      · simp only [Stmt.branch.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨show (1 : Nat) ≤ 3 by omega, show (3 : Nat) < 1 + 4 by omega⟩
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [p0Send, Stmt.send.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [p0Send, Stmt.send.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩ <;> simp only [reduceCtorEq] at h
  · intro c l hl
    simp only [r338D, List.mem_cons, List.not_mem_nil, or_false] at hl
    simp only [DeclLine.entry.injEq, reduceCtorEq] at hl

/-- No devices are declared in `r340`. -/
theorem r340_devices : devicesOfText r340 = [] := by
  show devicesOfText (printTextOf r338D r340S) = []
  rw [devicesOfText_printTextOf r338_declPrintable r340_textOk r340_ne]
  rfl

/-- NV:340: a refused well-formed text with a branch below the device base to the base. -/
theorem k3m1_nv340 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r340 = false) :
    ∃ p, ¬ M.accepts p ∧ WellFormedText p ∧
      ¬ (∀ pc r t, pc < deviceBaseOfText p → (M.code p).instr pc = some (.branch r t) →
        t < deviceBaseOfText p) := by
  refine ⟨r340, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r340_wellFormed, ?_⟩
  intro hall
  have hinstr : (M.code r340).instr 1 = some (.branch 0 3) := by
    show (M.code (printTextOf r338D r340S)).instr 1 = some (.branch 0 3)
    rw [code_eq_elaborate hE r340_devices]
    have h := elaborateText_printTextOf_instr r340_textOk r340_ne
      (i := 0) (s := .branch (.num 0) 3) (by rfl)
    simp only [r338D, List.length_cons, List.length_nil] at h
    exact h
  have hbase : deviceBaseOfText r340 = 3 := by
    show deviceBaseOfText (printTextOf r338D r340S) = 3
    rw [deviceBaseOfText_printTextOf r338_declPrintable r340_textOk r340_ne]
    rfl
  have hlt := hall 1 0 3 (by rw [hbase]; omega) hinstr
  rw [hbase] at hlt
  omega

/-- The last-instruction refuter header: devices start at line `2`. -/
def r342D : List DeclLine := [.deviceBase 2]

/-- Its body: one sending form at line `1`, just before the device base. -/
def r342S : List Stmt := [p0Send, .stop]

/-- The last-instruction refuter text. -/
def r342 : String := printTextOf r342D r342S

theorem r342_ne : r342D.length + r342S.length ≠ 0 := by
  simp only [r342D, r342S, List.length_cons, List.length_nil]; omega

theorem r342_declPrintable : ∀ d ∈ r342D, DeclPrintable d := by
  intro d hd
  simp only [r342D, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  exact True.intro

theorem r342_textOk : ∀ s ∈ r342S, StmtTextOk s := by
  intro s hs
  simp only [r342S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_p0Send
  · exact stmtTextOk_stop

theorem r342_h54 : ∀ s ∈ r342S, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r342S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_p0Send, p0Send, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_stop, printStmt]; rfl

/-- The declarations of `r342` are well formed. -/
theorem r342_decls : DeclsWellFormed r342 := by
  refine declsWellFormed_printTextOf r342_declPrintable r342_textOk r342_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r342_h54 <;>
    ((repeat intro) <;> simp_all only [r342D, r342S, List.mem_cons, List.not_mem_nil, or_false,
      false_or, reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq, DeclLine.deviceBase.injEq,
      DeclLine.entry.injEq, DeclLine.share.injEq, List.length_cons, List.length_nil, exists_false, false_and,
      and_false, not_false_eq_true, List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some,
      List.append_nil, List.nodup_cons, List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (simp only [r342D, List.filterMap_cons, List.filterMap_nil, DeclLine.key,
      Option.toList_some, List.append_nil, List.nodup_cons, List.nodup_nil,
      List.not_mem_nil, not_false_eq_true, and_true])

/-- `r342` is a well-formed text. -/
theorem r342_wellFormed : WellFormedText r342 := by
  refine wellFormedText_printTextOf r342_declPrintable r342_textOk r342_ne r342_decls rfl
    ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r342S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [p0Send, Stmt.send.injEq, reduceCtorEq] at h
    · rcases hst with h | ⟨r, h⟩ <;> simp only [reduceCtorEq] at h
  · intro c l hl
    simp only [r342D, List.mem_cons, List.not_mem_nil, or_false] at hl
    simp only [DeclLine.entry.injEq, reduceCtorEq] at hl

/-- No devices are declared in `r342`. -/
theorem r342_devices : devicesOfText r342 = [] := by
  show devicesOfText (printTextOf r342D r342S) = []
  rw [devicesOfText_printTextOf r342_declPrintable r342_textOk r342_ne]
  rfl

/-- NV:342: a refused well-formed text whose last instruction before the device base is
    neither a jump nor a stop. -/
theorem k3m1_nv342 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r342 = false) :
    ∃ p, ¬ M.accepts p ∧ WellFormedText p ∧
      ¬ (∀ pc i, pc + 1 = deviceBaseOfText p → (M.code p).instr pc = some i →
        (∃ t, i = .jump t) ∨ i = .stop) := by
  refine ⟨r342, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r342_wellFormed, ?_⟩
  intro hall
  have hbase : deviceBaseOfText r342 = 2 := by
    show deviceBaseOfText (printTextOf r342D r342S) = 2
    rw [deviceBaseOfText_printTextOf r342_declPrintable r342_textOk r342_ne]
    rfl
  have hinstr : (M.code r342).instr 1 = some (.send 0 0 0 0 false none) := by
    show (M.code (printTextOf r342D r342S)).instr 1 = some (.send 0 0 0 0 false none)
    rw [code_eq_elaborate hE r342_devices]
    have h := elaborateText_printTextOf_instr r342_textOk r342_ne
      (i := 0) (s := p0Send) (by rfl)
    simp only [r342D, List.length_cons, List.length_nil, elaborateStmt_p0Send] at h
    exact h
  have hcase := hall 1 _ (by rw [hbase]) hinstr
  rcases hcase with ⟨t, ht⟩ | ht <;>
    simp only [Instr.send.injEq, reduceCtorEq] at ht

end Gabbro.Core.Goal.M1.RefNamed
