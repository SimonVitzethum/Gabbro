module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The code-shape named refuters (NV:334-342): the entry bound (NV:334), boundedness
  (NV:335), closedness (NV:336), the device tail (NV:337), jump and branch targets
  below the device base (NV:338, NV:340) and the last instruction before the device
  base (NV:342). Each is a refused well-formed printed text.
-/

/-- The header of the entry refuter: devices start at line `1`, context `0` enters at
    line `2`. -/
def r334D : List DeclLine := [.deviceBase 1, .entry 0 2]

/-- Its body: the sending loop from line `2`. -/
def r334S : List Stmt := [p0Send, .jump 2]

/-- The entry-bound refuter text. -/
def r334 : String := printTextOf r334D r334S

theorem r334_ne : r334D.length + r334S.length ≠ 0 := by
  simp only [r334D, r334S, List.length_cons, List.length_nil]; omega

theorem r334_declPrintable : ∀ d ∈ r334D, DeclPrintable d := by
  intro d hd
  simp only [r334D, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> exact True.intro

theorem r334_textOk : ∀ s ∈ r334S, StmtTextOk s := by
  intro s hs
  simp only [r334S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_p0Send
  · exact stmtTextOk_jump

theorem r334_h54 : ∀ s ∈ r334S, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r334S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_p0Send, p0Send, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_jump, printStmt]; rfl

/-- The declarations of `r334` are well formed. -/
theorem r334_decls : DeclsWellFormed r334 := by
  refine declsWellFormed_printTextOf r334_declPrintable r334_textOk r334_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r334_h54 <;>
    ((repeat intro) <;> simp_all only [r334D, r334S, List.mem_cons, List.not_mem_nil, or_false,
      false_or, reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq, DeclLine.deviceBase.injEq,
      DeclLine.entry.injEq, DeclLine.share.injEq, List.length_cons, List.length_nil, exists_false, false_and,
      and_false, not_false_eq_true, List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some,
      List.append_nil, List.nodup_cons, List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (simp only [r334D, List.filterMap_cons, List.filterMap_nil, DeclLine.key,
      Option.toList_some, List.append_nil, List.nodup_cons, List.nodup_nil,
      List.mem_singleton, Option.some.injEq, Prod.mk.injEq,
      List.not_mem_nil, not_false_eq_true, and_true] <;> omega)

/-- `r334` is a well-formed text. -/
theorem r334_wellFormed : WellFormedText r334 := by
  refine wellFormedText_printTextOf r334_declPrintable r334_textOk r334_ne r334_decls rfl
    ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r334S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [p0Send, Stmt.send.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩
      · simp only [Stmt.jump.injEq] at h
        subst h
        exact ⟨by simp only [r334D, List.length_cons, List.length_nil]; omega,
          by simp only [r334D, r334S, List.length_cons, List.length_nil]; omega⟩
      · simp only [Stmt.branch.injEq, reduceCtorEq, or_false] at h
  · intro c l hl
    simp only [r334D, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h | h
    · simp only [DeclLine.entry.injEq, reduceCtorEq] at h
    · simp only [DeclLine.entry.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp only [r334D, List.length_cons, List.length_nil]; omega,
        by simp only [r334D, r334S, List.length_cons, List.length_nil]; omega⟩

/-- NV:334: a refused well-formed text breaking the entry bound (its entry is not below
    the device base). -/
theorem k3m1_nv334 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r334 = false) :
    ∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ ¬ M.EntryBound p := by
  refine ⟨r334, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r334_wellFormed, ?_⟩
  intro hb
  have hmem : (0, 2) ∈ entriesOfText r334 := by
    show (0, 2) ∈ entriesOfText (printTextOf r334D r334S)
    rw [entriesOfText_printTextOf r334_declPrintable r334_textOk r334_ne]
    simp only [r334D, List.filterMap_cons, List.filterMap_nil, List.mem_cons,
      List.not_mem_nil, or_false]
  have hdev : (M.decl r334).device 0 = false := by
    show (Decl.ofText (printTextOf r334D r334S)).device 0 = false
    rw [decl_device_printTextOf r334_declPrintable r334_textOk r334_ne]
    rfl
  obtain ⟨-, hlt, -⟩ := hb.1 0 2 hmem hdev
  have hbase : deviceBaseOfText r334 = 1 := by
    show deviceBaseOfText (printTextOf r334D r334S) = 1
    rw [deviceBaseOfText_printTextOf r334_declPrintable r334_textOk r334_ne]
    rfl
  have haddr : addrOfText r334 2 = 2 := addrOfText_printTextOf r334_textOk r334_ne 2
  rw [haddr, hbase] at hlt
  omega

/-- The body of the boundedness refuter: a constant of `2 ^ 64`. -/
def r335S : List Stmt := [.const (.num 0) (2 ^ 64), .jump 0]

/-- The boundedness refuter text (no header). -/
def r335 : String := printTextOf [] r335S

theorem r335_ne : ([] : List DeclLine).length + r335S.length ≠ 0 := by
  simp only [r335S, List.length_cons, List.length_nil]; omega

theorem r335_textOk : ∀ s ∈ r335S, StmtTextOk s := by
  intro s hs
  simp only [r335S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_jump

theorem r335_h54 : ∀ s ∈ r335S, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r335S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_const, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_jump, printStmt]; rfl

/-- The declarations of `r335` are well formed (there are none). -/
theorem r335_decls : DeclsWellFormed r335 := by
  refine declsWellFormed_printTextOf (ds := []) (ss := r335S)
    (fun d hd => by cases hd) r335_textOk r335_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r335_h54 <;>
    ((repeat intro) <;> simp_all only [r335S, List.mem_cons, List.not_mem_nil, or_false, false_or,
      reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq, DeclLine.deviceBase.injEq, DeclLine.entry.injEq,
      DeclLine.share.injEq, List.length_cons, List.length_nil, exists_false, false_and, and_false, not_false_eq_true,
      List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some, List.append_nil, List.nodup_cons,
      List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (simp only [List.filterMap_nil, List.nodup_nil])

/-- `r335` is a well-formed text. -/
theorem r335_wellFormed : WellFormedText r335 := by
  refine wellFormedText_printTextOf (ds := []) (fun d hd => by cases hd) r335_textOk
    r335_ne r335_decls rfl ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r335S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.const.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩
      · simp only [Stmt.jump.injEq] at h
        subst h
        exact ⟨by simp only [List.length_nil]; omega,
          by simp only [r335S, List.length_cons, List.length_nil]; omega⟩
      · simp only [Stmt.branch.injEq, reduceCtorEq, or_false] at h
  · intro c l hl
    cases hl

/-- NV:335: a refused well-formed text whose code is not bounded. -/
theorem k3m1_nv335 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r335 = false) :
    ∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ ¬ Code.Bounded (M.code p) := by
  refine ⟨r335, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r335_wellFormed, ?_⟩
  intro hbdd
  have hdev : devicesOfText r335 = [] := by
    show devicesOfText (printTextOf [] r335S) = []
    rw [devicesOfText_printTextOf (fun d hd => by cases hd) r335_textOk r335_ne]
    rfl
  have hinstr : (M.code r335).instr 0 = some (.const 0 (2 ^ 64)) := by
    show (M.code (printTextOf [] r335S)).instr 0 = some (.const 0 (2 ^ 64))
    rw [code_eq_elaborate hE hdev]
    have h := elaborateText_printTextOf_instr (ds := ([] : List DeclLine))
      r335_textOk r335_ne (i := 0) (s := .const (.num 0) (2 ^ 64)) (by rfl)
    simp only [List.length_nil, Nat.zero_add] at h
    exact h
  have hbd := hbdd 0 _ hinstr
  simp only [Instr.Bounded] at hbd
  omega

/-- The closedness refuter body: one sending form and nothing after it. -/
def r336S : List Stmt := [p0Send]

/-- The closedness refuter text (no header). -/
def r336 : String := printTextOf [] r336S

theorem r336_ne : ([] : List DeclLine).length + r336S.length ≠ 0 := by
  simp only [r336S, List.length_cons, List.length_nil]; omega

theorem r336_textOk : ∀ s ∈ r336S, StmtTextOk s := by
  intro s hs
  simp only [r336S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  exact stmtTextOk_p0Send

theorem r336_h54 : ∀ s ∈ r336S, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r336S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  simp only [declareLine, wordsOf_printStmt stmtTextOk_p0Send, p0Send, printStmt]; rfl

/-- The declarations of `r336` are well formed (there are none). -/
theorem r336_decls : DeclsWellFormed r336 := by
  refine declsWellFormed_printTextOf (ds := []) (ss := r336S)
    (fun d hd => by cases hd) r336_textOk r336_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r336_h54 <;>
    ((repeat intro) <;> simp_all only [r336S, List.mem_cons, List.not_mem_nil, or_false, false_or,
      reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq, DeclLine.deviceBase.injEq, DeclLine.entry.injEq,
      DeclLine.share.injEq, List.length_cons, List.length_nil, exists_false, false_and, and_false, not_false_eq_true,
      List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some, List.append_nil, List.nodup_cons,
      List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (simp only [List.filterMap_nil, List.nodup_nil])

/-- The line forms of `r336`: the one sending line. -/
theorem r336_lineForms : lineForms r336 = [LineForm.atom p0Send] := by
  show lineForms (printTextOf [] r336S) = [LineForm.atom p0Send]
  rw [lineForms_printTextOf r336_textOk r336_ne]
  simp only [List.map_nil, List.nil_append, r336S, List.map_cons, List.map_nil]

/-- `r336` is not well formed: its only body line's fall-through is the halt address, which
    `lineReads` refuses. -/
theorem r336_not_wellFormed : ¬ WellFormedText r336 := by
  have hh : headerLen r336 = 0 := by
    show headerLen (printTextOf [] r336S) = 0
    rw [headerLen_printTextOf r336_textOk r336_ne]
    rfl
  intro hw
  have hreads := hw.2.2.1 0 (LineForm.atom p0Send) (by simp only [r336_lineForms,
    List.getElem?_cons_zero])
  rw [hh] at hreads
  rcases hreads with h | h
  · omega
  · have hplaced : (placed r336)[1]? = none := by
      show (placed (printTextOf [] r336S))[1]? = none
      rw [List.getElem?_eq_none_iff, placed_length_printTextOf r336_textOk r336_ne]
      simp only [r336S, List.length_cons, List.length_nil]
      omega
    have hfalse : lineReads r336 (lineForms r336)
        ((lineForms r336).map (LineForm.size (namedRegs r336) (tempBase r336))) 0
        (LineForm.atom p0Send) = false := by
      rw [r336_lineForms]
      dsimp only [lineReads, lineFragment, fragSuccsOkFrom, p0Send, Stmt.relocate,
        elaborateStmt, elaborateOperand, Instr.succs, Option.elim, LineForm.size, addrIn]
      simp only [List.take_zero, List.sum_nil, Nat.zero_sub, Nat.zero_add, Nat.add_zero,
        List.all_cons, List.all_nil, hplaced, Option.bind_none, Option.isSome_none,
        Bool.and_true, Bool.false_and]
    rw [hfalse] at h
    cases h

/-- NV:336: a refused text, refused only by the successor check of `lineReads` (every line past
    its header parses to a form), whose elaboration is not closed. -/
theorem k3m1_nv336 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r336 = false) :
    ∃ p, ¬ M.accepts p ∧ ¬ WellFormedText p ∧ ¬ Code.Closed (M.elaborate p) ∧
      ∀ f ∈ (lineForms p).drop (headerLen p), f ≠ .bad := by
  refine ⟨r336, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r336_not_wellFormed, ?_, ?_⟩
  intro hclosed
  rw [hE] at hclosed
  have hinstr : (elaborateText r336).instr 0 = some (.send 0 0 0 0 false none) := by
    have h := elaborateText_printTextOf_instr (ds := ([] : List DeclLine))
      r336_textOk r336_ne (i := 0) (s := p0Send) (by rfl)
    simp only [List.length_nil, Nat.zero_add, elaborateStmt_p0Send] at h
    exact h
  have hsucc := hclosed 0 _ hinstr 1 (List.mem_singleton.mpr rfl)
  have hnone : (elaborateText r336).instr 1 = none :=
    elaborateText_instr_none_ge r336_textOk r336_ne (by
      simp only [List.length_nil, r336S, List.length_cons, List.length_nil]; omega)
  exact hsucc hnone
  · intro f hf
    have hh : headerLen r336 = 0 := by
      show headerLen (printTextOf [] r336S) = 0
      rw [headerLen_printTextOf r336_textOk r336_ne]
      rfl
    rw [hh, r336_lineForms] at hf
    simp only [List.drop_zero, List.mem_singleton] at hf
    subst hf
    intro hbad
    cases hbad

end Gabbro.Core.Goal.M1.RefNamed
