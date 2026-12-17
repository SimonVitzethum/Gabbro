module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.Code
public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.StepsA
public import Core.Trusted.Proofs.Platform.Hardware
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.OutNV

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  The share occurrence of `p_out` (assignment K3-PO): a concrete run of machine A, on
  hardware satisfying row `32` (confinement), row `304` (the page bound), rows `7` and
  `3`, and `PlatformOk`, in which both page allocations succeed, the first cell is
  stored to and granted to context `1`, and the second cell is shared with context `1`.
  The statement copies the literal form of NV:485 (`Goal/StatementNonVacuous.lean`)
  specialised to the share step of `p_out`.
-/

/-- `p_out` declares no device. -/
theorem out_devices : devicesOfText p_out = [] := by
  rw [p_out, devicesOfText_printTextOf pOut_declPrintable pOut_textOk pOut_ne]
  simp only [pOutD, List.filterMap_cons, List.filterMap_nil, List.foldl_nil]

/-- Under an elaboration pinning, the code of `p_out` is its elaboration (no devices). -/
theorem out_code_eq {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_out = elaborateText p_out := by
  simp only [CodeModel.code, hE, out_devices, Gabbro.Core.LibAB.withDevices]

/-- Every context enters `p_out` at its first body line `3`. -/
theorem out_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ c, (M.code p_out).entry c = 3 := by
  intro c
  rw [out_code_eq hE, p_out]
  have h := entry_printTextOf_default pOut_declPrintable pOut_textOk pOut_ne c
    (by simp only [pOutD, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  simp only [pOutD, List.length_cons, List.length_nil] at h
  exact h

/-- Context `0` is no outside party of `p_out`. -/
theorem out_outside0 : (Decl.ofText p_out).outside 0 = false :=
  pOut_decl.2.1 0 (show (0 : Nat) ≠ 1 from Nat.zero_ne_one)

/-- The faults declaration of `p_out` is absent. -/
theorem out_faults_none : (Decl.ofText p_out).faults = none := by
  simp only [p_out, decl_faults_printTextOf pOut_declPrintable pOut_textOk pOut_ne]
  simp only [pOutD, List.foldl_cons, List.foldl_nil]

/-- Every instruction of `p_out` is one of its eighteen body lines. -/
theorem out_instr_cases {M : CodeModel} (hE : M.elaborate = elaborateText) {pc : Nat}
    {i : Instr} (hi : (M.code p_out).instr pc = some i) :
    (pc = 3 ∧ i = .const 3 1) ∨ (pc = 4 ∧ i = .allocP 1 9 3 0 0) ∨
      (pc = 5 ∧ i = .branch 9 7) ∨ (pc = 6 ∧ i = .jump 19) ∨
      (pc = 7 ∧ i = .const 0 0) ∨ (pc = 8 ∧ i = .const 2 7) ∨
      (pc = 9 ∧ i = .store 1 0 2 .sc 0 0 none) ∨ (pc = 10 ∧ i = .const 3 1) ∨
      (pc = 11 ∧ i = .grant 1 3 none) ∨ (pc = 12 ∧ i = .const 3 1) ∨
      (pc = 13 ∧ i = .allocP 1 9 3 0 0) ∨ (pc = 14 ∧ i = .branch 9 16) ∨
      (pc = 15 ∧ i = .jump 19) ∨ (pc = 16 ∧ i = .const 3 1) ∨
      (pc = 17 ∧ i = .share 1 3) ∨ (pc = 18 ∧ i = .revoke 1) ∨
      (pc = 19 ∧ i = .send 0 0 0 0 false none) ∨ (pc = 20 ∧ i = .jump 19) := by
  rw [out_code_eq hE, p_out] at hi
  obtain ⟨k, s, hpc, hs, hi2⟩ :=
    ProbB.instr_cases_gen pOut_code pOut_textOk pOut_ne hi
  have hk : k < 18 := by
    by_contra hc
    have hlen : pOutS.length = 18 := rfl
    have hle : pOutS.length ≤ k := by omega
    rw [List.getElem?_eq_none_iff.mpr hle] at hs
    cases hs
  have hdl : pOutD.length = 3 := rfl
  interval_cases k
  · have hs0 : pOutS[0]? = some (.const (.num 3) 1) := rfl
    rw [hs0] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pOutD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inl ⟨hpc, hi2⟩
  · have hs1 : pOutS[1]? = some (.allocP (.num 1) (.num 9) (.num 3) 0 0) := rfl
    rw [hs1] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pOutD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    subst hpc
    subst hi2
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · have hs2 : pOutS[2]? = some (.branch (.num 9) 7) := rfl
    rw [hs2] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pOutD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    subst hpc
    subst hi2
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · have hs3 : pOutS[3]? = some (.jump 19) := rfl
    rw [hs3] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pOutD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    subst hpc
    subst hi2
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · have hs4 : pOutS[4]? = some (.const (.num 0) 0) := rfl
    rw [hs4] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pOutD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    subst hpc
    subst hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  · have hs5 : pOutS[5]? = some (.const (.num 2) 7) := rfl
    rw [hs5] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pOutD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    subst hpc
    subst hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  · have hs6 : pOutS[6]? = some (.store (.num 1) (.num 0) (.num 2) .sc 0 0 none) := rfl
    rw [hs6] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pOutD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand, Option.map_none] at hi2
    subst hpc
    subst hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
  · have hs7 : pOutS[7]? = some (.const (.num 3) 1) := rfl
    rw [hs7] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pOutD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    subst hpc
    subst hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
  · have hs8 : pOutS[8]? = some (.grant (.num 1) (.num 3) none) := rfl
    rw [hs8] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pOutD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand, Option.map_none] at hi2
    subst hpc
    subst hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
  · have hs9 : pOutS[9]? = some (.const (.num 3) 1) := rfl
    rw [hs9] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pOutD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    subst hpc
    subst hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))
  · have hs10 : pOutS[10]? = some (.allocP (.num 1) (.num 9) (.num 3) 0 0) := rfl
    rw [hs10] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pOutD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    subst hpc
    subst hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))
  · have hs11 : pOutS[11]? = some (.branch (.num 9) 16) := rfl
    rw [hs11] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pOutD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    subst hpc
    subst hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))))
  · have hs12 : pOutS[12]? = some (.jump 19) := rfl
    rw [hs12] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pOutD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    subst hpc
    subst hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (      Or.inl ⟨rfl, rfl⟩))))))))))))
  · have hs13 : pOutS[13]? = some (.const (.num 3) 1) := rfl
    rw [hs13] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pOutD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    subst hpc
    subst hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (      Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))))))
  · have hs14 : pOutS[14]? = some (.share (.num 1) (.num 3)) := rfl
    rw [hs14] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pOutD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    subst hpc
    subst hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (      Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))))))
  · have hs15 : pOutS[15]? = some (.revoke (.num 1)) := rfl
    rw [hs15] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pOutD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    subst hpc
    subst hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))))))))
  · have hs16 : pOutS[16]? = some (.send (.num 0) (.num 0) 0 0 false none) := rfl
    rw [hs16] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pOutD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand, Option.map_none] at hi2
    subst hpc
    subst hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))))))))
  · have hs17 : pOutS[17]? = some (.jump 19) := rfl
    rw [hs17] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pOutD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    subst hpc
    subst hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl⟩)))))))))))))))))

/-- The selected rows of `p_out` are `32`, `304`, and the forced rows `7` and `3`. -/
theorem out_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_out = [32, 304, 7, 3] := by
  have hno : ¬ ((∃ pc r k d pu, (M.code p_out).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p_out).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p_out).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p_out).instr pc =
        some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p_out).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hi⟩ | ⟨pc, k, n, pu, al, hi⟩ | ⟨pc, k, d, hi⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hi⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hi⟩) <;>
      rcases out_instr_cases hE hi with ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ |
        ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ |
        ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ |
        ⟨_hpc, h⟩ | ⟨_hpc, h⟩ <;> simp only [Instr.alloc.injEq, reduceCtorEq] at h
  have hnoct : ¬ ∃ pc r a b, (M.code p_out).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hi⟩
    rcases out_instr_cases hE hi with ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ |
      ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ |
      ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ |
      ⟨_hpc, h⟩ | ⟨_hpc, h⟩ <;> simp only [reduceCtorEq] at h
  have hblind : ((S.osCatalogue (osOfText p_out)).map
      fun c => c.io.blind).getD false = false := by
    rw [pOut_text.2.2.1]
    rfl
  have hfaults : (M.decl p_out).faults = none := out_faults_none
  simp only [CodeModel.rowsOf, pOut_text.2.1, hno, hnoct, hblind, hfaults,
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
  rfl

/-- Some hardware satisfies the rows of `p_out` and `PlatformOk`, with 512-word pages,
    confined outside parties and no faults. -/
theorem out_rowsHold_witness {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∃ h, M.rowsHold p_out h ∧ h.PlatformOk ∧ h.pageWords = 512 ∧
      h.faults = false ∧ h.cpuFaults = false := by
  obtain ⟨h0, hh0⟩ := Hw.CryptoOk_erfuellbar
  set h : Hw := { h0 with
    pageWords := 512, dur := fun _ _ _ => 1, touch := fun _ _ _ => 0,
    wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0,
    confined := fun _ => true, faults := false, cpuFaults := false, crashes := false,
    blindHost := false, dmaCoherent := true, iommuFlushOnRevoke := true,
    persistAtomic8 := true } with hhdef
  have hplat : h.PlatformOk := by
    refine ⟨hh0, ⟨9, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_, rfl, rfl, rfl⟩
    intro tl x
    show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
    rw [List.foldl_append]
    exact Nat.le_refl _
  have hblind : h.blindHost =
      ((S.osCatalogue (osOfText p_out)).map fun c => c.io.blind).getD false := by
    rw [pOut_text.2.2.1]
    rfl
  have hrows : M.rowsOf p_out = [32, 304, 7, 3] := out_rowsOf hE
  refine ⟨h, ⟨fun i hi => ?_, hplat, hblind⟩, hplat, rfl, rfl, rfl⟩
  rw [hrows] at hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · refine ⟨rfl, ?_, rfl⟩
    show (512 : Nat) ≠ 0
    omega
  · show h.pageWords ≤ 2 ^ 9
    show (512 : Nat) ≤ 512
    exact Nat.le_refl _
  · show h.cpuFaults = false
    rfl
  · show h.faults = false
    rfl

/-- The state facts the concrete run of `p_out` carries through every acting step:
    context `0` has started and not ended, and no durable region is declared. -/
structure OutInv (u : CSys) : Prop where
  started0 : u.ref.started 0 = true
  ended0 : u.ref.ended 0 = false
  durNone : u.ref.durRegion = none

/-- The initial state of `p_out` satisfies the carried facts. -/
theorem outInv_init {M : CodeModel} : OutInv (M.init p_out) := by
  have hdur : durableOfText p_out = none := pOut_text.2.2.2.2
  refine ⟨rfl, rfl, ?_⟩
  show (M.start p_out).durRegion = none
  simp only [CodeModel.start, State.empty, hdur]

/-- No cells are allocated in the initial state of `p_out`. -/
theorem out_cells_init {M : CodeModel} : ∀ b, (M.init p_out).ref.cells b = none :=
  fun _ => rfl

/-- Context `0` stands at the first body line in the initial state. -/
theorem out_pc_init {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((M.init p_out).ctl 0).pc = 3 := by
  show (Ctl.init (M.code p_out) 0).pc = 3
  simp only [Ctl.init, out_entry hE]

/-- A tick preserves the started, ended, cells and durable-region fields. -/
theorem out_tick_fields (s : State) (c d : Nat) (rd : Bool) :
    (Step.apply s (.tick c d rd)).started = s.started ∧
      (Step.apply s (.tick c d rd)).ended = s.ended ∧
      (Step.apply s (.tick c d rd)).cells = s.cells ∧
      (Step.apply s (.tick c d rd)).durRegion = s.durRegion :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The carried facts after an acting step whose reference step preserves the cells,
    the started and ended fields and the durable region. -/
theorem outInv_after {u v : CSys} {r : Option Step} {c d : Nat} {rd : Bool}
    (hu : OutInv u)
    (hrcell : (applyOpt u.ref r).cells = u.ref.cells)
    (hrstart : (applyOpt u.ref r).started = u.ref.started)
    (hrend : (applyOpt u.ref r).ended = u.ref.ended)
    (hrdur : (applyOpt u.ref r).durRegion = u.ref.durRegion)
    (hvref : v.ref = Step.apply (applyOpt u.ref r) (.tick c d rd)) :
    OutInv v ∧ v.ref.cells = u.ref.cells := by
  have ht := out_tick_fields (applyOpt u.ref r) c d rd
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hvref, ht.1, hrstart]; exact hu.started0
  · rw [hvref, ht.2.1, hrend]; exact hu.ended0
  · rw [hvref, ht.2.2.2, hrdur]; exact hu.durNone
  · rw [hvref, ht.2.2.1, hrcell]

/-- One acting step of `p_out` from its execution, with the successor control read off. -/
theorem out_act {M : CodeModel} {h : Hw} {u : CSys} (hu : OutInv u)
    {ins : Instr} {r : Option Step} {l : Ctl}
    (hinstr : (M.code p_out).instr (u.ctl 0).pc = some ins)
    (hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (M.code p_out))
      (h.dur ins (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) ins))
      u.wallTimeline ins r l) :
    ∃ v, CStep (M.code p_out) (M.decl p_out) h u
        (some (.act 0 r (visibleTo u.ref r)
          (h.dur ins (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) ins))
          (h.timingCell (u.ref.dom 0))
          (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) ins (touchOf (u.ctl 0) l ins))
          ins.readsArrival)) v ∧
      v.ctl 0 = l ∧ v.ref = Step.apply (applyOpt u.ref r)
        (.tick 0 (h.dur ins (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) ins))
          ins.readsArrival) := by
  have hout : (M.decl p_out).outside 0 = false := out_outside0
  have hfin : ¬ CodeFinal (M.decl p_out) u :=
    not_codeFinal_of hu.started0 hu.ended0 hout
  obtain ⟨v, hstep, hvctl, -, hvref⟩ :=
    act_from hfin hout hu.started0 hu.ended0 hinstr hexec
  exact ⟨v, hstep, hvctl, hvref⟩

/-- The register fields of a control closed at its joins are those of the control. -/
theorem out_atJoin_reg {u : CSys} {M : CodeModel} (r : Reg) :
    ((u.ctl 0).atJoin (M.code p_out)).reg r = (u.ctl 0).reg r := rfl

/-- The address of a control closed at its joins is that of the control. -/
theorem out_atJoin_pc {u : CSys} {M : CodeModel} :
    ((u.ctl 0).atJoin (M.code p_out)).pc = (u.ctl 0).pc := rfl

/-- The handles of a control closed at its joins are those of the control. -/
theorem out_atJoin_cap {u : CSys} {M : CodeModel} (r : Reg) :
    ((u.ctl 0).atJoin (M.code p_out)).cap r = (u.ctl 0).cap r := rfl

/-- A constant step of `p_out`: context `0` advances one line and sets its register. -/
theorem out_const_step {M : CodeModel} {h : Hw} {u : CSys} (hu : OutInv u)
    {P r n : Nat} (hn : n < 2 ^ 64) (hpc : (u.ctl 0).pc = P)
    (hinstr : (M.code p_out).instr (u.ctl 0).pc = some (.const r n)) :
    ∃ v e, M.step p_out h u (some e) v ∧ OutInv v ∧ v.ref.cells = u.ref.cells ∧
      (v.ctl 0).pc = P + 1 ∧ (v.ctl 0).reg r = n ∧
      (∀ x, x ≠ r → (v.ctl 0).reg x = (u.ctl 0).reg x) ∧
      ∀ x, (v.ctl 0).cap x = (u.ctl 0).cap x := by
  have hexec := @Exec.const h u.ref 0 ((u.ctl 0).atJoin (M.code p_out))
    (h.dur (.const r n) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.const r n))) u.wallTimeline r n
  obtain ⟨v, hstep, hvctl, hvref⟩ := out_act hu hinstr hexec
  obtain ⟨hinvv, hcellv⟩ := outInv_after hu (r := none) rfl rfl rfl rfl hvref
  refine ⟨v, _, hstep, hinvv, hcellv, ?_, ?_, ?_, ?_⟩
  · rw [hvctl]
    show (((u.ctl 0).atJoin (M.code p_out)).set r n
      (((u.ctl 0).atJoin (M.code p_out)).ctlLab)).next.pc = P + 1
    simp only [Ctl.next, Ctl.set]
    rw [out_atJoin_pc, hpc]
  · rw [hvctl]
    show ((((u.ctl 0).atJoin (M.code p_out)).set r n
      (((u.ctl 0).atJoin (M.code p_out)).ctlLab)).next).reg r = n
    simp only [Ctl.next, Ctl.set, updAtSelf, Nat.mod_eq_of_lt hn]
  · intro x hx
    rw [hvctl]
    show ((((u.ctl 0).atJoin (M.code p_out)).set r n
      (((u.ctl 0).atJoin (M.code p_out)).ctlLab)).next).reg x = (u.ctl 0).reg x
    simp only [Ctl.next, Ctl.set, updAtOther _ _ hx]
    exact out_atJoin_reg x
  · intro x
    rw [hvctl]
    show ((((u.ctl 0).atJoin (M.code p_out)).set r n
      (((u.ctl 0).atJoin (M.code p_out)).ctlLab)).next).cap x = (u.ctl 0).cap x
    simp only [Ctl.next, Ctl.set]
    exact out_atJoin_cap x

/-- A taken branch step of `p_out`: context `0` continues at the branch target, and
    every register is kept. -/
theorem out_branch_step {M : CodeModel} {h : Hw} {u : CSys} (hu : OutInv u)
    {P r t : Nat} (hpc : (u.ctl 0).pc = P) (hreg : (u.ctl 0).reg r ≠ 0)
    (hinstr : (M.code p_out).instr (u.ctl 0).pc = some (.branch r t)) :
    ∃ v e, M.step p_out h u (some e) v ∧ OutInv v ∧ v.ref.cells = u.ref.cells ∧
      (v.ctl 0).pc = t ∧ (∀ x, (v.ctl 0).reg x = (u.ctl 0).reg x) ∧
      ∀ x, (v.ctl 0).cap x = (u.ctl 0).cap x := by
  have hregA : ((u.ctl 0).atJoin (M.code p_out)).reg r ≠ 0 := hreg
  have hexec := @Exec.branchTaken h u.ref 0 ((u.ctl 0).atJoin (M.code p_out))
    (h.dur (.branch r t) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.branch r t))) u.wallTimeline r t hregA
  obtain ⟨v, hstep, hvctl, hvref⟩ := out_act hu hinstr hexec
  obtain ⟨hinvv, hcellv⟩ := outInv_after hu (r := none) rfl rfl rfl rfl hvref
  refine ⟨v, _, hstep, hinvv, hcellv, ?_, ?_, ?_⟩
  · rw [hvctl]
    show (((u.ctl 0).atJoin (M.code p_out)).branched r t).pc = t
    simp only [Ctl.branched]
  · intro x
    rw [hvctl]
    show (((u.ctl 0).atJoin (M.code p_out)).branched r t).reg x = (u.ctl 0).reg x
    simp only [Ctl.branched]
    exact out_atJoin_reg x
  · intro x
    rw [hvctl]
    show (((u.ctl 0).atJoin (M.code p_out)).branched r t).cap x = (u.ctl 0).cap x
    simp only [Ctl.branched]
    exact out_atJoin_cap x

/-- The store step of `p_out`: context `0` advances one line, every register kept. -/
theorem out_store_step {M : CodeModel} {h : Hw} {u : CSys} (hu : OutInv u)
    {P k off v : Nat} (hpc : (u.ctl 0).pc = P)
    (hinstr : (M.code p_out).instr (u.ctl 0).pc = some (.store k off v .sc 0 0 none)) :
    ∃ v e, M.step p_out h u (some e) v ∧ OutInv v ∧ v.ref.cells = u.ref.cells ∧
      (v.ctl 0).pc = P + 1 ∧ ∀ x, (v.ctl 0).reg x = (u.ctl 0).reg x := by
  have hexec := @Exec.store h u.ref 0 ((u.ctl 0).atJoin (M.code p_out))
    (h.dur (.store k off v .sc 0 0 none) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.store k off v .sc 0 0 none))) u.wallTimeline k off v .sc 0 0 none
  obtain ⟨v', hstep, hvctl, hvref⟩ := out_act hu hinstr hexec
  have hcellv : v'.ref.cells = u.ref.cells := by
    rw [hvref]
    simp only [applyOpt, Step.apply, State.charge]
  have hinvv : OutInv v' := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hvref]
      simp only [applyOpt, Step.apply, State.charge]
      exact hu.started0
    · rw [hvref]
      simp only [applyOpt, Step.apply, State.charge]
      exact hu.ended0
    · rw [hvref]
      simp only [applyOpt, Step.apply, State.charge]
      exact hu.durNone
  refine ⟨v', _, hstep, hinvv, hcellv, ?_, ?_⟩
  · rw [hvctl]
    show (((u.ctl 0).atJoin (M.code p_out)).next).pc = P + 1
    simp only [Ctl.next]
    rw [out_atJoin_pc, hpc]
  · intro x
    rw [hvctl]
    show (((u.ctl 0).atJoin (M.code p_out)).next).reg x = (u.ctl 0).reg x
    simp only [Ctl.next]
    exact out_atJoin_reg x

/-- The grant step of `p_out`: context `0` advances one line, every register kept. -/
theorem out_grant_step {M : CodeModel} {h : Hw} {u : CSys} (hu : OutInv u)
    {P k dst : Nat} (hpc : (u.ctl 0).pc = P)
    (hinstr : (M.code p_out).instr (u.ctl 0).pc = some (.grant k dst none)) :
    ∃ v e, M.step p_out h u (some e) v ∧ OutInv v ∧ v.ref.cells = u.ref.cells ∧
      (v.ctl 0).pc = P + 1 ∧ ∀ x, (v.ctl 0).reg x = (u.ctl 0).reg x := by
  have hexec := @Exec.grant h u.ref 0 ((u.ctl 0).atJoin (M.code p_out))
    (h.dur (.grant k dst none) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.grant k dst none))) u.wallTimeline k dst none
  obtain ⟨v', hstep, hvctl, hvref⟩ := out_act hu hinstr hexec
  have hcellv : v'.ref.cells = u.ref.cells := by
    rw [hvref]
    simp only [applyOpt, Step.apply, State.charge]
  have hinvv : OutInv v' := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hvref]
      simp only [applyOpt, Step.apply, State.charge]
      exact hu.started0
    · rw [hvref]
      simp only [applyOpt, Step.apply, State.charge]
      exact hu.ended0
    · rw [hvref]
      simp only [applyOpt, Step.apply, State.charge]
      exact hu.durNone
  refine ⟨v', _, hstep, hinvv, hcellv, ?_, ?_⟩
  · rw [hvctl]
    show (((u.ctl 0).atJoin (M.code p_out)).next).pc = P + 1
    simp only [Ctl.next]
    rw [out_atJoin_pc, hpc]
  · intro x
    rw [hvctl]
    show (((u.ctl 0).atJoin (M.code p_out)).next).reg x = (u.ctl 0).reg x
    simp only [Ctl.next]
    exact out_atJoin_reg x

end Gabbro.Core.Goal.M1.OutNV
