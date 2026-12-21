module

public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Proofs.Platform.Start
public import Core.Trusted.Proofs.Platform.Hardware
public import Core.Trusted.Proofs.Decl.PrintDeclText

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The A legs are 32 literal entries, as `Statement`'s nonvacuity lengths measure. -/
theorem CodeModel.AList_length (M : CodeModel) (p : String) (hw : Hw) (es : List (Option CEv)) :
    (M.AList p hw es).length = 32 := rfl

/-- The B legs are 35 literal entries, as `Statement`'s nonvacuity lengths measure. -/
theorem CodeModel.BList_length (M : CodeModel) (p : String) (hw : Hw) (x : Execution) :
    (M.BList p hw x).length = 35 := rfl

/-- The model's own start of every program is catalogue-conformant: `CodeModel.start` is
    `State.empty` of the text's declared domains and durable region by definition. -/
theorem admissibleStart_codeModel_start (M : CodeModel) (p : String) :
    AdmissibleStart (CodeModel.start M p) :=
  admissibleStart_empty _ _

/-- The S run legs are 29 literal entries, as `Statement`'s nonvacuity lengths measure. -/
theorem sRunList_length (tr : S.STrace) (img : S.SImage) (hw : S.SHw) (s : S.SState) :
    (sRunList tr img hw s).length = 29 := rfl

/-- The S image legs are 13 literal entries, as `Statement`'s nonvacuity lengths measure. -/
theorem sImageList_length (img : S.SImage) (os : S.Os) (hw : S.SHw) :
    (sImageList img os hw).length = 13 := rfl

/-- Satisfiable: `hwOkS` holds jointly with its strengthened clauses occurring — on a model whose image
    has two instructions at addresses `0` and `1`, for a text selecting row `5` (`dataindependent`), under
    the hardware of rows `5`, `7`, `10`, `12` and `15` with a 4096-byte page, data-independent cycles at a
    fixed frequency and without value-following prefetch, and return addresses `i % 2 ^ 32` (below `2 ^ 32`
    everywhere, strictly increasing on the image). -/
theorem hwOkS_erfuellbar : ∃ (M : CodeModel) (p : String) (hw : S.SHw), M.hwOkS p hw ∧
    hw.pageBytes = 4096 ∧ hw.fixedFreq = true ∧ hw.valPrefetch = false ∧
    (∃ i ∈ M.rowsOfS p, i % 32 = 5) ∧
    ∃ i j, i < j ∧ ((M.simage p).code i).isSome ∧ ((M.simage p).code j).isSome ∧
      hw.retAddr i < hw.retAddr j := by
  obtain ⟨h0, hh0⟩ := Hw.CryptoOk_erfuellbar
  set h : Hw := { h0 with
    pageWords := 512, dur := fun _ _ _ => 1, touch := fun _ _ _ => 0,
    wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, storeBypass := false,
    bufferSampling := false, specBarrier := true, specFollowsCode := true, cpuFaults := false,
    faults := false, crashes := false, dmaCoherent := true, iommuFlushOnRevoke := true,
    persistAtomic8 := true, stableHw := true } with hhdef
  set hw : S.SHw := { S.shwZero with
    hash := h.hash, mac := h.mac, keyOf := h.keyOf,
    retAddr := fun i => i % 2 ^ 32, doit := true, fixedFreq := true, valPrefetch := false,
    specBarrier := true, specFollowsCode := true, sampling := false, bufLimit := some 0,
    stableHw := true, monotonicClock := true, noPartialReset := true,
    pageBytes := 4096, confined := fun _ => false } with hwdef
  set M : CodeModel := {
    elaborate := fun _ => ⟨fun _ => none, fun _ => 0⟩,
    accepts := fun _ => false, siteOf := fun _ _ => none,
    srules := ⟨fun _ => [""], fun _ => [(S.SInstr.movRI .rax 0, none),
      (S.SInstr.movRI .rax 1, none)]⟩ } with hMdef
  have htext : rowsOfText "declare dataindependent\n" = [5, 29] := rfl
  have hcode0 : (M.code "declare dataindependent\n").instr = fun _ => none := rfl
  have hmac : ¬ ((∃ pc r k d pu, (M.code "declare dataindependent\n").instr pc =
        some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code "declare dataindependent\n").instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code "declare dataindependent\n").instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code "declare dataindependent\n").instr pc =
        some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code "declare dataindependent\n").instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      rw [hcode0] at hpc <;> cases hpc
  have hct : ¬ ∃ pc r a b, (M.code "declare dataindependent\n").instr pc =
      some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    rw [hcode0] at hpc
    cases hpc
  have hblind : ¬ ((S.osCatalogue (osOfText "declare dataindependent\n")).map
      fun c => c.io.blind).getD false = true := by
    intro hh
    change (false = true) at hh
    cases hh
  have hfault : (M.decl "declare dataindependent\n").faults = none := rfl
  have hrows : M.rowsOf "declare dataindependent\n" = [5, 29] := by
    simp only [CodeModel.rowsOf, htext]
  have hrowsS : M.rowsOfS "declare dataindependent\n" = [5, 29] := by
    simp only [CodeModel.rowsOfS, hrows]
  have hlen : (M.srules.code "declare dataindependent\n").length = 2 := rfl
  have hcode2 : ∀ a, 2 ≤ a → (M.simage "declare dataindependent\n").code a = none := by
    intro a ha
    have hnone : (M.srules.code "declare dataindependent\n")[a]? = none :=
      List.getElem?_eq_none_iff.mpr (by omega)
    change (((M.srules.code "declare dataindependent\n")[a]?).map Prod.fst) = none
    rw [hnone]
    rfl
  refine ⟨M, "declare dataindependent\n", hw, ?_, rfl, rfl, rfl,
    ⟨5, by rw [hrowsS]; exact List.mem_cons_self, rfl⟩,
    ⟨0, 1, by omega, rfl, rfl, by
      show (0 : Nat) % 2 ^ 32 < 1 % 2 ^ 32
      rw [Nat.zero_mod, Nat.mod_eq_of_lt (show (1 : Nat) < 2 ^ 32 by omega)]
      omega⟩⟩
  refine ⟨h, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    (by first | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> cases hm <;> done) | (intro d hcon; obtain ⟨i, hi, hm, -⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> exact absurd hm.1 (by decide)) | (intro _; rfl)), (by first | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> cases hm <;> done) | (intro d hcon; obtain ⟨i, hi, hm, -⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> exact absurd hm.1 (by decide)) | (intro _; rfl)), (by first | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> cases hm <;> done) | (intro d hcon; obtain ⟨i, hi, hm, -⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> exact absurd hm.1 (by decide)) | (intro _; rfl)), (by first | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> cases hm <;> done) | (intro d hcon; obtain ⟨i, hi, hm, -⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> exact absurd hm.1 (by decide)) | (intro _; rfl)), (by first | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> cases hm <;> done) | (intro d hcon; obtain ⟨i, hi, hm, -⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> exact absurd hm.1 (by decide)) | (intro _; rfl)), (by first | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> cases hm <;> done) | (intro d hcon; obtain ⟨i, hi, hm, -⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> exact absurd hm.1 (by decide)) | (intro _; rfl)), (by first | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> cases hm <;> done) | (intro d hcon; obtain ⟨i, hi, hm, -⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> exact absurd hm.1 (by decide)) | (intro _; rfl)), (by first | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> cases hm <;> done) | (intro d hcon; obtain ⟨i, hi, hm, -⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> exact absurd hm.1 (by decide)) | (intro _; rfl)), ⟨0, rfl⟩, ?_, rfl⟩
  · intro i hi
    rw [hrowsS] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · refine ⟨?_, ?_, rfl⟩
      · intro ins w v v' _ _ _ _ _ _ _ _ _ _
        rfl
      · intro _ ins w t t' _ _ _ _ _ _ _ _ _ _ _
        rfl
    · rfl
  · exact ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩
  · intro hc
    change (false = true) at hc
    cases hc
  · intro hc
    change (false = true) at hc
    cases hc
  · intro hc
    change (false = true) at hc
    cases hc
  · intro i
    show i % 2 ^ 32 < 2 ^ 32
    exact Nat.mod_lt i (by omega)
  · intro i j hi hj hij
    have hi2 : i < 2 := by
      by_contra hge
      have hge2 : 2 ≤ i := by omega
      rw [hcode2 i hge2] at hi
      cases hi
    have hj2 : j < 2 := by
      by_contra hge
      have hge2 : 2 ≤ j := by omega
      rw [hcode2 j hge2] at hj
      cases hj
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0; subst hj1
    show (0 : Nat) % 2 ^ 32 < 1 % 2 ^ 32
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (show (1 : Nat) < 2 ^ 32 by omega)]
    omega
  · intro _
    exact ⟨rfl, rfl, rfl⟩
  · intro _
    rfl
  · intro _
    rfl
  · intro _
    rfl
  · intro hcon
    obtain ⟨i, hi, hm⟩ := hcon
    rw [hrowsS] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> exact absurd hm (by omega)
  · intro hcon
    obtain ⟨i, hi, hm⟩ := hcon
    rw [hrowsS] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> exact absurd hm (by omega)
  · intro hcon
    obtain ⟨i, hi, hm⟩ := hcon
    rw [hrowsS] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> exact absurd hm (by omega)
  · intro c
    constructor
    · intro hc
      change (false = true) at hc
      cases hc
    · intro hc
      obtain ⟨i, hi, hm, -⟩ := hc
      rw [hrowsS] at hi
      simp only [List.mem_singleton] at hi
      subst hi
      exact absurd hm (by omega)

/-- Every program selects row 7 (`reliableCompute`): its registers and execution units do not fault. -/
theorem CodeModel.rowsOf_mem_seven (M : CodeModel) (p : String)
    (h7 : 7 ∈ rowsOfText p) : 7 ∈ M.rowsOf p := h7

/-- A program that declares no fault envelope also selects row 3 (`reliable`): its memory holds what was
    written. -/
theorem CodeModel.rowsOf_mem_three (M : CodeModel) (p : String)
    (h3 : 3 ∈ rowsOfText p) : 3 ∈ M.rowsOf p := h3

/-- `rowsHold` discharges the legs' register-fault premise for every program. -/
theorem CodeModel.rowsHold_cpuFaults (M : CodeModel) (p : String) (h : Hw)
    (h7 : 7 ∈ rowsOfText p) (hh : M.rowsHold p h) : h.cpuFaults = false :=
  hh.1 7 (M.rowsOf_mem_seven p h7)

/-- `rowsHold` discharges the legs' memory-fault premise for a program with no fault envelope. -/
theorem CodeModel.rowsHold_faults (M : CodeModel) (p : String) (h : Hw)
    (h3 : 3 ∈ rowsOfText p) (hh : M.rowsHold p h) : h.faults = false :=
  hh.1 3 (M.rowsOf_mem_three p h3)

/-- Satisfiable: `rowsHold` holds jointly with a fault-free hardware choice, for a program that declares no
    fault envelope (its forced rows 3 and 7 included) — the fault premises of the legs are discharged, not
    vacuous. -/
theorem rowsHold_erfuellbar : ∃ (M : CodeModel) (p : String) (h : Hw), M.rowsHold p h ∧
    (M.decl p).faults = none ∧ h.faults = false ∧ h.cpuFaults = false := by
  obtain ⟨h0, hh0⟩ := Hw.CryptoOk_erfuellbar
  set h : Hw := { h0 with
    pageWords := 512, dur := fun _ _ _ => 1, touch := fun _ _ _ => 0,
    wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, storeBypass := false,
    bufferSampling := false, specBarrier := true, specFollowsCode := true, cpuFaults := false,
    faults := false, crashes := false, dmaCoherent := true, iommuFlushOnRevoke := true,
    persistAtomic8 := true, blindHost := false, specWindow := 0, stableHw := true } with hhdef
  set M : CodeModel := {
    elaborate := fun _ => ⟨fun _ => none, fun _ => 0⟩,
    accepts := fun _ => true, siteOf := fun _ _ => none,
    srules := ⟨fun _ => [""], fun _ => []⟩ } with hMdef
  have htext : rowsOfText "declare dataindependent\n" = [5, 29] := rfl
  have hcode0 : (M.code "declare dataindependent\n").instr = fun _ => none := rfl
  have hmac : ¬ ((∃ pc r k d pu, (M.code "declare dataindependent\n").instr pc =
        some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code "declare dataindependent\n").instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code "declare dataindependent\n").instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code "declare dataindependent\n").instr pc =
        some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code "declare dataindependent\n").instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      rw [hcode0] at hpc <;> cases hpc
  have hct : ¬ ∃ pc r a b, (M.code "declare dataindependent\n").instr pc =
      some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    rw [hcode0] at hpc
    cases hpc
  have hblind : ¬ ((S.osCatalogue (osOfText "declare dataindependent\n")).map
      fun c => c.io.blind).getD false = true := by
    intro hh
    change (false = true) at hh
    cases hh
  have hfault : (M.decl "declare dataindependent\n").faults = none := rfl
  have hrows : M.rowsOf "declare dataindependent\n" = [5, 29] := by
    simp only [CodeModel.rowsOf, htext]
  refine ⟨M, "declare dataindependent\n", h, ⟨?_, ?_, rfl⟩, hfault, rfl, rfl⟩
  · intro i hi
    rw [hrows] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · refine ⟨?_, ?_, rfl⟩
      · intro ins w v v' _ _ _ _ _ _ _ _ _ _
        rfl
      · intro _ ins w t t' _ _ _ _ _ _ _ _ _ _ _
        rfl
    · rfl
  · exact ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩

/-- Satisfiable: `rowsHold` holds jointly with faulting memory and reliable registers, for a program that
    declares a fault envelope (row 3 not forced) — the premise bundle of `FaultsMasked`, with the
    register-fault premise discharged by row 7. -/
theorem rowsHold_faulty_erfuellbar : ∃ (M : CodeModel) (p : String) (h : Hw), M.rowsHold p h ∧
    (∃ k pt, (M.decl p).faults = some (k, pt)) ∧ h.faults = true ∧ h.cpuFaults = false := by
  obtain ⟨h0, hh0⟩ := Hw.CryptoOk_erfuellbar
  set h : Hw := { h0 with
    pageWords := 512, dur := fun _ _ _ => 1, touch := fun _ _ _ => 0,
    wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, storeBypass := false,
    bufferSampling := false, specBarrier := true, specFollowsCode := true, cpuFaults := false,
    faults := true, crashes := false, dmaCoherent := true, iommuFlushOnRevoke := true,
    persistAtomic8 := true, blindHost := false, specWindow := 0, stableHw := true } with hhdef
  set M : CodeModel := {
    elaborate := fun _ => ⟨fun _ => none, fun _ => 0⟩,
    accepts := fun _ => true, siteOf := fun _ _ => none,
    srules := ⟨fun _ => [""], fun _ => []⟩ } with hMdef
  have hcode0 : (M.code "declare faults 1\n").instr = fun _ => none := rfl
  have hmac : ¬ ((∃ pc r k d pu, (M.code "declare faults 1\n").instr pc =
        some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code "declare faults 1\n").instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code "declare faults 1\n").instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code "declare faults 1\n").instr pc =
        some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code "declare faults 1\n").instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      rw [hcode0] at hpc <;> cases hpc
  have hct : ¬ ∃ pc r a b, (M.code "declare faults 1\n").instr pc =
      some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    rw [hcode0] at hpc
    cases hpc
  have hblind : ¬ ((S.osCatalogue (osOfText "declare faults 1\n")).map
      fun c => c.io.blind).getD false = true := by
    intro hh
    change (false = true) at hh
    cases hh
  have hf : (M.decl "declare faults 1\n").faults = some (1, none) := rfl
  have hfne : ¬ (M.decl "declare faults 1\n").faults = none := by rw [hf]; intro hh; cases hh
  have htext0 : rowsOfText "declare faults 1\n" = [29] := rfl
  have hrows : M.rowsOf "declare faults 1\n" = [29] := by
    simp only [CodeModel.rowsOf, htext0]
  refine ⟨M, "declare faults 1\n", h, ⟨?_, ?_, rfl⟩, ⟨1, none, hf⟩, rfl, rfl⟩
  · intro i hi
    rw [hrows] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    rfl
  · exact ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩

/-- Satisfiable: an accepted program whose S code (two instructions) meets the length bound the return
    addresses of `hwOkS` need. -/
theorem srulesCode_length_erfuellbar : ∃ (M : CodeModel) (p : String), M.accepts p ∧
    (M.srules.code p).length ≤ 2 ^ 32 := by
  set M : CodeModel := {
    elaborate := fun _ => ⟨fun _ => none, fun _ => 0⟩,
    accepts := fun _ => true, siteOf := fun _ _ => none,
    srules := ⟨fun _ => [""], fun _ => [(S.SInstr.movRI .rax 0, none),
      (S.SInstr.movRI .rax 1, none)]⟩ } with hMdef
  refine ⟨M, "", rfl, ?_⟩
  show (2 : Nat) ≤ 2 ^ 32
  omega

/-- `stripText?` in code mode is the identity on texts whose characters are no comment or literal
    starters (the analogue of `Gabbro.Core.Ref.stripText_zero_id` for the refusing variant). -/
theorem stripText?_zero_id {cs : List Char}
    (h : ∀ c ∈ cs, c ≠ '/' ∧ c ≠ '"' ∧ c ≠ '\'') :
    stripText? 0 cs = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨h1, h2, h3⟩ := h c List.mem_cons_self
    have hcs : ∀ x ∈ cs, x ≠ '/' ∧ x ≠ '"' ∧ x ≠ '\'' :=
      fun x hx => h x (List.mem_cons_of_mem c hx)
    have ih' := ih hcs
    unfold stripText?
    split <;> subst_eqs <;> first
      | exact False.elim (h1 rfl)
      | exact False.elim (h2 rfl)
      | exact False.elim (h3 rfl)
      | (rw [ih'] <;> rfl)

/-- Dropping while a predicate holds everywhere drops everything. -/
theorem dropWhile_all_true {p : List Char → Bool} {ls : List (List Char)}
    (h : ∀ l ∈ ls, p l = true) : ls.dropWhile p = [] := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have hl : p l = true := h l List.mem_cons_self
    have hls : ∀ x ∈ ls, p x = true := fun x hx => h x (List.mem_cons_of_mem l hx)
    simp only [List.dropWhile_cons, hl, if_true, ih hls]

/-- The declarations of the blind-contract witness text, in declaration order: the always rows
    and the secret rows, then question `0` at label `1`. -/
def blindDs : List DeclLine :=
  [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25,
    .row 26, .row 27, .label 0 1]

theorem blindDs_printable : ∀ d ∈ blindDs, DeclPrintable d := by
  intro d hd
  unfold blindDs at hd
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact True.intro

theorem blindDs_decls : declsOf (printDeclText blindDs) =
    [some (DeclLine.row 3), some (DeclLine.row 5), some (DeclLine.row 7),
      some (DeclLine.row 12), some (DeclLine.row 15), some (DeclLine.row 18),
      some (DeclLine.row 19), some (DeclLine.row 24), some (DeclLine.row 25),
      some (DeclLine.row 26), some (DeclLine.row 27), some (DeclLine.label 0 1)] := by
  rw [declsOf_printDeclText blindDs_printable]
  rfl

theorem blindDs_mem {d : DeclLine} (h : some d ∈ declsOf (printDeclText blindDs)) :
    d = .row 3 ∨ d = .row 5 ∨ d = .row 7 ∨ d = .row 12 ∨ d = .row 15 ∨ d = .row 18 ∨
      d = .row 19 ∨ d = .row 24 ∨ d = .row 25 ∨ d = .row 26 ∨ d = .row 27 ∨
      d = .label 0 1 := by
  rw [blindDs_decls] at h
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, Option.some.injEq,
    or_false] at h
  exact h

theorem blindRowClause : ∀ i, some (DeclLine.row i) ∈ declsOf (printDeclText blindDs) →
    i < 2 ^ 64 ∧ i % 32 ∈ rowKinds ∧ (i % 32 = 4 ∨ i % 32 = 6 → 0 < i / 32) ∧
      (i % 32 = 16 → 9 ≤ i / 32) ∧
      (i % 32 = 0 ∨ i % 32 = 1 ∨ i % 32 = 2 ∨ i % 32 = 4 ∨ i % 32 = 6 ∨ i % 32 = 16 ∨
        i / 32 = 0) := by
  intro i h
  rcases blindDs_mem h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inl True.intro )))
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl True.intro )))))
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl True.intro )))))))
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inl True.intro ))))))))))))
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inr ( Or.inr ( Or.inr ( Or.inl True.intro )))))))))))))))
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl True.intro ))))))))))))))))))
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl True.intro )))))))))))))))))))
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inl True.intro ))))))))))))))))))))))))
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inr ( Or.inl True.intro )))))))))))))))))))))))))
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inr ( Or.inr ( Or.inl True.intro ))))))))))))))))))))))))))
  · injection hh with hi; subst hi
    refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
    simp only [rowKinds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] <;>
      exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( 
        Or.inr (Or.inr ( Or.inr ( Or.inr (Or.inl True.intro )))))))))))))))))))))))))))
  · cases hh

theorem blindRowPairClause : ∀ i j,
    some (DeclLine.row i) ∈ declsOf (printDeclText blindDs) →
    some (DeclLine.row j) ∈ declsOf (printDeclText blindDs) →
    (i % 32 = 6 → j % 32 = 6 → i / 32 = j / 32) ∧
      (i % 32 = 6 → j % 32 = 4 → i / 32 ≤ j / 32) := by
  intro i j h _
  have hne6 : ∀ k, some (DeclLine.row k) ∈ declsOf (printDeclText blindDs) →
      k % 32 ≠ 6 := by
    intro k hk
    rcases blindDs_mem hk with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;>
      cases hh <;> omega
  exact ⟨fun hi _ => (hne6 i h hi).elim, fun hi _ => (hne6 i h hi).elim⟩

theorem blindDs_rows : rowsOfText (printDeclText blindDs) =
    [3, 5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 29] := by
  show (declLines (printDeclText blindDs)).filterMap (fun d => match d with
    | .row i => some i | .constTime n => some (32 * n + 6) | _ => none) ++ [29] ++
    (if (declLines (printDeclText blindDs)).any (fun d => match d with
      | .device .. => true | .outside .. => true | _ => false) then [30] else []) = _
  rw [declLines_printDeclText blindDs_printable]
  rfl

theorem blindDs_mem_rows : 3 ∈ rowsOfText (printDeclText blindDs) ∧ 5 ∈ rowsOfText (printDeclText blindDs) ∧
    7 ∈ rowsOfText (printDeclText blindDs) ∧ 12 ∈ rowsOfText (printDeclText blindDs) ∧
    15 ∈ rowsOfText (printDeclText blindDs) ∧ 18 ∈ rowsOfText (printDeclText blindDs) ∧
    19 ∈ rowsOfText (printDeclText blindDs) ∧ 24 ∈ rowsOfText (printDeclText blindDs) ∧
    25 ∈ rowsOfText (printDeclText blindDs) ∧ 26 ∈ rowsOfText (printDeclText blindDs) ∧
    27 ∈ rowsOfText (printDeclText blindDs) := by
  rw [blindDs_rows]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨Or.inl True.intro, Or.inr (Or.inl True.intro), Or.inr (Or.inr (Or.inl True.intro)),
    Or.inr (Or.inr (Or.inr (Or.inl True.intro))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl True.intro)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl True.intro))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl True.intro)))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl True.intro))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl True.intro)))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl True.intro))))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl True.intro))))))))))⟩

end Gabbro.Core.Goal
