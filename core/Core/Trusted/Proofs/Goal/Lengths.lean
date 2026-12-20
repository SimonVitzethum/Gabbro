module

public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Proofs.Platform.Start
public import Core.Trusted.Proofs.Platform.Hardware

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
    persistAtomic8 := true } with hhdef
  set hw : S.SHw := { S.shwZero with
    hash := h.hash, mac := h.mac, keyOf := h.keyOf,
    retAddr := fun i => i % 2 ^ 32, doit := true, fixedFreq := true, valPrefetch := false,
    specBarrier := true, specFollowsCode := true, sampling := false, bufLimit := some 0,
    pageBytes := 4096, confined := fun _ => false } with hwdef
  set M : CodeModel := {
    elaborate := fun _ => ⟨fun _ => none, fun _ => 0⟩,
    accepts := fun _ => false, siteOf := fun _ _ => none,
    srules := ⟨fun _ => [""], fun _ => [(S.SInstr.movRI .rax 0, none),
      (S.SInstr.movRI .rax 1, none)]⟩ } with hMdef
  have htext : rowsOfText "declare dataindependent\n" = [5] := rfl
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
  have hrows : M.rowsOf "declare dataindependent\n" = [5] := by
    simp only [CodeModel.rowsOf, htext]
  have hrowsS : M.rowsOfS "declare dataindependent\n" = [5] := by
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
    ⟨5, by rw [hrowsS]; exact List.mem_singleton_self 5, rfl⟩,
    ⟨0, 1, by omega, rfl, rfl, by
      show (0 : Nat) % 2 ^ 32 < 1 % 2 ^ 32
      rw [Nat.zero_mod, Nat.mod_eq_of_lt (show (1 : Nat) < 2 ^ 32 by omega)]
      omega⟩⟩
  refine ⟨h, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    (fun _ => rfl), (fun _ => rfl), (fun _ => rfl), (fun _ => rfl), ⟨0, rfl⟩, ?_, rfl⟩
  · intro i hi
    rw [hrowsS] at hi
    simp only [List.mem_singleton] at hi
    subst hi
    refine ⟨?_, ?_, rfl⟩
    · intro ins w v v' _ _ _ _ _ _ _ _ _ _
      rfl
    · intro _ ins w t t' _ _ _ _ _ _ _ _ _ _ _
      rfl
  · refine ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_⟩
    intro tl x
    show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
    rw [List.foldl_append]
    exact Nat.le_refl _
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
    simp only [List.mem_singleton] at hi
    subst hi
    exact absurd hm (by omega)
  · intro hcon
    obtain ⟨i, hi, hm⟩ := hcon
    rw [hrowsS] at hi
    simp only [List.mem_singleton] at hi
    subst hi
    exact absurd hm (by omega)
  · intro hcon
    obtain ⟨i, hi, hm⟩ := hcon
    rw [hrowsS] at hi
    simp only [List.mem_singleton] at hi
    subst hi
    exact absurd hm (by omega)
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
    persistAtomic8 := true, blindHost := false, specWindow := 0 } with hhdef
  set M : CodeModel := {
    elaborate := fun _ => ⟨fun _ => none, fun _ => 0⟩,
    accepts := fun _ => true, siteOf := fun _ _ => none,
    srules := ⟨fun _ => [""], fun _ => []⟩ } with hMdef
  have htext : rowsOfText "declare dataindependent\n" = [5] := rfl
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
  have hrows : M.rowsOf "declare dataindependent\n" = [5] := by
    simp only [CodeModel.rowsOf, htext]
  refine ⟨M, "declare dataindependent\n", h, ⟨?_, ?_, rfl⟩, hfault, rfl, rfl⟩
  · intro i hi
    rw [hrows] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    subst hi
    refine ⟨?_, ?_, rfl⟩
    · intro ins w v v' _ _ _ _ _ _ _ _ _ _
      rfl
    · intro _ ins w t t' _ _ _ _ _ _ _ _ _ _ _
      rfl
  · refine ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_⟩
    intro tl x
    show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
    rw [List.foldl_append]
    exact Nat.le_refl _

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
    persistAtomic8 := true, blindHost := false, specWindow := 0 } with hhdef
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
  have htext0 : rowsOfText "declare faults 1\n" = [] := rfl
  have hrows : M.rowsOf "declare faults 1\n" = [] := by
    simp only [CodeModel.rowsOf, htext0]
  refine ⟨M, "declare faults 1\n", h, ⟨?_, ?_, rfl⟩, ⟨1, none, hf⟩, rfl, rfl⟩
  · intro i hi
    rw [hrows] at hi
    simp only [List.not_mem_nil] at hi
  · refine ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_⟩
    intro tl x
    show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
    rw [List.foldl_append]
    exact Nat.le_refl _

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

/-- Satisfiable: the refused text of the blind-contract conjunct of `CodeModel.NonVacuous` — a
    well-formed text selecting rows 3, 5, 7, 12, 15, 18 and 19, declaring question `0` at label `1`
    (the secret trigger) and no operating-system contract (`osOfText = 0 ≠ 1`) exists; every other
    declaration clause is vacuous or holds on the eight declared lines. -/
theorem blindContractRefuser_erfuellbar : ∃ p, WellFormedText p ∧
    (∃ q, labelOfText p q ≠ 0) ∧ osOfText p ≠ 1 ∧
    3 ∈ rowsOfText p ∧ 5 ∈ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧
    15 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p := by
  set T : String := "declare row 3\ndeclare row 5\ndeclare row 7\ndeclare row 12\n\
    declare row 15\ndeclare row 18\ndeclare row 19\ndeclare label 0 1\n" with hTdef
  have hdecls : declsOf T = [some (DeclLine.row 3), some (DeclLine.row 5),
      some (DeclLine.row 7), some (DeclLine.row 12), some (DeclLine.row 15),
      some (DeclLine.row 18), some (DeclLine.row 19), some (DeclLine.label 0 1)] := rfl
  have hmem : ∀ {d : DeclLine}, some d ∈ declsOf T → d = .row 3 ∨ d = .row 5 ∨
      d = .row 7 ∨ d = .row 12 ∨ d = .row 15 ∨ d = .row 18 ∨ d = .row 19 ∨
      d = .label 0 1 := by
    intro d hd
    rw [hdecls] at hd
    simp only [List.mem_cons, List.mem_singleton, Option.some.injEq] at hd
    exact hd
  have hdl : declLines T = [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18,
      .row 19, .label 0 1] := rfl
  have hrows : rowsOfText T = [3, 5, 7, 12, 15, 18, 19] := rfl
  have hlab : labelOfText T 0 = 1 := rfl
  have hos : osOfText T = 0 := rfl
  refine ⟨T, ⟨rfl, ?_, ?_, ?_⟩, ⟨0, by rw [hlab]; omega⟩, by rw [hos]; omega,
    by simp only [hrows, List.mem_cons, List.mem_singleton]; omega,
    by simp only [hrows, List.mem_cons, List.mem_singleton]; omega,
    by simp only [hrows, List.mem_cons, List.mem_singleton]; omega,
    by simp only [hrows, List.mem_cons, List.mem_singleton]; omega,
    by simp only [hrows, List.mem_cons, List.mem_singleton]; omega,
    by simp only [hrows, List.mem_cons, List.mem_singleton]; omega,
    by simp only [hrows, List.mem_cons, List.mem_singleton]; omega⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd
      rw [hdecls] at hd
      simp only [List.mem_cons, List.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro dv c ps h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro dv₁ c₁ ps₁ dv₂ c₂ ps₂ h _ _ _ _; rcases hmem h with hh | hh | hh | hh | hh | hh |
        hh | hh <;> cases hh
    · intro dv c ps h _; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro dv c ps h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro b h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c₁ l c₂ h _; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro k h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c n p r h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r k h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro d n h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro as h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q ws h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r g h _; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r h _; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c l k h _; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c l h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro n h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro i h
      rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh
      · injection hh with hi; subst hi
        refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
        simp only [rowKinds, List.mem_cons, List.mem_singleton]
        omega
      · injection hh with hi; subst hi
        refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
        simp only [rowKinds, List.mem_cons, List.mem_singleton]
        omega
      · injection hh with hi; subst hi
        refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
        simp only [rowKinds, List.mem_cons, List.mem_singleton]
        omega
      · injection hh with hi; subst hi
        refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
        simp only [rowKinds, List.mem_cons, List.mem_singleton]
        omega
      · injection hh with hi; subst hi
        refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
        simp only [rowKinds, List.mem_cons, List.mem_singleton]
        omega
      · injection hh with hi; subst hi
        refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
        simp only [rowKinds, List.mem_cons, List.mem_singleton]
        omega
      · injection hh with hi; subst hi
        refine ⟨by omega, ?_, fun hk => by omega, fun hk => by omega, by omega⟩
        simp only [rowKinds, List.mem_cons, List.mem_singleton]
        omega
      · cases hh
    · intro n i _ h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro i j h _; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c n h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro l n h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro l n h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c n h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c d h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c ch h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro d n h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q ws h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c n p r h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c b h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r k h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro ch ts h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro d n h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro dv c ps h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro b h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro ch q side ts h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;>
        cases hh
    · intro c cs h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c qs h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro k pt h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro n h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q n h
      rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> injection hh with hq hn <;>
        subst hq <;> subst hn
      · exact ⟨by omega, by omega⟩
    · intro b n h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro as h _; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro c l h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro d e h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · rw [hdl]
      simp only [List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some,
        List.append_nil, List.nodup_cons, List.nodup_nil, List.not_mem_nil, not_false_eq_true,
        and_true, List.nodup_singleton]
    · intro q p r c k _ h; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro q p r h
      rcases h with h | ⟨g, h⟩ <;> rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;>
        cases hh
    · intro c
      constructor
      · rintro ⟨cs, h⟩; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
      · rintro ⟨qs, h⟩; rcases hmem h with hh | hh | hh | hh | hh | hh | hh | hh <;> cases hh
    · intro line hl
      have hnil : (splitChars (· == '\n')
          (stripText 0 T.toList)).dropWhile headerLine = [] := rfl
      rw [hnil] at hl
      exact absurd hl List.not_mem_nil
  · intro i f h
    refine Or.inl ?_
    have hhead : headerLen T = (lineForms T).length := rfl
    have hi : i < (lineForms T).length := by
      by_contra hc
      have hnone : (lineForms T)[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hc)
      rw [hnone] at h
      cases h
    omega
  · intro c l h
    have hnil : entriesOfText T = [] := rfl
    rw [hnil] at h
    simp only [List.not_mem_nil] at h

end Gabbro.Core.Goal
