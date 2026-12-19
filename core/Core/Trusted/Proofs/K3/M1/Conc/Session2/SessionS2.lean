module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.Rows
public import Core.Trusted.Proofs.K3.M1.Conc.Session.SessionS
public import Core.Trusted.Goal.StatementNonVacuous
public import Core.Trusted.Proofs.Platform.S.Contract

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The S image of the output-first session program `p_sessC` (assignment K3-W5):
  its template sends first (the output segment: `rdi/rsi/rcx/r8=0`, `rax=1`
  output call at `5`), then loops the take-and-send segment (input call at `8`,
  answer into `rdx`, output call at `15`, jump back to the input segment at
  `6`). Paired with `p_sessB`, whose template takes and sends in its loop, the
  causal order on S is `C_out -> B_in -> B_out -> C_in -> C_out -> ...`.
-/

/-- The S template of `p_sessC`: send first, then take and send in a loop. -/
def sessCTemplate : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
   (S.SInstr.movRI .rcx 0, none), (S.SInstr.movRI .r8 0, none),
   (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, none),
   (S.SInstr.movRI .rax 0, none), (S.SInstr.movRI .rdi 0, none),
   (S.SInstr.syscall, none), (S.SInstr.movRR .rdx .rax, none),
   (S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
   (S.SInstr.movRI .rcx 0, none), (S.SInstr.movRI .r8 0, none),
   (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, none),
   (S.SInstr.jmp 6, none)]

/-- The code the rules produce for `p_sessC` whose one form has the
    output-first template: the template itself, relocations by `0`. -/
theorem sessC_srules_code {M : CodeModel}
    (hf : M.srules.forms p_sessC = [p_sessC])
    (ht : M.srules.template p_sessC = sessCTemplate) :
    M.srules.code p_sessC = sessCTemplate := by
  simp only [S.Rules.code, hf, ht, S.layout, S.SInstr.reloc, List.map_cons, List.map_nil,
    List.append_nil, Nat.add_zero, sessCTemplate]

/-- The image code of `p_sessC` is its template read off at each address. -/
theorem sessC_simage_code {M : CodeModel}
    (hf : M.srules.forms p_sessC = [p_sessC])
    (ht : M.srules.template p_sessC = sessCTemplate) (a : Nat) :
    (M.simage p_sessC).code a = (sessCTemplate[a]?).map Prod.fst := by
  show ((M.srules.code p_sessC)[a]?).map Prod.fst = (sessCTemplate[a]?).map Prod.fst
  rw [sessC_srules_code hf ht]

/-- No image instruction of `p_sessC` stands at or above `17`. -/
theorem sessC_simage_code_none {M : CodeModel}
    (hf : M.srules.forms p_sessC = [p_sessC])
    (ht : M.srules.template p_sessC = sessCTemplate) {a : Nat}
    (ha : 17 ≤ a) : (M.simage p_sessC).code a = none := by
  rw [sessC_simage_code hf ht]
  have hlen : sessCTemplate.length = 17 := rfl
  have hnone : sessCTemplate[a]? = none :=
    List.getElem?_eq_none_iff.mpr (by rw [hlen]; exact ha)
  rw [hnone]
  rfl

/-- The host contract of `p_sessC`: the generic contract. -/
theorem pSessC_scontract {M : CodeModel} : M.scontract p_sessC = S.genericContract := by
  have hf : (decide (17 ∈ rowsOfText p_sessC)) = false := by
    rw [decide_eq_false_iff_not]
    intro hm
    rw [pSessC_text.2.1] at hm
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      reduceCtorEq] at hm
    omega
  have hs19 : (decide (19 ∈ rowsOfText p_sessC)) = false := by
    rw [decide_eq_false_iff_not]
    intro hm
    rw [pSessC_text.2.1] at hm
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      reduceCtorEq] at hm
    omega
  simp only [CodeModel.scontract, pSessC_text.2.1, pSessC_text.2.2.1, pSessC_text.2.2.2.2,
    S.osCatalogue, Option.getD_some, hf, hs19]
  rfl

/-- The generic host keeps the contract of `p_sessC`. -/
theorem sessC_osOk {M : CodeModel} :
    S.OsOk (M.scontract p_sessC) S.genericOs := by
  rw [pSessC_scontract]
  exact Gabbro.Core.S.osOk_genericOs.1

/-- One S hardware choice admitted by the rows `[7,7,3]` of `p_sessC`, with a
    one-store buffer bound and no faults, crashes or cpu faults. -/
theorem sessC_hwOkS_exists {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_sessC = [p_sessC])
    (ht : M.srules.template p_sessC = sessCTemplate) :
    ∃ hw, M.hwOkS p_sessC hw ∧ hw.bufLimit = some 0 ∧
      hw.crashes = false ∧ hw.faults = false ∧ hw.cpuFaults = false := by
  obtain ⟨h, hplat, -, -, -, -, hpage, -, -, -, -, -, -, -, -, -, hholds⟩ :=
    Gabbro.Core.Goal.M1.RefNamed.refHwExists
  set hw : S.SHw := { S.shwZero with
    hash := h.hash, mac := h.mac, keyOf := h.keyOf,
    retAddr := fun i => i % 2 ^ 32, doit := true, fixedFreq := true, valPrefetch := false,
    specBarrier := true, specFollowsCode := true, sampling := false, bufLimit := some 0,
    pageBytes := 4096, confined := fun _ => false, imageIntact := true } with hwdef
  have key : M.rowsOfS p_sessC = [7, 3, 18] →
      (∀ a, 17 ≤ a → (M.simage p_sessC).code a = none) → M.hwOkS p_sessC hw := by
    intro hrowsS hcode17
    refine ⟨h, fun i hi => ?_, hplat, rfl, rfl, rfl, ?_, rfl, (fun hc => by cases hc),
      (fun hc => by cases hc), (fun hc => by cases hc),
      fun i => Nat.mod_lt i (by omega), fun i j hi hj hij => ?_,
      fun hcon => ?_, fun hcon => ?_, fun hcon => ?_, fun hcon => ?_, (fun _ => rfl),
      fun hcon => ?_, fun hcon => ?_, ⟨0, rfl⟩,
      fun c => ?_, rfl⟩
    · rw [hrowsS] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact hholds 3 List.mem_cons_self
      · exact hholds 18 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    · show (4096 : Nat) = 8 * h.pageWords
      rw [hpage]
    · have hi17 : i < 17 := by
        by_contra hcon
        rw [hcode17 i (by omega)] at hi
        cases hi
      have hj17 : j < 17 := by
        by_contra hcon
        rw [hcode17 j (by omega)] at hj
        cases hj
      show i % 2 ^ 32 < j % 2 ^ 32
      rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 32), Nat.mod_eq_of_lt (by omega : j < 2 ^ 32)]
      omega
    · obtain ⟨i, hi, hi5⟩ := hcon
      rw [hrowsS] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> omega
    · obtain ⟨i, hi, hi10⟩ := hcon
      have hi' : i ∈ ([7, 3, 18] : List Nat) := hrowsS ▸ hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
      rcases hi' with rfl | rfl | rfl <;> omega
    · obtain ⟨i, hi, hi15⟩ := hcon
      have hi' : i ∈ ([7, 3, 18] : List Nat) := hrowsS ▸ hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
      rcases hi' with rfl | rfl | rfl <;> omega
    · obtain ⟨i, hi, hi12⟩ := hcon
      have hi' : i ∈ ([7, 3, 18] : List Nat) := hrowsS ▸ hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
      rcases hi' with rfl | rfl | rfl <;> omega
    · obtain ⟨i, hi, hm⟩ := hcon
      rw [hrowsS] at hi
    · obtain ⟨i, hi, hm⟩ := hcon
      have hi' : i ∈ ([7, 3, 18] : List Nat) := hrowsS ▸ hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
      rcases hi' with rfl | rfl | rfl <;> omega
    · constructor
      · intro hc
        cases hc
      · intro hcon
        obtain ⟨i, hi, hi0, -⟩ := hcon
        rw [hrowsS] at hi
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> omega
  refine ⟨hw, key (pSessC_rowsOfS hE) (fun a ha => sessC_simage_code_none hf ht ha),
    rfl, rfl, rfl, rfl⟩

end Gabbro.Core.Goal.M1.Session2
