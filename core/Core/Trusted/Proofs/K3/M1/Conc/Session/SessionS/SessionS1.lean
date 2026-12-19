module

public import Core.Trusted.Proofs.K3.M1.Conc.Session.Rows
public import Core.Trusted.Proofs.K3.M1.Conc.Session.Pair
public import Core.Trusted.Goal.StatementNonVacuous
public import Core.Trusted.Proofs.Platform.S.Contract
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.StepClassA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The S image of the session pair (assignment K3-W5): both texts are one form whose
  template asks once (`rax=0` input call at `2`, answer into `rdx`), then loops the
  take-and-send segment (`rdi/rsi/rcx/r8=0`, `rax=1` output call at `9`, jump to `0`,
  the input segment). Under
  the form/template hypotheses on a model, the image code, the hardware choice the
  rows `[7,7,3]` admit, the generic host, and the two-move prefix trace on which both
  threads stand at the input call are proved here (the waiting group over S, NV:171).
-/

/-- The S template of `p_sessA` and of `p_sessB`: the ask segment, then the
    take-and-send loop (input segment, payload move, output segment, jump back
    to the input segment), so each loop round takes as it sends. -/
def sessTemplate : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rax 0, none), (S.SInstr.movRI .rdi 0, none), (S.SInstr.syscall, none),
   (S.SInstr.movRR .rdx .rax, none), (S.SInstr.movRI .rdi 0, none),
   (S.SInstr.movRI .rsi 0, none), (S.SInstr.movRI .rcx 0, none),
   (S.SInstr.movRI .r8 0, none), (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, none),
   (S.SInstr.jmp 0, none)]

/-- The one S link of the session pair: channel `0` of program `0` to channel `0` of
    program `1`. -/
def sessSLink : S.SLink := ⟨0, 0, 1, 0⟩

/-- The code the rules produce for a session text whose one form has the session
    template: the template itself, relocations by `0`. -/
theorem sess_srules_code {M : CodeModel} {p : String}
    (hf : M.srules.forms p = [p]) (ht : M.srules.template p = sessTemplate) :
    M.srules.code p = sessTemplate := by
  simp only [S.Rules.code, hf, ht, S.layout, S.SInstr.reloc, List.map_cons, List.map_nil,
    List.append_nil, Nat.add_zero, sessTemplate]

/-- The image code of a session text is the session template read off at each address. -/
theorem sess_simage_code {M : CodeModel} {p : String}
    (hf : M.srules.forms p = [p]) (ht : M.srules.template p = sessTemplate) (a : Nat) :
    (M.simage p).code a = (sessTemplate[a]?).map Prod.fst := by
  show ((M.srules.code p)[a]?).map Prod.fst = (sessTemplate[a]?).map Prod.fst
  rw [sess_srules_code hf ht]

/-- The image code of `p_sessA` at the ask-segment addresses. -/
theorem sessA_simage_code012 {M : CodeModel}
    (hf : M.srules.forms p_sessA = [p_sessA]) (ht : M.srules.template p_sessA = sessTemplate) :
    (M.simage p_sessA).code 0 = some (.movRI .rax 0) ∧
      (M.simage p_sessA).code 1 = some (.movRI .rdi 0) ∧
      (M.simage p_sessA).code 2 = some .syscall := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [sess_simage_code hf ht] <;> rfl

/-- The image code of `p_sessB` at the ask-segment addresses. -/
theorem sessB_simage_code012 {M : CodeModel}
    (hf : M.srules.forms p_sessB = [p_sessB]) (ht : M.srules.template p_sessB = sessTemplate) :
    (M.simage p_sessB).code 0 = some (.movRI .rax 0) ∧
      (M.simage p_sessB).code 1 = some (.movRI .rdi 0) ∧
      (M.simage p_sessB).code 2 = some .syscall := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [sess_simage_code hf ht] <;> rfl

/-- No image instruction of a session text stands at or above `11`. -/
theorem sess_simage_code_none {M : CodeModel} {p : String}
    (hf : M.srules.forms p = [p]) (ht : M.srules.template p = sessTemplate) {a : Nat}
    (ha : 11 ≤ a) : (M.simage p).code a = none := by
  rw [sess_simage_code hf ht]
  have hlen : sessTemplate.length = 11 := rfl
  have hnone : sessTemplate[a]? = none :=
    List.getElem?_eq_none_iff.mpr (by rw [hlen]; exact ha)
  rw [hnone]
  rfl

/-- The session declaration of the image of a text is its text declaration. -/
theorem sess_simage_decl_session {M : CodeModel} {p : String} :
    (M.simage p).decl.session = (Decl.ofText p).session := rfl

/-- A text selecting the generic contract (os `0`), declaring no durable region and
    neither row 17 nor row 19 has the generic contract. -/
theorem scontract_eq_generic_of {M : CodeModel} {p : String} (hos : osOfText p = 0)
    (hdur : durableOfText p = none) (h17 : ¬ (17 ∈ rowsOfText p))
    (h19 : ¬ (19 ∈ rowsOfText p)) :
    M.scontract p = S.genericContract := by
  show ({ (S.osCatalogue (osOfText p)).getD S.genericContract with
    persistent := fun x => match durableOfText p with
      | some (b, n) => decide (8 * b ≤ x ∧ x < 8 * b + 8 * n)
      | none => false,
    freshRandom := decide (17 ∈ rowsOfText p),
    fairSched := decide (19 ∈ rowsOfText p) } : S.OsContract) = S.genericContract
  rw [hos, hdur, decide_eq_false h17, decide_eq_false h19]
  rfl

/-- The host contract of `p_sessA`: the generic contract. -/
theorem pSessA_scontract {M : CodeModel} : M.scontract p_sessA = S.genericContract :=
  scontract_eq_generic_of pSessA_text.2.2.1 pSessA_text.2.2.2.2
    (by
      rw [pSessA_text.2.1]
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      intro h
      rcases h with h | h | h <;> exact absurd h (by decide))
    (by
      rw [pSessA_text.2.1]
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      intro h
      rcases h with h | h | h <;> exact absurd h (by decide))

/-- The host contract of `p_sessB`: the generic contract. -/
theorem pSessB_scontract {M : CodeModel} : M.scontract p_sessB = S.genericContract :=
  scontract_eq_generic_of pSessB_text.2.2.1 pSessB_text.2.2.2.2
    (by
      rw [pSessB_text.2.1]
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      intro h
      rcases h with h | h | h <;> exact absurd h (by decide))
    (by
      rw [pSessB_text.2.1]
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      intro h
      rcases h with h | h | h <;> exact absurd h (by decide))

/-- The generic host keeps the contract of both session texts. -/
theorem sess_osOk {M : CodeModel} :
    S.OsOk (M.scontract p_sessA) S.genericOs ∧ S.OsOk (M.scontract p_sessB) S.genericOs := by
  rw [pSessA_scontract, pSessB_scontract]
  exact ⟨Gabbro.Core.S.osOk_genericOs.1, Gabbro.Core.S.osOk_genericOs.1⟩

/-- One S hardware choice admitted by the rows `[7,7,3]` of both session texts, with a
    one-store buffer bound and no faults, crashes or cpu faults. -/
theorem sess_hwOkS_exists {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hfA : M.srules.forms p_sessA = [p_sessA]) (htA : M.srules.template p_sessA = sessTemplate)
    (hfB : M.srules.forms p_sessB = [p_sessB]) (htB : M.srules.template p_sessB = sessTemplate) :
    ∃ hw, M.hwOkS p_sessA hw ∧ M.hwOkS p_sessB hw ∧ hw.bufLimit = some 0 ∧
      hw.crashes = false ∧ hw.faults = false ∧ hw.cpuFaults = false := by
  obtain ⟨h, hplat, -, -, -, -, hpage, -, -, -, -, -, -, -, -, -, hholds⟩ :=
    Gabbro.Core.Goal.M1.RefNamed.refHwExists
  set hw : S.SHw := { S.shwZero with
    hash := h.hash, mac := h.mac, keyOf := h.keyOf,
    retAddr := fun i => i % 2 ^ 32, doit := true, fixedFreq := true, valPrefetch := false,
    specBarrier := true, specFollowsCode := true, sampling := false, bufLimit := some 0,
    pageBytes := 4096, confined := fun _ => false, imageIntact := true } with hwdef
  have key : ∀ {txt : String}, M.rowsOfS txt = [7, 3, 18] →
      (∀ a, 11 ≤ a → (M.simage txt).code a = none) → M.hwOkS txt hw := by
    intro txt hrowsS hcode11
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
    · have hi11 : i < 11 := by
        by_contra hcon
        rw [hcode11 i (by omega)] at hi
        cases hi
      have hj11 : j < 11 := by
        by_contra hcon
        rw [hcode11 j (by omega)] at hj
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
      have hi' : i ∈ ([7, 3, 18] : List Nat) := hrowsS ▸ hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
      rcases hi' with rfl | rfl | rfl <;> first | rfl | exact absurd hm (by omega)
    · obtain ⟨i, hi, hm⟩ := hcon
      have hi' : i ∈ ([7, 3, 18] : List Nat) := hrowsS ▸ hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
      rcases hi' with rfl | rfl | rfl <;> exact absurd hm (by omega)
    · constructor
      · intro hc
        cases hc
      · intro hcon
        obtain ⟨i, hi, hi0, -⟩ := hcon
        rw [hrowsS] at hi
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> omega
  refine ⟨hw, key (pSessA_rowsOfS hE) (fun a ha => sess_simage_code_none hfA htA ha),
    key (pSessB_rowsOfS hE) (fun a ha => sess_simage_code_none hfB htB ha), rfl, rfl, rfl, rfl⟩

end Gabbro.Core.Goal.M1.Session
