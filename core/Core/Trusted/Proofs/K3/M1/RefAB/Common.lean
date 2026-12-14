module

public import Core.Trusted.Proofs.K3.M1.DeclOf
public import Core.Trusted.Proofs.K3.M1.StmtOk
public import Core.Trusted.Proofs.K3.TextCode
public import Core.Trusted.Proofs.Platform.Hardware
public import Core.Trusted.Goal.StatementNonVacuous

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Common ground for the list refuters (NV:228/230): a hardware choice satisfying the
  catalogue rows the refuter texts select, the code facts of a printed header/body text
  under a model pinned to the trusted elaboration, and two small utilities (function
  update at and away from its point, the branch-label join at zero).
-/

/-- Function update at its own point. -/
theorem updAtSelf {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) :
    upd f a b a = b := by
  simp only [upd, ↓reduceIte]

/-- Function update away from its point. -/
theorem updAtOther {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (b : β) (h : x ≠ a) :
    upd f a b x = f x := by
  simp only [upd, h, ↓reduceIte]

/-- Joining a zero label changes nothing. -/
theorem joinLabel_zero_right (a : Nat) : joinLabel a 0 = a := by
  simp only [joinLabel, Nat.or_zero]

/-- Joining a zero label on the left changes nothing. -/
theorem joinLabel_zero_left (a : Nat) : joinLabel 0 a = a := by
  simp only [joinLabel, Nat.zero_or]

/-- A hardware choice whose platform duties hold, fault-free, with constant duration and
    touch, satisfying rows `3, 5, 7, 10, 12, 15, 16`. -/
theorem refHwExists : ∃ h : Hw, h.PlatformOk ∧ h.faults = false ∧ h.cpuFaults = false ∧
    h.crashes = false ∧ h.blindHost = false ∧ h.pageWords = 512 ∧ h.specWindow = 0 ∧
    h.storeBypass = false ∧ h.bufferSampling = false ∧ h.specBarrier = true ∧
    h.specFollowsCode = true ∧ h.dur = (fun _ _ _ => 1) ∧ h.touch = (fun _ _ _ => 0) ∧
    h.wall = (fun tl => tl.foldl (fun acc p => acc + p.2) 0) ∧
    h.timingCell = (fun _ => 0) ∧ h.confined = (fun _ => true) ∧ h.mca = false ∧
    ∀ i ∈ ([3, 5, 7, 10, 12, 15, 16] : List Nat), (catalogue i).holds h := by
  obtain ⟨h0, hh0⟩ := Hw.CryptoOk_erfuellbar
  set h : Hw := { h0 with
    pageWords := 512, dur := fun _ _ _ => 1, touch := fun _ _ _ => 0,
    wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, storeBypass := false,
      bufferSampling := false, specBarrier := true, specFollowsCode := true,
      cpuFaults := false, faults := false, crashes := false, dmaCoherent := true,
      iommuFlushOnRevoke := true, persistAtomic8 := true, blindHost := false,
      specWindow := 0, timingCell := fun _ => 0, confined := fun _ => true,
      mca := false } with hhdef
  refine ⟨h, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, ?_⟩
  · refine ⟨hh0, ⟨9, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_, rfl, rfl, rfl⟩
    intro tl x
    show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
    rw [List.foldl_append]
    exact Nat.le_refl _
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rfl
    · refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, rfl⟩
    · exact rfl
    · exact rfl
    · exact rfl
    · exact rfl
    · exact ⟨rfl, by show (512 : Nat) ≠ 0; omega, rfl⟩

/-- Overwriting the fault, crash, atomicity, confinement and blind-host fields of a
    hardware choice keeps its platform duties. -/
theorem platformOk_with {h : Hw} (hp : h.PlatformOk) (f cf cr mc bh : Bool)
    (conf : Ctx → Bool) :
    ({ h with
      faults := f, cpuFaults := cf, crashes := cr, mca := mc, blindHost := bh,
      confined := conf }).PlatformOk := by
  obtain ⟨hc, hpage, hdur, hwall0, hwall, hdma, hflush, hpersist⟩ := hp
  exact ⟨hc, hpage, hdur, hwall0, hwall, hdma, hflush, hpersist⟩

/-- The blind host of the default contract (host `0`, the generic contract) is false. -/
theorem blind_osZero :
    ((S.osCatalogue 0).map fun c => c.io.blind).getD false = false := by
  have h0 : S.osCatalogue 0 = some S.genericContract := rfl
  rw [h0]
  rfl

/-- Selected rows holding, platform duties and a matching blind host give `rowsHold`. -/
theorem rowsHold_of {M : CodeModel} {p : String} {h : Hw}
    (hrows : ∀ i ∈ M.rowsOf p, (catalogue i).holds h) (hplat : h.PlatformOk)
    (hblind : h.blindHost =
      ((S.osCatalogue (osOfText p)).map fun c => c.io.blind).getD false) :
    M.rowsHold p h :=
  ⟨hrows, hplat, hblind⟩

/-- A row in a conditional row list holds when every row of the list holds. -/
theorem holds_of_mem_ite {C : Prop} [Decidable C] {l : List Nat} {h : Hw}
    (hl : ∀ i ∈ l, (catalogue i).holds h) {i : Nat}
    (hi : i ∈ (if C then l else [])) : (catalogue i).holds h := by
  by_cases hc : C
  · rw [if_pos hc] at hi
    exact hl i hi
  · rw [if_neg hc] at hi
    cases hi

open Classical in
/-- The trusted rows of a printed text, expanded. -/
theorem rowsOf_printTextOf_eq {M : CodeModel} {ds : List DeclLine} {ss : List Stmt} :
    M.rowsOf (printTextOf ds ss) =
      rowsOfText (printTextOf ds ss) ++
        (if (∃ pc r k d pu, (M.code (printTextOf ds ss)).instr pc =
              some (.mac r k d pu)) ∨
            (∃ pc k n pu al, (M.code (printTextOf ds ss)).instr pc =
              some (.crypto k n pu al)) ∨
            (∃ pc k d, (M.code (printTextOf ds ss)).instr pc = some (.wrap k d)) ∨
            (∃ pc k sz lb pu ly ex, (M.code (printTextOf ds ss)).instr pc =
              some (.alloc k sz lb 1 pu ly ex)) ∨
            ∃ pc k st sz lb pu ly ex, (M.code (printTextOf ds ss)).instr pc =
              some (.allocS k st sz lb 1 pu ly ex) then [5, 10, 12, 15] else []) ++
        (if ∃ pc r a b, (M.code (printTextOf ds ss)).instr pc =
            some (.ctEq r a b) then [5, 15] else []) ++
        (if ((S.osCatalogue (osOfText (printTextOf ds ss))).map
            fun c => c.io.blind).getD false = true then [5, 15] else []) ++
        [7] ++
        (if (M.decl (printTextOf ds ss)).faults = none then [3] else []) :=
  rfl

/-- The keyed-shape rows `5, 10, 12, 15` hold of the reference hardware. -/
theorem holds_of_mem_keys {C : Prop} [Decidable C] {h : Hw}
    (hholds : ∀ i ∈ ([3, 5, 7, 10, 12, 15, 16] : List Nat), (catalogue i).holds h)
    {i : Nat} (hi : i ∈ (if C then [5, 10, 12, 15] else [])) :
    (catalogue i).holds h :=
  holds_of_mem_ite (fun j hj => hholds j (by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj ⊢
    rcases hj with h | h | h | h <;> omega)) hi

/-- The rows `5, 15` hold of the reference hardware, conditionally. -/
theorem holds_of_mem_5_15 {C : Prop} [Decidable C] {h : Hw}
    (hholds : ∀ i ∈ ([3, 5, 7, 10, 12, 15, 16] : List Nat), (catalogue i).holds h)
    {i : Nat} (hi : i ∈ (if C then [5, 15] else [])) :
    (catalogue i).holds h :=
  holds_of_mem_ite (fun j hj => hholds j (by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj ⊢
    rcases hj with h | h <;> omega)) hi

/-- Row `3` holds of the reference hardware, conditionally. -/
theorem holds_of_mem_3 {C : Prop} [Decidable C] {h : Hw}
    (hholds : ∀ i ∈ ([3, 5, 7, 10, 12, 15, 16] : List Nat), (catalogue i).holds h)
    {i : Nat} (hi : i ∈ (if C then [3] else [])) :
    (catalogue i).holds h :=
  holds_of_mem_ite (fun j hj => hholds j (by
    simp only [List.mem_singleton] at hj
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    omega)) hi

open Classical in
/-- Membership in the trusted rows of a printed text, expanded to its six parts. -/
theorem rowsOf_mem_cases_disj {M : CodeModel} {ds : List DeclLine} {ss : List Stmt}
    {i : Nat} (hi : i ∈ M.rowsOf (printTextOf ds ss)) :
    ((((i ∈ rowsOfText (printTextOf ds ss) ∨
      i ∈ (if (∃ pc r k d pu, (M.code (printTextOf ds ss)).instr pc =
              some (.mac r k d pu)) ∨
            (∃ pc k n pu al, (M.code (printTextOf ds ss)).instr pc =
              some (.crypto k n pu al)) ∨
            (∃ pc k d, (M.code (printTextOf ds ss)).instr pc = some (.wrap k d)) ∨
            (∃ pc k sz lb pu ly ex, (M.code (printTextOf ds ss)).instr pc =
              some (.alloc k sz lb 1 pu ly ex)) ∨
            ∃ pc k st sz lb pu ly ex, (M.code (printTextOf ds ss)).instr pc =
              some (.allocS k st sz lb 1 pu ly ex) then [5, 10, 12, 15] else [])) ∨
      i ∈ (if ∃ pc r a b, (M.code (printTextOf ds ss)).instr pc =
            some (.ctEq r a b) then [5, 15] else [])) ∨
      i ∈ (if ((S.osCatalogue (osOfText (printTextOf ds ss))).map
            fun c => c.io.blind).getD false = true then [5, 15] else [])) ∨
      i ∈ [7]) ∨
      i ∈ (if (M.decl (printTextOf ds ss)).faults = none then [3] else []) := by
  rw [rowsOf_printTextOf_eq] at hi
  repeat (rw [List.mem_append] at hi)
  exact hi

/-- Every catalogue row selected by the trusted rows of a printed text without a host
    line, on the reference hardware under any model pinned to the trusted elaboration,
    holds whenever the rows the text itself selects hold: the extra rows a code shape
    adds (`5, 10, 12, 15` for keyed shapes, `5, 15` for a comparison) and the standing
    rows `7` and `3` are among the reference hardware's rows. -/
theorem rowsOf_mem_cases {M : CodeModel} (hE : M.elaborate = elaborateText)
    {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0) {h : Hw}
    (hholds : ∀ i ∈ ([3, 5, 7, 10, 12, 15, 16] : List Nat), (catalogue i).holds h)
    (hrow : ∀ i ∈ rowsOfText (printTextOf ds ss), (catalogue i).holds h)
    {i : Nat} (hi : i ∈ M.rowsOf (printTextOf ds ss)) :
    (catalogue i).holds h := by
  classical
  have hdisj := rowsOf_mem_cases_disj hi
  refine Or.elim hdisj (fun h => ?_) (fun h => ?_)
  · refine Or.elim h (fun h => ?_) (fun h => ?_)
    · refine Or.elim h (fun h => ?_) (fun h => ?_)
      · refine Or.elim h (fun h => ?_) (fun h => ?_)
        · refine Or.elim h (fun h => hrow i h)
            (fun h => holds_of_mem_keys hholds h)
        · exact holds_of_mem_5_15 hholds h
      · exact holds_of_mem_5_15 hholds h
    · simp only [List.mem_singleton] at h
      subst h
      exact hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact holds_of_mem_3 hholds h

/-- The code of a printed text under a pinned model, with no declared devices, is its
    elaboration. -/
theorem code_eq_elaborate {M : CodeModel} (hE : M.elaborate = elaborateText)
    {ds : List DeclLine} {ss : List Stmt}
    (hdev : devicesOfText (printTextOf ds ss) = []) :
    M.code (printTextOf ds ss) = elaborateText (printTextOf ds ss) := by
  simp only [CodeModel.code, hE, hdev, Gabbro.Core.LibAB.withDevices]

/-- No instruction of a printed header/body text stands at or past its last line. -/
theorem elaborateText_instr_none_ge {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) {pc : Nat}
    (hpc : ds.length + ss.length ≤ pc) :
    (elaborateText (printTextOf ds ss)).instr pc = none := by
  have hnone : (List.range (ds.length + ss.length))[pc]? = none :=
    List.getElem?_eq_none_iff.mpr (by simp only [List.length_range]; exact hpc)
  simp only [elaborateText, placed_printTextOf hss hne, List.getElem?_map, hnone,
    Option.map_none, Option.bind_none]

/-- Every instruction of a printed header/body text is the elaboration of one of its
    body forms, at that form's line. -/
theorem elaborateText_instr_cases {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) {pc : Nat}
    {i : Instr} (hi : (elaborateText (printTextOf ds ss)).instr pc = some i) :
    ∃ j s, j < ss.length ∧ pc = ds.length + j ∧ ss[j]? = some s ∧
      i = elaborateStmt (namedRegs (printTextOf ds ss)) s := by
  by_cases hhead : pc < ds.length
  · rw [elaborateText_printTextOf_instr_header hss hne hhead] at hi
    cases hi
  · by_cases hge : ds.length + ss.length ≤ pc
    · rw [elaborateText_instr_none_ge hss hne hge] at hi
      cases hi
    · have hj : pc - ds.length < ss.length := by omega
      have hs : ss[pc - ds.length]? = some (ss[pc - ds.length]'hj) :=
        List.getElem?_eq_getElem hj
      refine ⟨pc - ds.length, ss[pc - ds.length]'hj, hj, by omega, hs, ?_⟩
      have h := elaborateText_printTextOf_instr hss hne hs
      rw [show ds.length + (pc - ds.length) = pc by omega] at h
      rw [h] at hi
      exact (Option.some.inj hi).symm

/-- The placed program of a printed header/body text has one fragment a line. -/
theorem placed_length_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) :
    (placed (printTextOf ds ss)).length = ds.length + ss.length := by
  rw [placed_printTextOf hss hne, List.length_map, List.length_range]

/-- Elaborating a numeral operand is the numeral itself, whatever the register names. -/
theorem elaborateOperand_num (names : List (List Char)) (n : Nat) :
    elaborateOperand names (.num n) = n := rfl

/-- The elaboration of a form whose operands are all numerals, constructor by
    constructor (the simp set the refuter bodies use). -/
theorem not_allSteps_at {init : State} {steps : Run} {P : State → Step → Prop}
    {k : Nat} {st : Step} (hk : steps[k]? = some st)
    (hbad : ¬ P (init.after (steps.take k)) st) :
    ¬ AllSteps init steps P :=
  fun h => hbad (h k st hk)

theorem domain_eq_nat : Domain = Nat := rfl

/-- The context type is the natural numbers (for rewriting Ctx-typed goals). -/
theorem ctx_eq_nat : Ctx = Nat := rfl

/-- `512` is below `2 ^ 64`, for the bounded declaration goals over Domain literals. -/
theorem pow64_ge_512 : 512 ≤ 2 ^ 64 := by
  have h : (2 : Nat) ^ 9 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Twenty-two is below `2 ^ 64` (the pow atom needs the bound for omega). -/
theorem pow64_ge_22 : 22 ≤ 2 ^ 64 := by
  have h63 : (1 : Nat) ≤ 2 ^ 63 := Nat.one_le_pow 63 2 (by omega)
  have h64 : (2 : Nat) ^ 64 = 2 ^ 63 * 2 := pow_succ 2 63
  omega

end Gabbro.Core.Goal.M1.RefAB
