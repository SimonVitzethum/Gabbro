module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.Templates
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.DeclFacts
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.StepClass
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common
public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The refuter text `r433` for NV:433 on S (assignment K3-W9): it asks the random
  question `0` once, whose declared label is `1`, so the answer is not shown to the
  observer at level `0`, and then exits. Its S template mirrors its body.
-/

/-- The header of `r433`: question `0` is a fair coin at label `1`. -/
def r433D : List DeclLine := [.random 0 [1, 1], .label 0 1, .row 7, .row 3]

/-- The body of `r433`: ask question `0` once, then stop. -/
def r433S : List Stmt :=
  [.ask (.num 0), .take (.num 1) (.num 0), .stop]

/-- The refuter text for NV:433. -/
def r433 : String := printTextOf r433D r433S

theorem r433_ne : r433D.length + r433S.length ≠ 0 := by
  simp only [r433D, r433S, List.length_cons, List.length_nil]; omega

theorem r433_declPrintable : ∀ d ∈ r433D, DeclPrintable d := by
  intro d hd
  simp only [r433D, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact List.cons_ne_nil _ _
  · exact True.intro
  · exact True.intro
  · exact True.intro

theorem r433_textOk : ∀ s ∈ r433S, StmtTextOk s := by
  intro s hs
  simp only [r433S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact stmtTextOk_ask
  · exact stmtTextOk_take
  · exact stmtTextOk_stop

theorem r433_text : declLines r433 = r433D ∧ rowsOfText r433 = [7, 3] ∧
    osOfText r433 = 0 ∧ entriesOfText r433 = [] ∧ durableOfText r433 = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [r433, declLines_printTextOf r433_declPrintable r433_textOk r433_ne,
      rowsOfText_printTextOf r433_declPrintable r433_textOk r433_ne,
      osOfText_printTextOf r433_declPrintable r433_textOk r433_ne,
      entriesOfText_printTextOf r433_declPrintable r433_textOk r433_ne,
      durableOfText_printTextOf r433_declPrintable r433_textOk r433_ne] <;>
    simp only [r433D] <;> rfl

theorem r433_random : (Decl.ofText r433).random 0 = [1, 1] := by
  simp only [r433, decl_random_printTextOf r433_declPrintable r433_textOk r433_ne]
  simp only [r433D]
  rfl

theorem r433_qlabel : (Decl.ofText r433).qlabel 0 = 1 ∧
    ∀ q, q ≠ 0 → (Decl.ofText r433).qlabel q = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [r433, decl_qlabel_printTextOf r433_declPrintable r433_textOk r433_ne]
    simp only [r433D, List.foldl_cons, List.foldl_nil, ↓reduceIte]
  · intro q hq
    have hnot : ¬ ((0 : Nat) = q) := fun hh => hq hh.symm
    simp only [r433, decl_qlabel_printTextOf r433_declPrintable r433_textOk r433_ne] <;>
      simp only [r433D, List.foldl_cons, List.foldl_nil, hnot, ↓reduceIte]

/-- `r433` declares no device. -/
theorem r433_devices : devicesOfText r433 = [] := by
  simp only [r433, devicesOfText_printTextOf r433_declPrintable r433_textOk r433_ne]
  simp only [r433D]
  rfl

/-- The fault declaration of `r433` is none. -/
theorem r433_faults : (Decl.ofText r433).faults = none := by
  simp only [r433, decl_faults_printTextOf r433_declPrintable r433_textOk r433_ne]
  simp only [r433D]
  rfl

/-- No statement of `r433` elaborates to a keyed, wrap, layout-allocation or
    comparison instruction. -/
theorem r433_nospec : ∀ s ∈ r433S, ∀ names, ∀ i, elaborateStmt names s = i →
    (∀ r k d pu, i ≠ .mac r k d pu) ∧ (∀ k n pu al, i ≠ .crypto k n pu al) ∧
    (∀ k d, i ≠ .wrap k d) ∧ (∀ k sz lb pu ly ex, i ≠ .alloc k sz lb 1 pu ly ex) ∧
    (∀ k st sz lb pu ly ex, i ≠ .allocS k st sz lb 1 pu ly ex) ∧
    (∀ r a b, i ≠ .ctEq r a b) := by
  intro s hs names i hi
  simp only [r433S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;>
    simp only [elaborateStmt, elaborateOperand] at hi <;>
    subst hi <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | exact fun _ _ _ _ _ _ _ h => by cases h
      | exact fun _ _ _ _ _ _ h => by cases h
      | exact fun _ _ _ _ h => by cases h
      | exact fun _ _ _ h => by cases h
      | exact fun _ _ h => by cases h

/-- The rows `r433` selects, under (E): none, since its text selects none. -/
theorem r433_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf r433 = [7, 3] := by
  simp only [CodeModel.rowsOf, r433_text.2.1]

/-- The template of `r433`: set the question register, the input call number, call,
    the exit call number, and call again. -/
def r433Template : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rax 0, none), (S.SInstr.syscall, none),
   (S.SInstr.movRI .rax 4, none), (S.SInstr.syscall, none)]

theorem r433Template_length : r433Template.length = 5 := by
  simp only [r433Template, List.length_cons, List.length_nil]

/-- The image code of `r433` under the (S) assumptions. -/
theorem r433_image_code {M : CodeModel}
    (hf : M.srules.forms r433 = [r433]) (ht : M.srules.template r433 = r433Template) :
    ∀ a, (M.simage r433).code a = (r433Template[a]?).map Prod.fst :=
  image_code_of hf ht

/-- The code table of `r433`. -/
theorem r433_code_table {M : CodeModel}
    (hf : M.srules.forms r433 = [r433]) (ht : M.srules.template r433 = r433Template) :
    ∀ a, (M.simage r433).code a =
      if a = 0 then some (.movRI .rdi 0)
      else if a = 1 then some (.movRI .rax 0)
      else if a = 2 then some .syscall
      else if a = 3 then some (.movRI .rax 4)
      else if a = 4 then some .syscall
      else none := by
  intro a
  rw [r433_image_code hf ht]
  by_cases h0 : a = 0
  · subst h0; simp only [r433Template, ↓reduceIte, List.getElem?_cons_zero, Option.map_some]
  by_cases h1 : a = 1
  · subst h1; simp only [r433Template, h0, ↓reduceIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some]
  by_cases h2 : a = 2
  · subst h2; simp only [r433Template, h0, h1, ↓reduceIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some]
  by_cases h3 : a = 3
  · subst h3; simp only [r433Template, h0, h1, h2, ↓reduceIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some]
  by_cases h4 : a = 4
  · subst h4; simp only [r433Template, h0, h1, h2, h3, ↓reduceIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some]
  · have hnone : r433Template[a]? = none :=
      List.getElem?_eq_none_iff.mpr (by
        simp only [r433Template, List.length_cons, List.length_nil]
        omega)
    simp only [h0, h1, h2, h3, h4, ↓reduceIte, hnone, Option.map_none]

/-- Every instruction of `r433Template` is a register instruction. -/
theorem r433Template_kind : ∀ i ∈ r433Template.map Prod.fst, RegInstr i := by
  intro i hi
  simp only [r433Template, List.map_cons, List.map_nil, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨.rdi, 0, lt_two_pow64 0 (by omega), rfl⟩
  · exact Or.inl ⟨.rax, 0, lt_two_pow64 0 (by omega), rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · exact Or.inl ⟨.rax, 4, lt_two_pow64 4 (by omega), rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

/-- One S hardware choice admitted by the rows of `r433` (none selected). -/
theorem r433_hwOkS_exists {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms r433 = [r433]) (ht : M.srules.template r433 = r433Template) :
    ∃ hw, M.hwOkS r433 hw ∧ hw.cpuFaults = false ∧ hw.faults = false ∧
      (∃ n, hw.bufLimit = some n) := by
  obtain ⟨h, hplat, -, -, -, -, hpage, -, -, -, -, -, -, -, -, -, hholds⟩ :=
    Gabbro.Core.Goal.M1.RefNamed.refHwExists
  set hw : S.SHw := { S.shwZero with
    hash := h.hash, mac := h.mac, keyOf := h.keyOf,
    retAddr := fun i => i % 2 ^ 32, doit := true, fixedFreq := true, valPrefetch := false,
    specBarrier := true, specFollowsCode := true, sampling := false, bufLimit := some 0,
    pageBytes := 4096, confined := fun _ => false } with hwdef
  have hrows : M.rowsOfS r433 = [7, 3] := by
    simp only [CodeModel.rowsOfS, r433_rowsOf hE]
  have hcode5 : ∀ a, 5 ≤ a → (M.simage r433).code a = none := by
    intro a ha
    have hne0 : ¬ a = 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (by decide) ha)
    have hne1 : ¬ a = 1 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (by decide) ha)
    have hne2 : ¬ a = 2 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (by decide) ha)
    have hne3 : ¬ a = 3 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (by decide) ha)
    have hne4 : ¬ a = 4 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (by decide) ha)
    rw [r433_code_table hf ht]
    simp only [hne0, hne1, hne2, hne3, hne4, ↓reduceIte]
  refine ⟨hw, ⟨h, fun i hi => ?_, hplat, rfl, rfl, rfl, ?_, rfl, (fun hc => by cases hc),
    (fun hc => by cases hc), (fun hc => by cases hc),
    fun i => Nat.mod_lt i (Nat.le_of_ble_eq_true rfl), fun i j hi hj hij => ?_,
    fun hcon => ?_, fun hcon => ?_, fun hcon => ?_, fun hcon => ?_, (fun _ => rfl),
    fun hcon => ?_, fun hcon => ?_, ⟨0, rfl⟩,
    fun c => ?_, rfl⟩, rfl, rfl, ⟨0, rfl⟩⟩
  · rw [hrows] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hholds 7 (List.mem_cons_of_mem 3 (List.mem_cons_of_mem 5 List.mem_cons_self))
    · exact hholds 3 List.mem_cons_self
  · show (4096 : Nat) = 8 * h.pageWords
    rw [hpage]
  · have hi5 : i < 5 := by
      by_contra hcon
      rw [hcode5 i (Nat.le_of_not_lt hcon)] at hi
      cases hi
    have hj5 : j < 5 := by
      by_contra hcon
      rw [hcode5 j (Nat.le_of_not_lt hcon)] at hj
      cases hj
    show i % 2 ^ 32 < j % 2 ^ 32
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi5 (Nat.le_of_ble_eq_true rfl)),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hj5 (Nat.le_of_ble_eq_true rfl))]
    exact hij
  · obtain ⟨i, hi, hi5⟩ := hcon
    rw [hrows] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact absurd hi5 (by decide)
    · exact absurd hi5 (by decide)
  · obtain ⟨i, hi, hi10⟩ := hcon
    rw [hrows] at hi
  · obtain ⟨i, hi, hi15⟩ := hcon
    rw [hrows] at hi
  · obtain ⟨i, hi, hi12⟩ := hcon
    rw [hrows] at hi
  · obtain ⟨i, hi, hi18⟩ := hcon
    rw [hrows] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact absurd hi18 (by decide)
    · exact absurd hi18 (by decide)
  · obtain ⟨i, hi, hm⟩ := hcon
    rw [hrows] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)
  · constructor
    · intro hc
      cases hc
    · intro hcon
      obtain ⟨i, hi, hi0, -⟩ := hcon
      rw [hrows] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact absurd hi0 (by decide)
      · exact absurd hi0 (by decide)

end Gabbro.Core.Goal.M1
