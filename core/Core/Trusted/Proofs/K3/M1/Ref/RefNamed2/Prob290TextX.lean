module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Prob290Text

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The expected loop text of NV:290, kind 2 (split out of Prob290Text under the
  file limit).
-/

theorem r290x_ne : r290xD.length + r290S.length ≠ 0 := by
  simp only [r290xD, r290S, List.length_cons, List.length_nil]; omega

theorem r290x_declPrintable : ∀ d ∈ r290xD, DeclPrintable d := by
  intro d hd
  simp only [r290xD, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> first | exact True.intro | exact List.cons_ne_nil _ _

theorem r290x_decls : DeclsWellFormed r290x := by
  refine declsWellFormed_printTextOf r290x_declPrintable r290_textOk r290x_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r290_h54 <;>
    ((repeat intro) <;> simp_all only [r290xD, r290S, List.mem_cons, List.not_mem_nil, or_false,
      false_or, reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq, DeclLine.deviceBase.injEq,
      DeclLine.random.injEq, DeclLine.row.injEq, List.sum_cons, List.sum_nil,
      DeclLine.entry.injEq, DeclLine.share.injEq, DeclLine.faults.injEq, DeclLine.expected.injEq,
      List.length_cons, List.length_nil, exists_false, false_and, and_false, not_false_eq_true,
      List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some,
      List.append_nil, List.nodup_cons, List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> (try rcases ‹_ ∧ _› with ⟨rfl, rfl⟩) <;> (try repeat' rcases ‹_ ∨ _› with rfl | rfl) <;> (first | refine ⟨?_, ?_, ?_, ?_⟩ | refine ⟨?_, ?_, ?_⟩ | refine ⟨?_, ?_⟩ | skip) <;> (first | rfl | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) | exact Nat.le_of_ble_eq_true rfl | (intro h; exact absurd h (by decide)) | (intro h h2; exact absurd h2 (by decide)) | (intro h h2; exact absurd h (by decide)) | (intro h; rcases h with h | h <;> exact absurd h (by decide)) | (intro h; simp only [Nat.reduceMod, reduceCtorEq] at h) | (intro h; omega))) <;>
    (try simp only [List.filterMap_nil, List.nodup_nil, List.foldl_nil]) <;>
    (try refine ⟨by first | exact Nat.le_of_ble_eq_true rfl, fun w hw => by rcases hw with rfl | rfl <;> (first | exact Nat.le_of_ble_eq_true rfl)⟩) <;>
    (try (simp only [Prod.mk.injEq, reduceCtorEq, and_false, not_false_eq_true]))

theorem r290x_wellFormed : WellFormedText r290x := by
  refine wellFormedText_printTextOf r290x_declPrintable r290_textOk r290x_ne r290x_decls rfl ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r290S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;>
        simp only [Stmt.const.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩
      · simp only [Stmt.jump.injEq] at h
        subst h
        exact ⟨by simp only [r290xD, List.length_cons, List.length_nil]; omega,
          by simp only [r290xD, r290S, List.length_cons, List.length_nil]; omega⟩
      · simp only [Stmt.branch.injEq, reduceCtorEq, or_false] at h
  · intro c l hl
    simp only [r290xD, List.mem_cons, List.not_mem_nil, or_false, DeclLine.entry.injEq,
      reduceCtorEq, false_and] at hl

theorem r290x_devices : devicesOfText r290x = [] := by
  show devicesOfText (printTextOf r290xD r290S) = []
  rw [devicesOfText_printTextOf r290x_declPrintable r290_textOk r290x_ne]
  simp only [r290xD, List.filterMap_cons, List.filterMap_nil, List.append_nil,
    List.foldl_nil]

theorem r290x_code {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ pc, (M.code r290x).instr pc =
      if pc = 4 then some (.const 0 7)
      else if pc = 5 then some (.jump 4) else none := by
  intro pc
  have hcode : (M.code r290x) = elaborateText (printTextOf r290xD r290S) :=
    code_eq_elaborate hE r290x_devices
  rw [hcode]
  by_cases h1 : pc = 4
  · subst h1
    have h := elaborateText_printTextOf_instr (ds := r290xD)
      r290_textOk r290x_ne (i := 0) (s := .const (.num 0) 7) (by rfl)
    simp only [r290xD, List.length_cons, List.length_nil, ↓reduceIte] at h ⊢
    exact h
  · by_cases h2 : pc = 5
    · subst h2
      have h := elaborateText_printTextOf_instr (ds := r290xD)
        r290_textOk r290x_ne (i := 1) (s := .jump 4) (by rfl)
      simp only [r290xD, List.length_cons, List.length_nil, h1, ↓reduceIte] at h ⊢
      exact h
    · by_cases hlt : pc < 4
      · have hhead := elaborateText_printTextOf_instr_header (ds := r290xD)
          r290_textOk r290x_ne (j := pc) (by simp only [r290xD, List.length_cons, List.length_nil]; omega)
        simp only [h1, h2, ↓reduceIte]
        exact hhead
      · have hnone := elaborateText_instr_none_ge (ds := r290xD)
          r290_textOk r290x_ne (pc := pc) (by
            show 6 ≤ pc; omega)
        simp only [h1, h2, ↓reduceIte]
        exact hnone

theorem r290x_code_cases {M : CodeModel} (hE : M.elaborate = elaborateText)
    {pc : Nat} {i : Instr} (hi : (M.code r290x).instr pc = some i) :
    (pc = 4 ∧ i = .const 0 7) ∨ (pc = 5 ∧ i = .jump 4) := by
  rw [r290x_code hE] at hi
  by_cases h1 : pc = 4
  · subst h1
    simp only [↓reduceIte, Option.some.injEq] at hi
    exact Or.inl ⟨rfl, hi.symm⟩
  · by_cases h2 : pc = 5
    · subst h2
      simp only [h1, ↓reduceIte, Option.some.injEq] at hi
      exact Or.inr ⟨rfl, hi.symm⟩
    · simp only [h1, h2, ↓reduceIte] at hi
      cases hi

theorem r290x_faults_none {M : CodeModel} : (M.decl r290x).faults = none := by
  show (Decl.ofText (printTextOf r290xD r290S)).faults = none
  rw [decl_faults_printTextOf r290x_declPrintable r290_textOk r290x_ne]
  simp only [r290xD, List.foldl_cons, List.foldl_nil]

theorem r290x_outside {M : CodeModel} : ∀ c, (M.decl r290x).outside c = false := by
  intro c
  show (Decl.ofText (printTextOf r290xD r290S)).outside c = false
  rw [decl_outside_printTextOf r290x_declPrintable r290_textOk r290x_ne]
  rfl

theorem r290x_os {M : CodeModel} : osOfText r290x = 0 := by
  show osOfText (printTextOf r290xD r290S) = 0
  rw [osOfText_printTextOf r290x_declPrintable r290_textOk r290x_ne]
  simp only [r290xD, List.foldl_cons, List.foldl_nil]

theorem r290x_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf r290x = [7, 3] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code r290x).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code r290x).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code r290x).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code r290x).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code r290x).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := r290x_code_cases hE hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code r290x).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := r290x_code_cases hE hpc <;> cases hcontra
  have hblindgetd : ((S.osCatalogue (osOfText r290x)).map
      fun c => c.io.blind).getD false = false := by
    rw [r290x_os (M := M)]
    rfl
  have hblind : ¬ ((S.osCatalogue (osOfText r290x)).map
      fun c => c.io.blind).getD false = true := by
    rw [hblindgetd]
    exact Bool.false_ne_true
  have hrowsText : rowsOfText r290x = [7, 3] := by
    show rowsOfText (printTextOf r290xD r290S) = [7, 3]
    rw [rowsOfText_printTextOf r290x_declPrintable r290_textOk r290x_ne]
    simp only [r290xD, List.filterMap_cons, List.filterMap_nil, List.append_nil,
      List.foldl_nil]
  simp only [CodeModel.rowsOf, hrowsText, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos (r290x_faults_none (M := M)), List.append_nil, List.cons_append, List.nil_append]

theorem r290x_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code r290x).entry 0 = 4 := by
  have hcode : (M.code r290x) = elaborateText (printTextOf r290xD r290S) :=
    code_eq_elaborate hE r290x_devices
  rw [hcode]
  have h := entry_printTextOf_default (ds := r290xD)
    r290x_declPrintable r290_textOk r290x_ne 0 (by rfl)
  simpa only [r290xD, List.length_cons, List.length_nil] using h

/-- Every context of `r290x` starts in domain `0`. -/
theorem r290x_domains {M : CodeModel} : ∀ c, M.initDom r290x c = 0 := by
  intro c
  show domainsOfText (printTextOf r290xD r290S) c = 0
  rw [domainsOfText_printTextOf r290x_declPrintable r290_textOk r290x_ne]
  simp only [r290xD, List.foldl_cons, List.foldl_nil]

/-- `r290x` declares no durable region. -/
theorem r290x_durable_none : durableOfText r290x = none := by
  show durableOfText (printTextOf r290xD r290S) = none
  rw [durableOfText_printTextOf r290x_declPrintable r290_textOk r290x_ne]
  simp only [r290xD, List.foldl_cons, List.foldl_nil]

/-- No context is a device in `r290x`. -/
theorem r290x_device {M : CodeModel} : ∀ c, (M.decl r290x).device c = false := by
  intro c
  show (Decl.ofText (printTextOf r290xD r290S)).device c = false
  rw [decl_device_printTextOf r290x_declPrintable r290_textOk r290x_ne]
  rfl

end Gabbro.Core.Goal.M1.RefNamed
