module

public import Core.Trusted.Proofs.K3.M1.ProbA.EndsSegMain
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The probabilistic guarantee of `p_ends`: its declarations and selected
  rows, the phase bound on the ending probability, and the bound itself.
-/

/-- The remaining declarations of `p_ends`: no termination, expectation,
    privacy or guessing bound, no faults declaration, not deterministic. -/
theorem ends_decl_rest : (∀ c, (Decl.ofText p_ends).terminates c = false) ∧
    (∀ c, (Decl.ofText p_ends).expected c = none) ∧
    (∀ q, (Decl.ofText p_ends).privacy q = none) ∧
    (∀ q, (Decl.ofText p_ends).guess q = none) ∧
    (Decl.ofText p_ends).faults = none ∧ (Decl.ofText p_ends).deterministic = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    simp only [p_ends, decl_terminates_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
    simp only [pEndsD]
    rfl
  · intro c
    simp only [p_ends, decl_expected_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
    simp only [pEndsD]
    rfl
  · intro q
    simp only [p_ends, decl_privacy_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
    simp only [pEndsD]
    rfl
  · intro q
    simp only [p_ends, decl_guess_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
    simp only [pEndsD]
    rfl
  · simp only [p_ends, decl_faults_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
    simp only [pEndsD]
    rfl
  · simp only [p_ends, decl_deterministic_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
    simp only [pEndsD]
    rfl

/-- Every instruction of `p_ends`. -/
theorem ends_instr_cases : ∀ pc i, (elaborateText p_ends).instr pc = some i →
    (pc = 2 ∧ i = .ask 0) ∨ (pc = 3 ∧ i = .take 1 0) ∨
    (pc = 4 ∧ i = .msgPayload 2 1) ∨ (pc = 5 ∧ i = .branch 2 7) ∨
    (pc = 6 ∧ i = .stop) ∨ (pc = 7 ∧ i = .take 1 0) ∨
    (pc = 8 ∧ i = .send 0 0 0 0 false none) ∨ (pc = 9 ∧ i = .jump 7) := by
  intro pc i hi
  rw [ends_instr_elab] at hi
  by_cases hlt : pc < 10
  · interval_cases pc <;>
      norm_num at hi <;>
      first
        | exact Or.inl ⟨rfl, hi⟩
        | exact Or.inl ⟨rfl, hi.symm⟩
        | exact Or.inr (Or.inl ⟨rfl, hi⟩)
        | exact Or.inr (Or.inl ⟨rfl, hi.symm⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, hi⟩))
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi⟩))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi⟩)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi⟩))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hi⟩))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hi.symm⟩))))))
        | cases hi
  · have n2 : ¬ pc = 2 := by omega
    have n3 : ¬ pc = 3 := by omega
    have n4 : ¬ pc = 4 := by omega
    have n5 : ¬ pc = 5 := by omega
    have n6 : ¬ pc = 6 := by omega
    have n7 : ¬ pc = 7 := by omega
    have n8 : ¬ pc = 8 := by omega
    have n9 : ¬ pc = 9 := by omega
    rw [if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_neg n6, if_neg n7, if_neg n8, if_neg n9] at hi
    cases hi

/-- The rows `p_ends` selects: the forced rows `7` and `3` only. -/
theorem ends_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_ends = [7, 3] := by
  have hcode : M.code p_ends = elaborateText p_ends := ends_code_eq hE
  have hmac : ¬ ((∃ pc r k d pu, (M.code p_ends).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p_ends).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p_ends).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p_ends).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p_ends).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (rw [hcode] at hpc;
        obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
          ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) := ends_instr_cases pc _ hpc <;>
          cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code p_ends).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    rw [hcode] at hpc
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
      ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) := ends_instr_cases pc _ hpc <;>
      cases hcontra
  have hblind : ¬ ((S.osCatalogue (osOfText p_ends)).map fun c => c.io.blind).getD false =
      true := by
    have h0 : (S.osCatalogue (osOfText p_ends)).map (fun c => c.io.blind) = some false := by
      rw [pEnds_text.2.2.1]
      rfl
    rw [h0]
    exact Bool.false_ne_true
  have hf' : (M.decl p_ends).faults = none := ends_decl_rest.2.2.2.2.1
  simp only [CodeModel.rowsOf, pEnds_text.2.1, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf', List.append_nil, List.cons_append, List.nil_append]

/-- Hardware satisfying the rows of `p_ends` has neither fault kind. -/
theorem ends_rowsHold_faultfree {M : CodeModel} {h : Hw} (hE : M.elaborate = elaborateText)
    (hr : M.rowsHold p_ends h) : h.faults = false ∧ h.cpuFaults = false := by
  have h7 : (catalogue 7).holds h := hr.1 7 (by
    rw [ends_rowsOf hE]
    exact List.mem_cons_self)
  have h3 : (catalogue 3).holds h := hr.1 3 (by
    rw [ends_rowsOf hE]
    exact List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨h3, h7⟩

/-- The phase bound for `p_ends`: `1/2` before the draw is taken, `0` on the
    short path, `1` in the long loop. -/
def endsB (u : CSys) : ℚ :=
  if u.ref.ended 0 then 0
  else if (u.ctl 0).pc = 2 then 1 / 2
  else if (u.ctl 0).pc = 3 then
    (match newestReceived u.ref 0 0 with
      | none => 1 / 2
      | some m => if m.payload = 0 then 0 else 1)
  else if (u.ctl 0).pc = 4 then
    (if ((u.ctl 0).msg 1).elim 0 Msg.payload = 0 then 0 else 1)
  else if (u.ctl 0).pc = 5 then (if (u.ctl 0).reg 2 = 0 then 0 else 1)
  else if (u.ctl 0).pc = 6 then 0
  else 1

open Classical in
/-- The phase bound is nonnegative. -/
theorem endsB_nonneg {u : CSys} : 0 ≤ endsB u := by
  unfold endsB
  repeat' split <;> first | exact le_rfl | norm_num

/-- The phase bound is at most one. -/
theorem endsB_le_one {u : CSys} : endsB u ≤ 1 := by
  unfold endsB
  repeat' split <;> first | exact le_rfl | norm_num

open Classical in
/-- The ending indicator of a segment is at most its phase bound. -/
theorem endsB_ind_le {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u0 : CSys} {h : List Choice} (hseg : EndsSegInv u0 h) :
    (if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw u0 0 100 (beforeHw h)
      then (1 : ℚ) else 0) ≤ endsB (lastState u0 (beforeHw h)) := by
  obtain ⟨hinv, hpc2acts, hpc3acts, hpc4acts, hpc5acts, hpc6actsF, hpc6actsT, hpc2new,
    hendMem, hnoPre, -, -⟩ := hseg
  by_cases hW : StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw u0 0 100
      (beforeHw h)
  · rw [if_pos hW]
    have hnotended : (lastState u0 (beforeHw h)).ref.ended 0 = false := by
      by_contra hcon
      have hendT : (lastState u0 (beforeHw h)).ref.ended 0 = true := by
        cases hb : (lastState u0 (beforeHw h)).ref.ended 0 with
        | false => exact absurd hb hcon
        | true => rfl
      obtain ⟨ch', hmem, vv, d, cell, w, rd, hform⟩ := hendMem hendT
      exact hW.2 ch' hmem vv d cell w rd hform
    have hprog : ProgressEnabled (elaborateText p_ends) (Decl.ofText p_ends) hw
        (lastState u0 (beforeHw h)) 0 :=
      ends_progressEnabled hf hc _ _ hinv hnotended le_rfl
    rcases hW.1 with hacts | ⟨ch', hmem, c0, vv, d, cell, w, rd, hform⟩ | hnoProg
    · -- at least `100` acting steps: the long loop
      have hpcases : ((lastState u0 (beforeHw h)).ctl 0).pc = 7 ∨
          ((lastState u0 (beforeHw h)).ctl 0).pc = 8 ∨
          ((lastState u0 (beforeHw h)).ctl 0).pc = 9 := by
        obtain ⟨-, -, -, -, -, hphase⟩ := hinv
        rcases hphase with ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
          ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, hendseg, -⟩ | ⟨hpc, -, -, -, -⟩ |
          ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, hendseg, -⟩
        · have hb := hpc2acts hpc
          omega
        · have hb := hpc3acts hpc
          omega
        · have hb := hpc4acts hpc
          omega
        · have hb := hpc5acts hpc
          omega
        · have hb := hpc6actsF ⟨hpc, hendseg⟩
          omega
        · exact Or.inl hpc
        · exact Or.inr (Or.inl hpc)
        · exact Or.inr (Or.inr hpc)
        · exact absurd hendseg (fun hcon => by rw [hcon] at hnotended; cases hnotended)
      have hBeq : endsB (lastState u0 (beforeHw h)) = 1 := by
        simp only [endsB, hnotended, Bool.false_eq_true, ↓reduceIte]
        rcases hpcases with hpc | hpc | hpc <;>
          simp only [hpc, ↓reduceIte,
            show ¬((7 : Nat) = 2) by omega, show ¬((7 : Nat) = 3) by omega,
            show ¬((7 : Nat) = 4) by omega, show ¬((7 : Nat) = 5) by omega,
            show ¬((7 : Nat) = 6) by omega,
            show ¬((8 : Nat) = 2) by omega, show ¬((8 : Nat) = 3) by omega,
            show ¬((8 : Nat) = 4) by omega, show ¬((8 : Nat) = 5) by omega,
            show ¬((8 : Nat) = 6) by omega,
            show ¬((9 : Nat) = 2) by omega, show ¬((9 : Nat) = 3) by omega,
            show ¬((9 : Nat) = 4) by omega, show ¬((9 : Nat) = 5) by omega,
            show ¬((9 : Nat) = 6) by omega]
      rw [hBeq]
    · exact absurd hform (hnoPre ch' hmem c0 0 vv d cell w rd)
    · exact absurd hprog hnoProg
  · rw [if_neg hW]
    exact endsB_nonneg


open Classical in
/-- The bound along a history: after a hardware choice it is the indicator of
    not having ended in the segment, before it the phase bound. -/
def endsBh (hw : Hw) (u0 : CSys) (h : List Choice) : ℚ :=
  if ∃ ch ∈ h, ch.byHardware then
    (if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw u0 0 100 (beforeHw h)
      then 1 else 0)
  else endsB (lastState u0 (beforeHw h))


open Classical in
/-- The probabilistic guarantees of `p_ends`. -/
theorem k3m1_ends_probGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_ends h) (ℓ : Nat) :
    ProbGuarantees (M.code p_ends) (M.decl p_ends) h (M.init p_ends) ℓ := by
  obtain ⟨hf, hc⟩ := ends_rowsHold_faultfree hE hrows
  have hcode : M.code p_ends = elaborateText p_ends := ends_code_eq hE
  have hdecl : M.decl p_ends = Decl.ofText p_ends := rfl
  rw [hcode, hdecl]
  refine ⟨?_, fun A hValid hOnce => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro q ws hq hne
    rw [ends_decl_random_cases] at hq
    by_cases hq0 : q = 0
    · rw [if_pos hq0] at hq
      subst hq
      exact Nat.succ_pos _
    · rw [if_neg hq0] at hq
      exact absurd hq.symm hne
  · intro c n p r hmem k
    obtain ⟨rfl, rfl, rfl, rfl⟩ : c = 0 ∧ n = 100 ∧ p = 1 ∧ r = 2 := by
      have hends := pEnds_decl.1
      rw [hends] at hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      exact hmem
    have hBhInit : endsBh h (M.init p_ends) [] = 1 / 2 := by
      have hinv0 := invEnds_init hE
      have hpc0 : ((M.init p_ends).ctl 0).pc = 2 := by
        have h1 : (M.init p_ends).ctl 0 = Ctl.init (elaborateText p_ends) 0 := by
          simp only [CodeModel.init, ends_code_eq hE, codeInit]
        rw [h1]
        show (Ctl.init (elaborateText p_ends) 0).pc = 2
        simp only [Ctl.init, ends_entry_elab]
      have hend0 : (M.init p_ends).ref.ended 0 = false := by
        obtain ⟨-, -, -, -, -, hphase0⟩ := hinv0
        rcases hphase0 with ⟨-, -, -, hend0, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
          ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
          ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, hend0, -⟩
        · exact hend0
        · exact absurd (hpc0.symm.trans hpc) (by omega)
        · exact absurd (hpc0.symm.trans hpc) (by omega)
        · exact absurd (hpc0.symm.trans hpc) (by omega)
        · exact absurd (hpc0.symm.trans hpc) (by omega)
        · exact absurd (hpc0.symm.trans hpc) (by omega)
        · exact absurd (hpc0.symm.trans hpc) (by omega)
        · exact absurd (hpc0.symm.trans hpc) (by omega)
        · exact absurd (hpc0.symm.trans hpc) (by omega)
      change endsBh h (M.init p_ends) [] = 1 / 2
      simp only [endsBh, List.not_mem_nil, exists_false, ↓reduceIte, beforeHw, List.takeWhile_nil,
        lastState, List.getLast?_nil, Option.map_none, Option.getD_none, endsB, hend0, hpc0,
        Bool.false_eq_true]
    have hle := ends_expOf_le hE hf hc hValid hOnce k [] ReachedG.nil
    have h12 : (1 : ℚ) - (1 : ℚ) / 2 = 1 / 2 := by norm_num
    rw [h12]
    exact le_trans hle (le_of_eq hBhInit)
  · intro c ht
    have h1 := ends_decl_rest.1 c
    rw [h1] at ht
    cases ht
  · intro c b hb
    have h1 := ends_decl_rest.2.1 c
    rw [h1] at hb
    cases hb
  · intro q p r A' hpriv
    have h1 := ends_decl_rest.2.2.1 q
    rw [h1] at hpriv
    cases hpriv
  · intro q p r b hguess
    have h1 := ends_decl_rest.2.2.2.1 q
    rw [h1] at hguess
    cases hguess

end Gabbro.Core.Goal.M1
