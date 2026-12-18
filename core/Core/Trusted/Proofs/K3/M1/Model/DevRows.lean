module

public import Core.Trusted.Proofs.K3.M1.Model.Model
public import Core.Trusted.Proofs.K3.M1.DeclOf
public import Core.Trusted.Proofs.K3.RunsA
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The device rows of the goal (`13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p` for a
  text declaring a device or an outside party) over the texts of `M1`: no text of `L` but `p_out`
  declares a device or an outside party, so the row obligation is vacuous there; `p_out` declares
  outside party `1` (with a grant and a share to it) and selects rows `13`, `21` and `22` in its
  header.
-/

/-- A printed text whose header declares no device and no outside party declares neither: its
    device list is empty and every context is inside. -/
theorem printTextOf_noDevice_noOutside {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0)
    (hdev : ∀ d ∈ ds, ∀ dv c ps, d ≠ .device dv c ps)
    (hout : ∀ d ∈ ds, ∀ c k, d ≠ .outside c k) :
    devicesOfText (printTextOf ds ss) = [] ∧
      ∀ c, (Decl.ofText (printTextOf ds ss)).outside c = false := by
  have hpoint : ∀ (l : List DeclLine) (d : DeclLine), d ∈ l →
      (∀ dv c ps, d ≠ .device dv c ps) →
      (match d with
       | .device dv c ps => some (dv, c, (paramsOf ps).normalize)
       | _ => none) = none := by
    intro l d _ hdv
    cases d <;> first
      | rfl
      | exact absurd rfl (hdv _ _ _)
  have hfilt : ∀ l : List DeclLine, (∀ d ∈ l, ∀ dv c ps, d ≠ .device dv c ps) →
      l.filterMap (fun d => match d with
        | .device dv c ps => some (dv, c, (paramsOf ps).normalize)
        | _ => none) = [] := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons d l ih =>
      intro hl
      have hd1 := hpoint (d :: l) d List.mem_cons_self (hl d List.mem_cons_self)
      simp only [List.filterMap_cons, hd1, Option.toList_none, List.nil_append]
      exact ih (fun d' hd' => hl d' (List.mem_cons_of_mem _ hd'))
  have hpoint2 : ∀ (l : List DeclLine) (d : DeclLine), d ∈ l →
      (∀ c k, d ≠ .outside c k) → ∀ c,
      (match d with
       | .outside c' _ => c' == c
       | _ => false) = false := by
    intro l d _ houtd c
    cases d <;> first
      | rfl
      | exact absurd rfl (houtd _ _)
  have hany : ∀ l : List DeclLine, (∀ d ∈ l, ∀ c k, d ≠ .outside c k) → ∀ c,
      l.any (fun d => match d with
        | .outside c' _ => c' == c
        | _ => false) = false := by
    intro l
    induction l with
    | nil => intro _ c; rfl
    | cons d l ih =>
      intro hl c
      have hd := hl d List.mem_cons_self
      cases d <;> first
        | exact (hd _ _ rfl).elim
        | (simp only [List.any_cons, Bool.false_or];
            exact ih (fun d' hd' => hl d' (List.mem_cons_of_mem _ hd')) c)
  refine ⟨?_, fun c => ?_⟩
  · rw [devicesOfText_printTextOf hds hss hne]
    change List.foldl (fun acc x => if acc.any (fun y => y.2.1 == x.2.1) then acc else acc ++ [x]) []
      (ds.filterMap fun d => match d with
        | .device dv c ps => some (dv, c, (paramsOf ps).normalize)
        | _ => none) = []
    rw [hfilt ds hdev]
    rfl
  · rw [decl_outside_printTextOf hds hss hne]
    exact hany ds hout c

/-- Every text of `M1` except `p_out` declaring a device or an outside party selects rows `13`,
    `21` and `22`: vacuously, since no other text of `L` declares either. -/
theorem m1_deviceRows_of_ne_pOut {p : String} (hp : p ∈ L) (hpne : p ≠ p_out)
    (htrig : devicesOfText p ≠ [] ∨ (∃ c, (M1.decl p).outside c = true)) :
    13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p := by
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · rcases htrig with h1 | ⟨c, hc1⟩
    · exact absurd p0_selections.2.2.2.1 h1
    · have hout : (M1.decl p0).outside c = false := p0_declAt.1 c
      rw [hout] at hc1
      cases hc1
  · obtain ⟨hdevEq, houtEq⟩ := printTextOf_noDevice_noOutside (ds := pDetD) (ss := pDetS)
      pDet_declPrintable pDet_textOk pDet_ne
      (by intro d hd dv c ps hcon; simp only [pDetD] at hd; fin_cases hd <;> cases hcon)
      (by intro d hd c k hcon; simp only [pDetD] at hd; fin_cases hd <;> cases hcon)
    rcases htrig with h1 | ⟨c, hc1⟩
    · exact absurd hdevEq h1
    · have hc1' : (Decl.ofText (printTextOf pDetD pDetS)).outside c = true := hc1
      rw [houtEq c] at hc1'
      cases hc1'
  · obtain ⟨hdevEq, houtEq⟩ := printTextOf_noDevice_noOutside (ds := pFaultD) (ss := pFaultS)
      pFault_declPrintable pFault_textOk pFault_ne
      (by intro d hd dv c ps hcon; simp only [pFaultD] at hd; fin_cases hd <;> cases hcon)
      (by intro d hd c k hcon; simp only [pFaultD] at hd; fin_cases hd <;> cases hcon)
    rcases htrig with h1 | ⟨c, hc1⟩
    · exact absurd hdevEq h1
    · have hc1' : (Decl.ofText (printTextOf pFaultD pFaultS)).outside c = true := hc1
      rw [houtEq c] at hc1'
      cases hc1'
  · obtain ⟨hdevEq, houtEq⟩ := printTextOf_noDevice_noOutside (ds := pShareD) (ss := pShareS)
      pShare_declPrintable pShare_textOk pShare_ne
      (by intro d hd dv c ps hcon; simp only [pShareD] at hd; fin_cases hd <;> cases hcon)
      (by intro d hd c k hcon; simp only [pShareD] at hd; fin_cases hd <;> cases hcon)
    rcases htrig with h1 | ⟨c, hc1⟩
    · exact absurd hdevEq h1
    · have hc1' : (Decl.ofText (printTextOf pShareD pShareS)).outside c = true := hc1
      rw [houtEq c] at hc1'
      cases hc1'
  · obtain ⟨hdevEq, houtEq⟩ := printTextOf_noDevice_noOutside (ds := pSecretD) (ss := pSecretS)
      pSecret_declPrintable pSecret_textOk pSecret_ne
      (by intro d hd dv c ps hcon; simp only [pSecretD] at hd; fin_cases hd <;> cases hcon)
      (by intro d hd c k hcon; simp only [pSecretD] at hd; fin_cases hd <;> cases hcon)
    rcases htrig with h1 | ⟨c, hc1⟩
    · exact absurd hdevEq h1
    · have hc1' : (Decl.ofText (printTextOf pSecretD pSecretS)).outside c = true := hc1
      rw [houtEq c] at hc1'
      cases hc1'
  · obtain ⟨hdevEq, houtEq⟩ := printTextOf_noDevice_noOutside (ds := pBlindD) (ss := pBlindS)
      pBlind_declPrintable pBlind_textOk pBlind_ne
      (by intro d hd dv c ps hcon; simp only [pBlindD] at hd; fin_cases hd <;> cases hcon)
      (by intro d hd c k hcon; simp only [pBlindD] at hd; fin_cases hd <;> cases hcon)
    rcases htrig with h1 | ⟨c, hc1⟩
    · exact absurd hdevEq h1
    · have hc1' : (Decl.ofText (printTextOf pBlindD pBlindS)).outside c = true := hc1
      rw [houtEq c] at hc1'
      cases hc1'
  · obtain ⟨hdevEq, houtEq⟩ := printTextOf_noDevice_noOutside (ds := pInoutD) (ss := pInoutS)
      pInout_declPrintable pInout_textOk pInout_ne
      (by intro d hd dv c ps hcon; simp only [pInoutD] at hd; fin_cases hd <;> cases hcon)
      (by intro d hd c k hcon; simp only [pInoutD] at hd; fin_cases hd <;> cases hcon)
    rcases htrig with h1 | ⟨c, hc1⟩
    · exact absurd hdevEq h1
    · have hc1' : (Decl.ofText (printTextOf pInoutD pInoutS)).outside c = true := hc1
      rw [houtEq c] at hc1'
      cases hc1'
  · obtain ⟨hdevEq, houtEq⟩ := printTextOf_noDevice_noOutside (ds := pMemD) (ss := pMemS)
      pMem_declPrintable pMem_textOk pMem_ne
      (by intro d hd dv c ps hcon; simp only [pMemD] at hd; fin_cases hd <;> cases hcon)
      (by intro d hd c k hcon; simp only [pMemD] at hd; fin_cases hd <;> cases hcon)
    rcases htrig with h1 | ⟨c, hc1⟩
    · exact absurd hdevEq h1
    · have hc1' : (Decl.ofText (printTextOf pMemD pMemS)).outside c = true := hc1
      rw [houtEq c] at hc1'
      cases hc1'
  · obtain ⟨hdevEq, houtEq⟩ := printTextOf_noDevice_noOutside (ds := pBigD) (ss := pBigS)
      pBig_declPrintable pBig_textOk pBig_ne
      (by intro d hd dv c ps hcon; simp only [pBigD] at hd; fin_cases hd <;> cases hcon)
      (by intro d hd c k hcon; simp only [pBigD] at hd; fin_cases hd <;> cases hcon)
    rcases htrig with h1 | ⟨c, hc1⟩
    · exact absurd hdevEq h1
    · have hc1' : (Decl.ofText (printTextOf pBigD pBigS)).outside c = true := hc1
      rw [houtEq c] at hc1'
      cases hc1'
  · obtain ⟨hdevEq, houtEq⟩ := printTextOf_noDevice_noOutside (ds := pSpawnJoinD) (ss := pSpawnJoinS)
      pSpawnJoin_declPrintable pSpawnJoin_textOk pSpawnJoin_ne
      (by intro d hd dv c ps hcon; simp only [pSpawnJoinD] at hd; fin_cases hd <;> cases hcon)
      (by intro d hd c k hcon; simp only [pSpawnJoinD] at hd; fin_cases hd <;> cases hcon)
    rcases htrig with h1 | ⟨c, hc1⟩
    · exact absurd hdevEq h1
    · have hc1' : (Decl.ofText (printTextOf pSpawnJoinD pSpawnJoinS)).outside c = true := hc1
      rw [houtEq c] at hc1'
      cases hc1'
  · obtain ⟨hdevEq, houtEq⟩ := printTextOf_noDevice_noOutside (ds := pPreemptD) (ss := pPreemptS)
      pPreempt_declPrintable pPreempt_textOk pPreempt_ne
      (by intro d hd dv c ps hcon; simp only [pPreemptD] at hd; fin_cases hd <;> cases hcon)
      (by intro d hd c k hcon; simp only [pPreemptD] at hd; fin_cases hd <;> cases hcon)
    rcases htrig with h1 | ⟨c, hc1⟩
    · exact absurd hdevEq h1
    · have hc1' : (Decl.ofText (printTextOf pPreemptD pPreemptS)).outside c = true := hc1
      rw [houtEq c] at hc1'
      cases hc1'
  · obtain ⟨hdevEq, houtEq⟩ := printTextOf_noDevice_noOutside (ds := pSessAD) (ss := pSessAS)
      pSessA_declPrintable pSessA_textOk pSessA_ne
      (by intro d hd dv c ps hcon; simp only [pSessAD] at hd; fin_cases hd <;> cases hcon)
      (by intro d hd c k hcon; simp only [pSessAD] at hd; fin_cases hd <;> cases hcon)
    rcases htrig with h1 | ⟨c, hc1⟩
    · exact absurd hdevEq h1
    · have hc1' : (Decl.ofText (printTextOf pSessAD pSessAS)).outside c = true := hc1
      rw [houtEq c] at hc1'
      cases hc1'
  · obtain ⟨hdevEq, houtEq⟩ := printTextOf_noDevice_noOutside (ds := pSessBD) (ss := pSessBS)
      pSessB_declPrintable pSessB_textOk pSessB_ne
      (by intro d hd dv c ps hcon; simp only [pSessBD] at hd; fin_cases hd <;> cases hcon)
      (by intro d hd c k hcon; simp only [pSessBD] at hd; fin_cases hd <;> cases hcon)
    rcases htrig with h1 | ⟨c, hc1⟩
    · exact absurd hdevEq h1
    · have hc1' : (Decl.ofText (printTextOf pSessBD pSessBS)).outside c = true := hc1
      rw [houtEq c] at hc1'
      cases hc1'
  · obtain ⟨hdevEq, houtEq⟩ := printTextOf_noDevice_noOutside (ds := Session2.pSessCD)
      (ss := Session2.pSessCS)
      Session2.pSessC_declPrintable Session2.pSessC_textOk Session2.pSessC_ne
      (by intro d hd dv c ps hcon; simp only [Session2.pSessCD] at hd; fin_cases hd <;> cases hcon)
      (by intro d hd c k hcon; simp only [Session2.pSessCD] at hd; fin_cases hd <;> cases hcon)
    rcases htrig with h1 | ⟨c, hc1⟩
    · exact absurd hdevEq h1
    · have hc1' : (Decl.ofText (printTextOf Session2.pSessCD Session2.pSessCS)).outside c = true := hc1
      rw [houtEq c] at hc1'
      cases hc1'
  · obtain ⟨hdevEq, houtEq⟩ := printTextOf_noDevice_noOutside (ds := pEndsD) (ss := pEndsS)
      pEnds_declPrintable pEnds_textOk pEnds_ne
      (by intro d hd dv c ps hcon; simp only [pEndsD] at hd; fin_cases hd <;> cases hcon)
      (by intro d hd c k hcon; simp only [pEndsD] at hd; fin_cases hd <;> cases hcon)
    rcases htrig with h1 | ⟨c, hc1⟩
    · exact absurd hdevEq h1
    · have hc1' : (Decl.ofText (printTextOf pEndsD pEndsS)).outside c = true := hc1
      rw [houtEq c] at hc1'
      cases hc1'
  · obtain ⟨hdevEq, houtEq⟩ := printTextOf_noDevice_noOutside (ds := pTermD) (ss := pTermS)
      pTerm_declPrintable pTerm_textOk pTerm_ne
      (by intro d hd dv c ps hcon; simp only [pTermD] at hd; fin_cases hd <;> cases hcon)
      (by intro d hd c k hcon; simp only [pTermD] at hd; fin_cases hd <;> cases hcon)
    rcases htrig with h1 | ⟨c, hc1⟩
    · exact absurd hdevEq h1
    · have hc1' : (Decl.ofText (printTextOf pTermD pTermS)).outside c = true := hc1
      rw [houtEq c] at hc1'
      cases hc1'
  · obtain ⟨hdevEq, houtEq⟩ := printTextOf_noDevice_noOutside (ds := pPrivD) (ss := pPrivS)
      pPriv_declPrintable pPriv_textOk pPriv_ne
      (by intro d hd dv c ps hcon; simp only [pPrivD] at hd; fin_cases hd <;> cases hcon)
      (by intro d hd c k hcon; simp only [pPrivD] at hd; fin_cases hd <;> cases hcon)
    rcases htrig with h1 | ⟨c, hc1⟩
    · exact absurd hdevEq h1
    · have hc1' : (Decl.ofText (printTextOf pPrivD pPrivS)).outside c = true := hc1
      rw [houtEq c] at hc1'
      cases hc1'
  · obtain ⟨hdevEq, houtEq⟩ := printTextOf_noDevice_noOutside (ds := pGuessD) (ss := pGuessS)
      pGuess_declPrintable pGuess_textOk pGuess_ne
      (by intro d hd dv c ps hcon; simp only [pGuessD] at hd; fin_cases hd <;> cases hcon)
      (by intro d hd c k hcon; simp only [pGuessD] at hd; fin_cases hd <;> cases hcon)
    rcases htrig with h1 | ⟨c, hc1⟩
    · exact absurd hdevEq h1
    · have hc1' : (Decl.ofText (printTextOf pGuessD pGuessS)).outside c = true := hc1
      rw [houtEq c] at hc1'
      cases hc1'
  · exact absurd rfl hpne

/-- `p_out` declares outside party `1`, to which it grants and shares cells, and its header
    selects rows `13`, `21` and `22`. -/
theorem pOut_deviceRows :
    (devicesOfText p_out ≠ [] ∨ (∃ c, (M1.decl p_out).outside c = true)) ∧
      13 ∈ rowsOfText p_out ∧ 21 ∈ rowsOfText p_out ∧ 22 ∈ rowsOfText p_out := by
  refine ⟨Or.inr ⟨1, pOut_decl.1⟩, ?_, ?_, ?_⟩
  · rw [pOut_text.2.1]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
  · rw [pOut_text.2.1]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
  · rw [pOut_text.2.1]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr trivial))))))

/-- Every text of `M1` declaring a device or an outside party selects rows `13`, `21` and `22`. -/
theorem m1_deviceRows {p : String} (hp : p ∈ L)
    (htrig : devicesOfText p ≠ [] ∨ (∃ c, (M1.decl p).outside c = true)) :
    13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p := by
  by_cases hpne : p = p_out
  · subst hpne
    exact ⟨pOut_deviceRows.2.1, pOut_deviceRows.2.2⟩
  · exact m1_deviceRows_of_ne_pOut hp hpne htrig

end Gabbro.Core.Goal.M1
