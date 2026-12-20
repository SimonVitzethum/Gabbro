module
public import Core.Trusted.Proofs.K3.M1.PBig.Big4a.SegC26b
import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Act classification of the mac segment of `p_big` at the keyed hash and the free
  (addresses `96` and `97`), the segment dispatch, and the fence at `98`.
-/
/-- Act classification at program counter `96` of `p_big`: the keyed hash. -/
theorem act_mac96 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 132)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[132]? = some (.mac (.num 6) (.num 1) (.num 2) 3) := by
    rw [pBigS_mac (show (5 : Nat) < 7 by omega)]
    simp only [pBigMacSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 132) = some (.mac 6 1 2 3) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hcapkey := hu.capLive1.2.1 (by omega)
  obtain ⟨husablek, hwritek, cellk, hcellk, hkindk, hpurpk, hsizek⟩ := hcapkey
  obtain ⟨cellk2, hcellk2, hstatek, hgenk⟩ := husablek.2
  have heqcellk : cellk2 = cellk := Option.some.inj (hcellk2.symm.trans hcellk)
  subst heqcellk
  have hgenk' : (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).gen = cellk2.gen := hgenk
  have hl2 : (((u.ctl 0).atJoin (elaborateText p_big))).lab 2 = 0 := (hu.labs 0 2).1
  have hcapLab1 : (((u.ctl 0).atJoin (elaborateText p_big))).capLab 1 = 0 := (hu.labs 0 1).2.1
  have hctlLab0 : (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab = 0 :=
    ctlLab_eq_zero_of_all_zero (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  have hlb : (joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 2)
      ((((u.ctl 0).atJoin (elaborateText p_big))).capLab 1))
      ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)) = 0 :=
    joinLabel_eq_zero (joinLabel_eq_zero hl2 hcapLab1) hctlLab0
  have hnotOnce : ((((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc,
      (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).gen) ∉ u.ref.keysOnce := by
    intro hmem
    have hcellk' : u.ref.cells (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc =
        some cellk2 := hcellk
    have hns := hu.keysOnceStrict _ hmem cellk2 hcellk'
    rcases hns with hlt | hne | ⟨-, hpc97⟩
    · have hlt' : (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).gen < cellk2.gen := hlt
      rw [hgenk'] at hlt'
      omega
    · exact hne hstatek
    · omega
  have hnotUsed : ((((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc,
      (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).gen) ∉ u.ref.keysUsed := by
    intro hmem
    have hcellk' : u.ref.cells (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc =
        some cellk2 := hcellk
    have hns := hu.keysUsedStrict _ hmem cellk2 hcellk'
    rcases hns with hlt | hne | ⟨-, hpc97⟩
    · have hlt' : (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).gen < cellk2.gen := hlt
      rw [hgenk'] at hlt'
      omega
    · exact hne hstatek
    · omega
  refine ⟨?_, ?_⟩
  · refine inv_setRelStep hu rfl rfl hlb rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_
      (by show (u.ctl 0).pc ≤ (u.ctl 0).pc + 1; omega) ?_
    · intro x hx
      exact hu.noncesWeak x hx
    · intro x hx
      have hx' : x ∈ ((((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc,
          (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).gen) :: u.ref.keysUsed := hx
      simp only [List.mem_cons] at hx'
      rcases hx' with rfl | hxold
      · refine ⟨cellk2, ?_, ?_⟩
        · exact hcellk
        · exact le_of_eq hgenk
      · exact hu.keysUsedWeak x hxold
    · intro x hx
      have hx' : x ∈ ((((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc,
          (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).gen) :: u.ref.keysOnce := hx
      simp only [List.mem_cons] at hx'
      rcases hx' with rfl | hxold
      · refine ⟨cellk2, ?_, ?_⟩
        · exact hcellk
        · exact le_of_eq hgenk
      · exact hu.keysOnceWeak x hxold
    · refine pBigPhase_intro (q := pBigBase + 133) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · show (u.ctl 0).pc + 1 = pBigBase + 133
        omega
      · exact ended_convert hu.ended (by omega) (by omega)
      · refine ⟨by omega, by omega, ?_⟩
        intro c' hc'
        exact pcRange_other hu hc'
      · exact dom_convert hu.dom (by omega) (by omega)
      · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
          fun h => absurd h (by omega)⟩
      · exact ⟨fun _ => hu.regVals.1 (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega)⟩
      · exact fun h => absurd h (by omega)
      · exact ⟨fun h => absurd h (by omega), fun _ => hu.capLive1.2.1 (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega)⟩
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact fun h => absurd h (by omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by omega)
      · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
      · intro x hx cell hcell
        have hx' : x ∈ ((((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc,
            (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).gen) :: u.ref.keysUsed := hx
        simp only [List.mem_cons] at hx'
        rcases hx' with rfl | hxold
        · exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩)
        · rcases hu.keysUsedStrict x hxold cell hcell with h | h | ⟨-, hwin⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact absurd hwin (by omega)
      · intro x hx cell hcell
        have hx' : x ∈ ((((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc,
            (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).gen) :: u.ref.keysOnce := hx
        simp only [List.mem_cons] at hx'
        rcases hx' with rfl | hxold
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · rcases hu.keysOnceStrict x hxold cell hcell with h | h | ⟨-, hwin⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact absurd hwin (by omega)
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
  · intro st hst
    simp only [Option.some.injEq] at hst
    subst hst
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))))))
    exact ⟨(((u.ctl 0).atJoin (elaborateText p_big))).cap 1, 3, d, cellk2, rfl, rfl, hcellk2,
      hkindk, hpurpk, hsizek, hnotOnce, hnotUsed⟩
/-- Act classification at program counter `97` of `p_big`: freeing the key cell. -/
theorem act_mac97 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 133)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[133]? = some (.free (.num 1)) := by
    rw [pBigS_mac (show (6 : Nat) < 7 by omega)]
    simp only [pBigMacSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 133) = some (.free 1) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc = (u.ctl 0).pc + 1 := rfl
  have hcellsF : ∀ b, ((Step.apply u.ref (.free 0 (((u.ctl 0).atJoin (elaborateText p_big)).cap 1) d
 (joinLabel (joinLabel (cellLabel u.ref (((u.ctl 0).atJoin (elaborateText p_big)).cap 1))
 (((u.ctl 0).atJoin (elaborateText p_big)).capLab 1)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).cells
      b = upd u.ref.cells (((((u.ctl 0).atJoin (elaborateText p_big))).cap 1)).loc ((u.ref.cells (((((u.ctl
      0).atJoin (elaborateText p_big))).cap 1)).loc).map fun cell => { cell with state := .freed }) b := fun
      b => rfl
  have hgenstate : ∀ loc cell, ((Step.apply u.ref (.free 0 (((u.ctl 0).atJoin (elaborateText p_big)).cap 1) d
 (joinLabel (joinLabel (cellLabel u.ref (((u.ctl 0).atJoin (elaborateText p_big)).cap 1))
 (((u.ctl 0).atJoin (elaborateText p_big)).capLab 1)) (((u.ctl 0).atJoin
     (elaborateText p_big))).ctlLab)))).cells loc = some cell →
      ∃ c0, u.ref.cells loc = some c0 ∧ cell.gen = c0.gen ∧
        (loc = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 1)).loc → cell.state = .freed) ∧ (loc ≠
            (((((u.ctl 0).atJoin (elaborateText p_big))).cap 1)).loc → cell = c0) := by
    intro loc cell hcell
    rw [hcellsF] at hcell
    by_cases h1 : loc = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 1)).loc
    · subst h1
      rw [updAtSelf] at hcell
      cases hcv : u.ref.cells (((((u.ctl 0).atJoin (elaborateText p_big))).cap 1)).loc with
      | none => rw [hcv] at hcell; cases hcell
      | some c0 =>
        rw [hcv] at hcell
        simp only [Option.map_some, Option.some.injEq] at hcell
        subst hcell
        exact ⟨c0, rfl, rfl, fun _ => rfl, fun hne => (hne rfl).elim⟩
    · rw [updAtOther _ _ h1] at hcell
      exact ⟨cell, hcell, rfl, fun heq => (h1 heq).elim, fun _ => rfl⟩
  have hcapdata := hu.capLive1.2.1 (by omega)
  obtain ⟨husable1, hwrite1, cell1, hcell1, hkind1, hpurp1, hsize1⟩ := hcapdata
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc := by omega
  have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.free 0 (((u.ctl 0).atJoin (elaborateText p_big)).cap 1) d
 (joinLabel (joinLabel (cellLabel u.ref (((u.ctl 0).atJoin (elaborateText p_big)).cap 1))
 (((u.ctl 0).atJoin (elaborateText p_big)).capLab 1)) (((u.ctl 0).atJoin
     (elaborateText p_big))).ctlLab))) (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin
         (elaborateText p_big))).next), upd
      u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
    refine pBigPhase_intro (q := pBigBase + 134) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      exact pcRange_other hu hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact fun _ => hu.askedCount (by omega)
    · exact fun h => absurd h (by omega)
    · intro x hx cell hcell
      obtain ⟨c0, hc0, hgen, hfed, hne⟩ := hgenstate (x.1.1) cell hcell
      rcases hu.noncesStrict x hx c0 hc0 with h | h | ⟨-, hwin⟩
      · exact Or.inl (hgen.symm ▸ h)
      · refine Or.inr (Or.inl ?_)
        by_cases hx1 : (x.1.1) = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 1)).loc
        · intro hliv
          have hf := hfed hx1
          rw [hliv] at hf
          cases hf
        · intro hliv
          exact h (by rw [← hne hx1]; exact hliv)
      · exact absurd hwin (by omega)
    · intro x hx cell hcell
      obtain ⟨c0, hc0, hgen, hfed, hne⟩ := hgenstate (x.1) cell hcell
      rcases hu.keysUsedStrict x hx c0 hc0 with h | h | ⟨hxeq, -⟩
      · exact Or.inl (hgen.symm ▸ h)
      · refine Or.inr (Or.inl ?_)
        by_cases hx1 : (x.1) = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 1)).loc
        · intro hliv
          have hf := hfed hx1
          rw [hliv] at hf
          cases hf
        · intro hliv
          exact h (by rw [← hne hx1]; exact hliv)
      · refine Or.inr (Or.inl ?_)
        intro hliv
        have hx1 : x.1 = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 1)).loc :=
          congrArg Prod.fst hxeq
        have hf := hfed hx1
        rw [hliv] at hf
        cases hf
    · intro x hx cell hcell
      obtain ⟨c0, hc0, hgen, hfed, hne⟩ := hgenstate (x.1) cell hcell
      rcases hu.keysOnceStrict x hx c0 hc0 with h | h | ⟨hxeq, -⟩
      · exact Or.inl (hgen.symm ▸ h)
      · refine Or.inr (Or.inl ?_)
        by_cases hx1 : (x.1) = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 1)).loc
        · intro hliv
          have hf := hfed hx1
          rw [hliv] at hf
          cases hf
        · intro hliv
          exact h (by rw [← hne hx1]; exact hliv)
      · refine Or.inr (Or.inl ?_)
        intro hliv
        have hx1 : x.1 = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 1)).loc :=
          congrArg Prod.fst hxeq
        have hf := hfed hx1
        rw [hliv] at hf
        cases hf
    · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
  refine ⟨?_, ?_⟩
  exact inv_freeStep hu rfl rfl hpcge (by
    obtain ⟨-, cell, hcellEq, hstateEq, hgenEq⟩ := husable1
    exact ⟨cell, hcellEq, hgenEq.symm, by rw [hstateEq]; decide⟩) hphase
  · intro st hst
    simp only [Option.some.injEq] at hst
    subst hst
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))
    refine ⟨((u.ctl 0).atJoin (elaborateText p_big)).cap 1, d, _, rfl, ?_, ?_⟩
    · exact husable1
    · exact Or.inl hwrite1
/-- Act classification at the mac segment of `p_big`. -/
theorem act_mac {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : pBigBase + 127 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 133)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  obtain ⟨hpc1, hpc2⟩ := hpc
  rw [pBigBase_eq] at hpc1 hpc2
  interval_cases h : (u.ctl 0).pc
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_mac93 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_mac94 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_macBranch hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_macJump hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_mac95 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_mac96 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_mac97 hM hu rfl h hinstr' hexec
/-- Act classification at program counter `98` of `p_big`: the fence. -/
theorem act_fence98 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 134)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[134]? = some (.fence .sc) := by
    rw [pBigS_fence (show (0 : Nat) < 1 by omega)]
    rfl
  have hi : (elaborateText p_big).instr (pBigBase + 134) = some (.fence .sc) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc = (u.ctl 0).pc + 1 := rfl
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc := by omega
  refine ⟨?_, ?_⟩
  · refine inv_nextStep hu rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpcge ?_
    refine pBigPhase_intro (q := pBigBase + 135) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      exact pcRange_other hu hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact fun _ => hu.askedCount (by omega)
    · exact fun h => absurd h (by omega)
    · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
    · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
    · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
    · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
        fun _ => Or.inl ⟨rfl, Or.inl ⟨hu.ticketLocks.1 (by omega),
          hu.ticketLocks.2.1 (by omega), hu.ticketLocks.2.2.2.2.2 (by omega)⟩⟩,
        fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
  · intro st hst
    simp only [Option.some.injEq] at hst
    subst hst
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ?_))))))))))))))))))))
    exact ⟨.sc, rfl, rfl⟩
end Gabbro.Core.Goal.M1
