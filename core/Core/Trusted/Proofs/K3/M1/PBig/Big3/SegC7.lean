module
public import Core.Trusted.Proofs.K3.M1.PBig.Big3.SegC6
public import Core.Trusted.Proofs.K3.M1.PBig.Big.AllocBasis
import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.K3.M1.PBig.Big3a.SegC7a
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Act classification of the second alloc-free segment of `p_big` (addresses `35` to
  `37`): the size constant, the allocation and the free of the data cell.
-/
theorem act_allocFree2Branch {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 49)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[49]? = some (.branch (.num 8) (pBigBase + 51)) := by
    rw [pBigS_allocFree2 (show (2 : Nat) < 5 by omega)]
    simp only [pBigAllocFreeSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 49) =
      some (.branch 8 (pBigBase + 51)) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec with
  | branchTaken r t hregn =>
    have hpcnew : ((((u.ctl 0).atJoin (elaborateText p_big))).branched 8 (pBigBase + 51)).pc = pBigBase + 51 := rfl
    refine ⟨?_, fun st hst => by cases hst⟩
    refine inv_branch hu rfl rfl ?_ ?_
    · show (u.ctl 0).pc ≤ pBigBase + 51
      omega
    · refine pBigPhase_intro (q := pBigBase + 51) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hpcnew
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
      · refine ⟨?_, fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
        intro _
        rcases hu.failCase.1 (by omega) with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact (hregn h1).elim
        · exact h2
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
          fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
  | branchNext r t hregn =>
    have hpcnew : ((((u.ctl 0).atJoin (elaborateText p_big))).branched 8 ((((u.ctl 0).atJoin (elaborateText
        p_big))).pc + 1)).pc = (u.ctl 0).pc + 1 := rfl
    have hfailJ : PBigFailAt (pBigBase + 50)
        ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).branched 8 ((((u.ctl
            0).atJoin (elaborateText p_big))).pc + 1)),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd h (by omega)⟩
      · intro _
        refine Or.inl ⟨hregn, ?_⟩
        rcases hu.failCase.1 (by omega) with ⟨-, hcap⟩ | ⟨hreg1, -⟩
        · exact hcap
        · have h01 : (0 : Nat) = 1 := hregn.symm.trans hreg1
          exact absurd h01 (by decide)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h.1 (by omega)
      · intro h
        exact absurd h (by omega)
      · intro _
        exact hregn
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
    refine ⟨?_, fun st hst => by cases hst⟩
    refine inv_branch hu rfl rfl ?_ ?_
    · exact Nat.le_succ _
    · refine pBigPhase_intro (q := pBigBase + 50) (hfail := hfailJ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
          fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩

/-- Act classification at program counter `29` of `p_big`: the jump past the alloc-free
    segment on allocation failure. -/
theorem act_allocFree2Jump {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 50)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[50]? = some (.jump (pBigBase + 52)) := by
    rw [pBigS_allocFree2 (show (3 : Nat) < 5 by omega)]
    simp only [pBigAllocFreeSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 50) =
      some (.jump (pBigBase + 52)) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : ({(((u.ctl 0).atJoin (elaborateText p_big))) with pc := pBigBase + 52}).pc = pBigBase + 52 := rfl
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_jumpStep0 hu rfl rfl ?_ ?_
  · show (u.ctl 0).pc ≤ pBigBase + 52
    omega
  · refine pBigPhase_intro (q := pBigBase + 52) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew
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
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩

/-- Act classification at program counter `37` of `p_big`: freeing the data cell. -/
theorem act_allocFree37 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 51)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[51]? = some (.free (.num 1)) := by
    rw [pBigS_allocFree2 (show (4 : Nat) < 5 by omega)]
    simp only [pBigAllocFreeSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 51) = some (.free 1) := by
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
  have hcapdata := hu.capLive1.1 (by omega)
  obtain ⟨husable1, hwrite1, cell1, hcell1, hkind1, hpurp1, hsize1⟩ := hcapdata
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc := by omega
  have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.free 0 (((u.ctl 0).atJoin (elaborateText p_big)).cap 1) d
 (joinLabel (joinLabel (cellLabel u.ref (((u.ctl 0).atJoin (elaborateText p_big)).cap 1))
 (((u.ctl 0).atJoin (elaborateText p_big)).capLab 1)) (((u.ctl 0).atJoin
     (elaborateText p_big))).ctlLab))) (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin
         (elaborateText p_big))).next), upd
      u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
    refine pBigPhase_intro (q := pBigBase + 52) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
      rcases hu.keysUsedStrict x hx c0 hc0 with h | h | ⟨-, hwin⟩
      · exact Or.inl (hgen.symm ▸ h)
      · refine Or.inr (Or.inl ?_)
        by_cases hx1 : (x.1) = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 1)).loc
        · intro hliv
          have hf := hfed hx1
          rw [hliv] at hf
          cases hf
        · intro hliv
          exact h (by rw [← hne hx1]; exact hliv)
      · exact absurd hwin (by omega)
    · intro x hx cell hcell
      obtain ⟨c0, hc0, hgen, hfed, hne⟩ := hgenstate (x.1) cell hcell
      rcases hu.keysOnceStrict x hx c0 hc0 with h | h | ⟨-, hwin⟩
      · exact Or.inl (hgen.symm ▸ h)
      · refine Or.inr (Or.inl ?_)
        by_cases hx1 : (x.1) = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 1)).loc
        · intro hliv
          have hf := hfed hx1
          rw [hliv] at hf
          cases hf
        · intro hliv
          exact h (by rw [← hne hx1]; exact hliv)
      · exact absurd hwin (by omega)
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
/-- Act classification at the second alloc-free segment of `p_big`. -/
theorem act_allocFree2 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : pBigBase + 47 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 51)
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
    exact act_allocFree35 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_allocFree36 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_allocFree2Branch hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_allocFree2Jump hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_allocFree37 hM hu rfl h hinstr' hexec
end Gabbro.Core.Goal.M1
