module
public import Core.Trusted.Proofs.K3.M1.Big2.SegC19
import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Act classification of the share segment of `p_big` (addresses `77` and `78`): the
  share of the data cell and its free, and the segment dispatch.
-/
/-- Act classification at program counter `77` of `p_big`: the share. -/
theorem act_share77 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = 77)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[74]? = some (.share (.num 1) (.num 3)) := by
    rw [pBigS_share (show (3 : Nat) < 5 by omega)]
    simp only [pBigShareSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr 77 = some (.share 1 3) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc = (u.ctl 0).pc + 1 := rfl
  have hcapdata := hu.capLive1.1 (by omega)
  obtain ⟨husable, hwrite, cellq, hcellq, hkindq, hpurpq, hsizeq⟩ := hcapdata
  have hreg3 : (((u.ctl 0).atJoin (elaborateText p_big))).reg 3 = 1 := hu.regVals.2.2.1 (by omega)
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc := by omega
  refine ⟨?_, ?_⟩
  · refine inv_nextStep hu rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpcge ?_
    refine pBigPhase_intro (q := 78) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
    · refine ⟨?_, fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      intro _
      obtain ⟨husable78, hw78, cell78, hcell78b, hkind78, hpurp78, hsize78⟩ :=
        hu.capLive1.1 (by omega)
      obtain ⟨cell78u, hcell78u, hstate78, hgen78⟩ := husable78.2
      have heq78 : cell78u = cell78 := Option.some.inj (hcell78u.symm.trans hcell78b)
      subst heq78
      refine ⟨⟨?_, cell78u, hcell78b, hstate78, hgen78⟩, hw78, cell78u, hcell78b, hkind78,
        hpurp78, hsize78⟩
      show (((u.ctl 0).atJoin (elaborateText p_big))).cap 1 ∈
        upd u.ref.held (((u.ctl 0).atJoin (elaborateText p_big))).reg 3
        ((((u.ctl 0).atJoin (elaborateText p_big))).cap 1 ::
          u.ref.held (((u.ctl 0).atJoin (elaborateText p_big))).reg 3) 0
      rw [updAtOther _ _ (show (0 : Nat) ≠ (((u.ctl 0).atJoin (elaborateText p_big))).reg 3 by
        omega)]
      exact husable78.1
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
  · intro st hst
    simp only [Option.some.injEq] at hst
    subst hst
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))))))
    exact ⟨(((u.ctl 0).atJoin (elaborateText p_big))).reg 3,
      (((u.ctl 0).atJoin (elaborateText p_big))).cap 1, rfl, hreg3, husable⟩
/-- Act classification at program counter `78` of `p_big`: freeing the data cell. -/
theorem act_share78 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = 78)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[75]? = some (.free (.num 1)) := by
    rw [pBigS_share (show (4 : Nat) < 5 by omega)]
    simp only [pBigShareSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr 78 = some (.free 1) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc = (u.ctl 0).pc + 1 := rfl
  have hcellsF : ∀ b, ((Step.apply u.ref (.free 0 (((u.ctl 0).atJoin (elaborateText p_big)).cap 1) d))).cells
      b = upd u.ref.cells (((((u.ctl 0).atJoin (elaborateText p_big))).cap 1)).loc ((u.ref.cells (((((u.ctl
      0).atJoin (elaborateText p_big))).cap 1)).loc).map fun cell => { cell with state := .freed }) b := fun
      b => rfl
  have hgenstate : ∀ loc cell, ((Step.apply u.ref (.free 0 (((u.ctl 0).atJoin (elaborateText p_big)).cap 1)
      d))).cells loc = some cell →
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
  have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.free 0 (((u.ctl 0).atJoin (elaborateText
      p_big)).cap 1) d)) (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).next), upd
      u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
    refine pBigPhase_intro (q := 79) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  · exact inv_freeStep hu rfl rfl hpcge hphase
  · intro st hst
    simp only [Option.some.injEq] at hst
    subst hst
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))
    refine ⟨((u.ctl 0).atJoin (elaborateText p_big)).cap 1, d, rfl, ?_, ?_⟩
    · exact husable1
    · exact hwrite1
/-- Act classification at the share segment of `p_big`. -/
theorem act_share {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : 74 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 78)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  obtain ⟨hpc1, hpc2⟩ := hpc
  interval_cases h : (u.ctl 0).pc
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_share74 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_share75 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_share76 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_share77 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_share78 hM hu rfl h hinstr' hexec
end Gabbro.Core.Goal.M1
