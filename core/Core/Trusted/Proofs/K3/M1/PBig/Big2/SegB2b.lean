module
public import Core.Trusted.Proofs.K3.M1.PBig.Big2.SegB2
public import Core.Trusted.Proofs.K3.M1.PBig.Big.SegHelp4
public import Core.Trusted.Proofs.K3.M1.PBig.Big.SegHelp6
public import Core.Trusted.Proofs.K3.M1.PBig.Big2.SegB2ba
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
theorem act_cryptoBranch2 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 9)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[9]? = some (.branch (.num 8) (pBigBase + 11)) := by
    rw [pBigS_cryptoWrap (show (5 : Nat) < 18 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 9) =
      some (.branch 8 (pBigBase + 11)) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec with
  | branchTaken r t hregn =>
    have hpcnew : ((((u.ctl 0).atJoin (elaborateText p_big))).branched 8 (pBigBase + 11)).pc = pBigBase + 11 := rfl
    have hfailT : PBigFailAt (pBigBase + 11)
        ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).branched 8 (pBigBase
            + 11)),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd h (by omega)⟩
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro _
        rcases hu.failCase.2.2.1 (by omega) with ⟨h1, -⟩ | ⟨hreg1, hcap2⟩
        · exact (hregn h1).elim
        · exact Or.inr ⟨hreg1, hcap2⟩
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h.1 (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
    refine ⟨?_, fun st hst => by cases hst⟩
    refine inv_branch hu rfl rfl ?_ ?_
    · show (u.ctl 0).pc ≤ pBigBase + 11
      omega
    · refine pBigPhase_intro (q := pBigBase + 11) (hfail := hfailT) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
      · refine ⟨fun h => absurd h (by omega),
          fun _ => hu.capLive1.2.1 (Or.inl ⟨by rw [hpc]; omega, by rw [hpc]; omega⟩),
          fun h => absurd h (by omega), ?_, fun h => absurd h (by omega)⟩
        intro _
        rcases hu.failCase.2.2.1 (by rw [hpc]; exact Or.inl rfl) with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact (hregn h1).elim
        · exact h2
      · refine ⟨?_, fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega)⟩
        intro _
        rcases hu.failCase.2.2.1 (by rw [hpc]; exact Or.inl rfl) with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact (hregn h1).elim
        · obtain ⟨-, -, cell1, hcell1, hkind1, -, -⟩ :=
            hu.capLive1.2.1 (Or.inl ⟨by rw [hpc]; omega, by rw [hpc]; omega⟩)
          obtain ⟨-, -, cell2, hcell2, hkind2, -, -⟩ := h2
          intro heq
          have heq2 : ((u.ctl 0).cap 1).loc = ((u.ctl 0).cap 2).loc := heq
          rw [← heq2] at hcell2
          have hceq : cell1 = cell2 := Option.some.inj (hcell1.symm.trans hcell2)
          rw [hceq] at hkind1
          exact absurd (hkind1.symm.trans hkind2) (by decide)
      · refine ⟨fun h => absurd h (by omega), ?_⟩
        intro _
        have hreg8 : (((u.ctl 0).atJoin (elaborateText p_big))).reg 8 = 1 := by
          rcases hu.failCase.2.2.2.2.2.2.2.2.1 (by omega) with h | h
          · exact absurd h hregn
          · exact h
        exact hu.content.2 ⟨⟨by rw [hpc], by rw [hpc]; exact Nat.add_le_add_left (by decide) _⟩, hreg8⟩
      · exact fun h => absurd h (by omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by omega)
      · intro x hx cell hcell
        rcases hu.noncesStrict x hx cell hcell with h | h | ⟨-, hwin⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd hwin (by omega)
      · intro x hx cell hcell
        rcases hu.keysUsedStrict x hx cell hcell with h | h | ⟨-, hwin⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd hwin (by omega)
      · intro x hx cell hcell
        rcases hu.keysOnceStrict x hx cell hcell with h | h | ⟨-, hwin⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd hwin (by omega)
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
  | branchNext r t hregn =>
    have hpcnew : ((((u.ctl 0).atJoin (elaborateText p_big))).branched 8 ((((u.ctl 0).atJoin (elaborateText
        p_big))).pc + 1)).pc = (u.ctl 0).pc + 1 := rfl
    have hpcA : (((u.ctl 0).atJoin (elaborateText p_big))).pc = (u.ctl 0).pc := rfl
    have hfailJ : PBigFailAt (pBigBase + 10)
        ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).branched 8 ((((u.ctl
            0).atJoin (elaborateText p_big))).pc + 1)),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd h (by omega)⟩
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro _
        refine Or.inl ⟨hregn, ?_⟩
        rcases hu.failCase.2.2.1 (by rw [hpc]; exact Or.inl rfl) with ⟨-, hcap⟩ | ⟨hreg1, -⟩
        · exact hcap
        · have h01 : (0 : Nat) = 1 := hregn.symm.trans hreg1
          exact absurd h01 (by decide)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h.1 (by omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro _
        exact hregn
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
    refine ⟨?_, fun st hst => by cases hst⟩
    refine inv_branch hu rfl rfl ?_ ?_
    · exact Nat.le_succ _
    · refine pBigPhase_intro (q := pBigBase + 10) (hfail := hfailJ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hpcnew.trans (by omega)
      · exact ended_convert hu.ended (by omega) (by omega)
      · refine ⟨by omega, by omega, ?_⟩
        intro c' hc'
        exact pcRange_other hu hc'
      · exact dom_convert hu.dom (by omega) (by omega)
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun _ => hu.reg0.2.1 (by omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun _ => hu.capLive1.2.1 (Or.inl ⟨by rw [hpc]; omega, by rw [hpc]; omega⟩),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun h => absurd
          (hregn.symm.trans h.2) (by decide)⟩
      · exact fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
      · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
      · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩

end Gabbro.Core.Goal.M1
