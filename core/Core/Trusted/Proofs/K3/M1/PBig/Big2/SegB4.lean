module
public import Core.Trusted.Proofs.K3.M1.PBig.Big2.SegB3
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
theorem act_cryptoBranch3 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 12)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[12]? = some (.branch (.num 8) (pBigBase + 14)) := by
    rw [pBigS_cryptoWrap (show (8 : Nat) < 18 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 12) =
      some (.branch 8 (pBigBase + 14)) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec with
  | branchTaken r t hregn =>
    have hpcnew : ((((u.ctl 0).atJoin (elaborateText p_big))).branched 8 (pBigBase + 14)).pc = pBigBase + 14 := rfl
    refine ⟨?_, fun st hst => by cases hst⟩
    refine inv_branch hu rfl rfl ?_ ?_
    · show (u.ctl 0).pc ≤ pBigBase + 14
      omega
    · refine pBigPhase_intro (q := pBigBase + 14) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
      · refine ⟨fun h => absurd h (by omega), fun _ => hu.capLive1.2.1 (by omega), fun h => absurd h (by omega), fun _
          => hu.capLive1.2.2.2.1 (Or.inl ⟨by omega, by omega⟩), ?_⟩
        intro _
        rcases hu.failCase.2.2.2.1 (by omega) with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact (hregn h1).elim
        · exact h2
      · refine ⟨fun _ => hu.capDistinct.1 (by omega), ?_, ?_, fun h => absurd h (by omega)⟩
        · intro _ heq
          obtain ⟨-, -, cell1, hcell1, hkind1, -, -⟩ :=
            hu.capLive1.2.1 (Or.inl ⟨by omega, by omega⟩)
          rcases hu.failCase.2.2.2.1 (by omega) with ⟨h1, -⟩ | ⟨-, hcap3live⟩
          · exact (hregn h1).elim
          · obtain ⟨-, -, cell3, hcell3, hkind3, -, -⟩ := hcap3live
            have heq2 : ((u.ctl 0).cap 1).loc = ((u.ctl 0).cap 3).loc := heq
            rw [← heq2] at hcell3
            have hceq : cell1 = cell3 := Option.some.inj (hcell1.symm.trans hcell3)
            rw [hceq] at hkind1
            exact absurd (hkind1.symm.trans hkind3) (by decide)
        · intro _ heq
          obtain ⟨-, -, cell2, hcell2, hkind2, -, -⟩ :=
            hu.capLive1.2.2.2.1 (Or.inl ⟨by omega, by omega⟩)
          rcases hu.failCase.2.2.2.1 (by omega) with ⟨h1, -⟩ | ⟨-, hcap3live⟩
          · exact (hregn h1).elim
          · obtain ⟨-, -, cell3, hcell3, hkind3, -, -⟩ := hcap3live
            have heq2 : ((u.ctl 0).cap 2).loc = ((u.ctl 0).cap 3).loc := heq
            rw [← heq2] at hcell3
            have hceq : cell2 = cell3 := Option.some.inj (hcell2.symm.trans hcell3)
            rw [hceq] at hkind2
            exact absurd (hkind2.symm.trans hkind3) (by decide)
      · refine ⟨fun h => absurd h (by omega), ?_⟩
        intro _
        have hreg8 : (((u.ctl 0).atJoin (elaborateText p_big))).reg 8 = 1 := by
          rcases hu.failCase.2.2.2.1 (by omega) with ⟨h1, -⟩ | ⟨hreg1, -⟩
          · exact absurd h1 hregn
          · exact hreg1
        exact hu.content.2 ⟨⟨by omega, by omega⟩, hreg8⟩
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
    have hfailJ : PBigFailAt (pBigBase + 13)
        ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).branched 8 ((((u.ctl
            0).atJoin (elaborateText p_big))).pc + 1)),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd h (by omega)⟩
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro _
        refine Or.inl ⟨hregn, ?_⟩
        rcases hu.failCase.2.2.2.1 (by omega) with ⟨-, hcap⟩ | ⟨hreg1, -⟩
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
        exact absurd h.1 (by intro hh; simp only [pBigBase_eq] at hh; omega)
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
    · refine pBigPhase_intro (q := pBigBase + 13) (hfail := hfailJ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun _ => hu.capLive1.2.1 (Or.inl
          ⟨by rw [hpc]; omega, by rw [hpc]; omega⟩),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun _ => hu.capLive1.2.2.2.1 (Or.inl
              ⟨by omega, by omega⟩),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact ⟨fun _ => hu.capDistinct.1 (by omega),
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

/-- Act classification at program counter `13` of `p_big`: the jump past the alloc-free
    segment on allocation failure. -/
theorem act_cryptoJump3 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 13)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[13]? = some (.jump (pBigBase + 20)) := by
    rw [pBigS_cryptoWrap (show (9 : Nat) < 18 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 13) =
      some (.jump (pBigBase + 20)) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : ({(((u.ctl 0).atJoin (elaborateText p_big))) with pc := pBigBase + 20}).pc = pBigBase + 20 := rfl
  have hfailJ : PBigFailAt (pBigBase + 20)
      ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ({(((u.ctl 0).atJoin (elaborateText p_big))) with pc := pBigBase +
          20}),
      upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
    unfold PBigFailAt
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd h (by omega)⟩
    · intro h
      exact absurd h (by omega)
    · intro h
      exact absurd h (by omega)
    · intro h
      exact absurd h (by omega)
    · intro _
      refine Or.inl ⟨?_, ?_⟩
      · exact hu.failCase.2.2.2.2.2.2.2.2.2.1 (by omega)
      · rcases hu.failCase.2.2.2.1 (by omega) with ⟨-, hcap⟩ | ⟨hreg1, -⟩
        · exact hcap
        · have hreg0 : ((((u.ctl 0).atJoin (elaborateText p_big)))).reg 8 = 0 := hu.failCase.2.2.2.2.2.2.2.2.2.1
            (by omega)
          have h01 : (0 : Nat) = 1 := hreg0.symm.trans hreg1
          exact absurd h01 (by decide)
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
    · intro h
      exact absurd h (by omega)
    · intro h
      exact absurd h (by omega)
    · intro h
      exact absurd h (by omega)
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_jumpStep0 hu rfl rfl ?_ ?_
  · show (u.ctl 0).pc ≤ pBigBase + 20
    omega
  · refine pBigPhase_intro (q := pBigBase + 20) (hfail := hfailJ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
    · exact ⟨fun h => absurd h (by omega), fun _ => hu.capLive1.2.1 (Or.inl ⟨by omega, by omega⟩),
        fun h => absurd h (by omega), fun _ => hu.capLive1.2.2.2.1 (Or.inl ⟨by omega, by omega⟩),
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


/-- Act classification at program counter `11` of `p_big`: the crypto with nonce. -/
theorem act_crypto11 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 14)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[14]? = some (.crypto (.num 1) (some (.num 2)) 3 none) := by
    rw [pBigS_cryptoWrap (show (10 : Nat) < 18 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 14) = some (.crypto 1 (some 2) 3 none) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc = (u.ctl 0).pc + 1 := rfl
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc := by omega
  have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.crypto 0 (((u.ctl 0).atJoin (elaborateText
      p_big)).cap 1) (some ((((u.ctl 0).atJoin (elaborateText p_big)).cap 2).loc)) 3 none d)) (.tick 0 d rd),
      upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).next), upd u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
    refine pBigPhase_intro (q := pBigBase + 15) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      change ((upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).next)) c').pc = pBigBase
      rw [updAtOther _ _ hc']
      exact hu.pcRange.2.2 c' hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · refine ⟨fun h => absurd h (by omega), ?_, fun h => absurd h (by omega), ?_, ?_⟩
      · intro _
        exact hu.capLive1.2.1 (Or.inl ⟨by omega, by omega⟩)
      · intro _
        exact hu.capLive1.2.2.2.1 (Or.inl ⟨by omega, by omega⟩)
      · intro _
        exact hu.capLive1.2.2.2.2 ⟨by omega, by omega⟩
    · exact ⟨fun _ => hu.capDistinct.1 (by omega), fun _ => hu.capDistinct.2.1 (by omega),
        fun _ => hu.capDistinct.2.2.1 (by omega), fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact fun _ => hu.askedCount (by omega)
    · exact fun h => absurd h (by omega)
    · intro x hx cell hcell
      rcases List.mem_cons.mp hx with rfl | hxold
      · exact Or.inr (Or.inr ⟨rfl, Or.inl (by omega)⟩)
      · rcases hu.noncesStrict x hxold cell hcell with h | h | ⟨-, hpcx⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd hpcx (by omega)
    · intro x hx cell hcell
      rcases List.mem_cons.mp hx with rfl | hxold
      · exact Or.inr (Or.inr ⟨rfl, Or.inl (by omega)⟩)
      · rcases hu.keysUsedStrict x hxold cell hcell with h | h | ⟨-, hpcx⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd hpcx (by omega)
    · intro x hx cell hcell
      rcases hu.keysOnceStrict x hx cell hcell with h | h | ⟨-, hpcx⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd hpcx (by omega)
    · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
  refine ⟨?_, ?_⟩
  · exact (inv_cryptoStep hu rfl rfl hpc hpcge hphase).1
  · intro st hst
    simp only [Option.some.injEq] at hst
    subst hst
    exact (inv_cryptoStep hu rfl rfl hpc hpcge hphase).2
/-- Act classification at program counter `12` of `p_big`: the wrap. -/
theorem act_crypto12 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 15)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[15]? = some (.wrap (.num 1) (.num 3)) := by
    rw [pBigS_cryptoWrap (show (11 : Nat) < 18 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 15) = some (.wrap 1 3) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc = (u.ctl 0).pc + 1 := rfl
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc := by omega
  have hphase : PBigPhase ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText
      p_big))).next), upd u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
    refine pBigPhase_intro (q := pBigBase + 16) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      change ((upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).next)) c').pc = pBigBase
      rw [updAtOther _ _ hc']
      exact hu.pcRange.2.2 c' hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · refine ⟨fun h => absurd h (by omega), ?_, fun h => absurd h (by omega), ?_, ?_⟩
      · intro _
        exact hu.capLive1.2.1 (Or.inl ⟨by omega, by omega⟩)
      · intro _
        exact hu.capLive1.2.2.2.1 (Or.inl ⟨by omega, by omega⟩)
      · intro _
        exact hu.capLive1.2.2.2.2 ⟨by omega, by omega⟩
    · exact ⟨fun _ => hu.capDistinct.1 (by omega), fun _ => hu.capDistinct.2.1 (by omega),
        fun _ => hu.capDistinct.2.2.1 (by omega), fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact fun _ => hu.askedCount (by omega)
    · exact fun h => absurd h (by omega)
    · intro x hx cell hcell
      rcases hu.noncesStrict x hx cell hcell with h | h | ⟨hpair, -⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hpair, Or.inr (by omega)⟩)
    · intro x hx cell hcell
      rcases hu.keysUsedStrict x hx cell hcell with h | h | ⟨hpair, -⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hpair, Or.inr (Or.inl (by omega))⟩)
    · intro x hx cell hcell
      rcases hu.keysOnceStrict x hx cell hcell with h | h | ⟨-, hpcx⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd hpcx (by omega)
    · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
  refine ⟨?_, ?_⟩
  · exact inv_wrapStep (key := ((u.ctl 0).atJoin (elaborateText p_big)).cap 1)
      (dest := ((u.ctl 0).atJoin (elaborateText p_big)).cap 3) hu rfl rfl hpcge hphase
  · intro st hst
    simp only [Option.some.injEq] at hst
    subst hst
    have hcapkey := hu.capLive1.2.1 (Or.inl ⟨by omega, by omega⟩)
    have hcapdata := hu.capLive1.2.2.2.2 ⟨by omega, by omega⟩
    obtain ⟨husablek, -, cellk, hcellk, hkindk, -, hsizek⟩ := hcapkey
    obtain ⟨husable3, hwrite3, cell3, hcell3, hkind3, -, hsize3⟩ := hcapdata
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ?_))))))))))))))))))
    refine ⟨((u.ctl 0).atJoin (elaborateText p_big)).cap 1,
      (((u.ctl 0).atJoin (elaborateText p_big)).cap 3).loc, cell3,
      ((u.ctl 0).atJoin (elaborateText p_big)).cap 3, rfl, ⟨cellk, hcellk, hkindk, hsizek⟩,
      hcell3, hkind3, hsize3, ?_, husable3, rfl, hwrite3⟩
    simp only [State.inDurable, hu.durRegion]
end Gabbro.Core.Goal.M1
