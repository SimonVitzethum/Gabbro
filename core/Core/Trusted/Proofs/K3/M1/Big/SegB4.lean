module
public import Core.Trusted.Proofs.K3.M1.Big.SegB3
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-- Act classification at program counter `11` of `p_big`: the crypto with nonce. -/
theorem act_crypto11 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = 11)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[8]? = some (.crypto (.num 1) (some (.num 2)) 3 none) := by
    rw [pBigS_cryptoWrap (show (4 : Nat) < 9 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr 11 = some (.crypto 1 (some 2) 3 none) := by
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
    refine pBigPhase_intro (q := 12) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      change ((upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).next)) c').pc = 3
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
        exact hu.capLive1.2.2.2.1 ⟨by omega, by omega⟩
      · intro _
        exact hu.capLive1.2.2.2.2 ⟨by omega, by omega⟩
    · exact ⟨fun _ => hu.capDistinct.1 (by omega), fun _ => hu.capDistinct.2.1 (by omega),
        fun _ => hu.capDistinct.2.2.1 (by omega), fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact fun _ => hu.askedCount (by omega)
    · exact fun h => absurd h (by omega)
    · intro x hx cell hcell
      have hx' : x ∈ ((((((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc, (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).gen), u.ref.word (((u.ctl 0).atJoin (elaborateText p_big)).cap 2).loc) :: u.ref.noncesSeen := hx
      simp only [List.mem_cons] at hx'
      rcases hx' with rfl | hxold
      · exact Or.inr (Or.inr ⟨rfl, Or.inl (by omega)⟩)
      · rcases hu.noncesStrict x hxold cell hcell with h | h | ⟨-, hpcx⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd hpcx (by omega)
    · intro x hx cell hcell
      have hx' : x ∈ (((((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc, (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).gen)) :: u.ref.keysUsed := hx
      simp only [List.mem_cons] at hx'
      rcases hx' with rfl | hxold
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
    (hpc : (u.ctl 0).pc = 12)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[9]? = some (.wrap (.num 1) (.num 3)) := by
    rw [pBigS_cryptoWrap (show (5 : Nat) < 9 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr 12 = some (.wrap 1 3) := by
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
    refine pBigPhase_intro (q := 13) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      change ((upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).next)) c').pc = 3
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
        exact hu.capLive1.2.2.2.1 ⟨by omega, by omega⟩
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
  · exact inv_wrapStep hu rfl rfl hpcge hphase
  · intro st hst
    simp only [Option.some.injEq] at hst
    subst hst
    have hcapkey := hu.capLive1.2.1 (Or.inl ⟨by omega, by omega⟩)
    have hcapdata := hu.capLive1.2.2.2.2 ⟨by omega, by omega⟩
    obtain ⟨husablek, -, cellk, hcellk, hkindk, -, hsizek⟩ := hcapkey
    obtain ⟨husable3, hwrite3, cell3, hcell3, hkind3, -, hsize3⟩ := hcapdata
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))))))))))
    refine ⟨((u.ctl 0).atJoin (elaborateText p_big)).cap 1, (((u.ctl 0).atJoin (elaborateText p_big)).cap 3).loc, cell3, ((u.ctl 0).atJoin (elaborateText p_big)).cap 3, rfl, ⟨cellk, hcellk, hkindk, hsizek⟩, hcell3, hkind3, hsize3, ?_, husable3, rfl, hwrite3⟩
    simp only [State.inDurable, hu.durRegion]
end Gabbro.Core.Goal.M1
