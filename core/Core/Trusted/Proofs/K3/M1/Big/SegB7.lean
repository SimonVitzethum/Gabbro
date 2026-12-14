module
public import Core.Trusted.Proofs.K3.M1.Big.SegB6
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-- Act classification at program counter `15` of `p_big`: freeing the data cell. -/
theorem act_crypto15 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = 15)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[12]? = some (.free (.num 3)) := by
    rw [pBigS_cryptoWrap (show (8 : Nat) < 9 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr 15 = some (.free 3) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc = (u.ctl 0).pc + 1 := rfl
  have hcellsF : ∀ b, ((Step.apply u.ref (.free 0 (((u.ctl 0).atJoin (elaborateText p_big)).cap 3) d))).cells
      b = upd u.ref.cells (((((u.ctl 0).atJoin (elaborateText p_big))).cap 3)).loc ((u.ref.cells (((((u.ctl
      0).atJoin (elaborateText p_big))).cap 3)).loc).map fun cell => { cell with state := .freed }) b := fun
      b => rfl
  have hgenstate : ∀ loc cell, ((Step.apply u.ref (.free 0 (((u.ctl 0).atJoin (elaborateText p_big)).cap 3)
      d))).cells loc = some cell →
      ∃ c0, u.ref.cells loc = some c0 ∧ cell.gen = c0.gen ∧
        (loc = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 3)).loc → cell.state = .freed) ∧ (loc ≠
            (((((u.ctl 0).atJoin (elaborateText p_big))).cap 3)).loc → cell = c0) := by
    intro loc cell hcell
    rw [hcellsF] at hcell
    by_cases h1 : loc = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 3)).loc
    · subst h1
      rw [updAtSelf] at hcell
      cases hcv : u.ref.cells loc with
      | none => rw [hcv] at hcell; cases hcell
      | some c0 =>
        rw [hcv] at hcell
        simp only [Option.map_some, Option.some.injEq] at hcell
        subst hcell
        exact ⟨c0, hcv, rfl, fun _ => rfl, fun hne => (hne rfl).elim⟩
    · rw [updAtOther _ _ h1] at hcell
      exact ⟨cell, hcell, rfl, fun heq => (h1 heq).elim, fun _ => rfl⟩
  have hcapdata := hu.capLive1.2.2.2.2 ⟨by omega, by omega⟩
  obtain ⟨husable3, hwrite3, cell3, hcell3, hkind3, hpurp3, hsize3⟩ := hcapdata
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc := by omega
  have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.free 0 (((u.ctl 0).atJoin (elaborateText
      p_big)).cap 3) d)) (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).next), upd
      u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
    unfold PBigPhase
    repeat' apply And.intro
    · show ∀ c, u.ref.ended c = decide (c = 0 ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc = 112)
      exact ended_convert hu.ended (by omega) (by omega)
    · show 3 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc
      omega
    · show ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ≤ 112
      omega
    · intro c' hc'
      change ((upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).next)) c').pc = 3
      rw [updAtOther _ _ hc']
      exact hu.pcRange.2.2 c' hc'
    · show ∀ c, u.ref.dom c = if c = 0 then (if ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ≤ 106
        then 0 else if ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ≤ 107 then 1 else 0) else 0
      exact dom_convert hu.dom (by omega) (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ≤ 7) := h
      exact absurd h2 (by omega)
    · intro h
      show ((((u.ctl 0).atJoin (elaborateText p_big))).next).reg 0 = 512
      exact hu.reg0.2.1 (by omega)
    · intro h
      have h2 : (107 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (24 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin
        (elaborateText p_big))).next).pc ≤ 27 ∨ 31 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧
        ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ≤ 34 ∨ 41 ≤ ((((u.ctl 0).atJoin (elaborateText
        p_big))).next).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ≤ 43 ∨ 47 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ≤
        50 ∨ 54 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).next).pc ≤ 57 ∨ 61 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl
        0).atJoin (elaborateText p_big))).next).pc ≤ 63 ∨ 67 ≤ ((((u.ctl 0).atJoin (elaborateText
        p_big))).next).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ≤ 69 ∨ 83 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ≤
        88 ∨ 96 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).next).pc ≤ 97) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (25 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin
        (elaborateText p_big))).next).pc ≤ 26 ∨ 32 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧
        ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ≤ 33 ∨ ((((u.ctl 0).atJoin (elaborateText
        p_big))).next).pc = 42 ∨ 48 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl
        0).atJoin (elaborateText p_big))).next).pc ≤ 49 ∨ 55 ≤ ((((u.ctl 0).atJoin (elaborateText
        p_big))).next).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ≤ 56 ∨ ((((u.ctl 0).atJoin
        (elaborateText p_big))).next).pc = 62 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc = 68 ∨
        84 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).next).pc ≤ 86) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).next).pc = 73 ∨ ((((u.ctl 0).atJoin
        (elaborateText p_big))).next).pc = 77) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).next).pc = 4 ∨ ((((u.ctl 0).atJoin
        (elaborateText p_big))).next).pc = 105) := h
      exact absurd h2 (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).next).pc = 18 ∨ 23 ≤ ((((u.ctl 0).atJoin
          (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ≤ 27 ∨ 30 ≤
          ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin (elaborateText
          p_big))).next).pc ≤ 34 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc = 37 ∨ 40 ≤ ((((u.ctl
          0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ≤
          43 ∨ 46 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin (elaborateText
          p_big))).next).pc ≤ 50 ∨ 53 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl
          0).atJoin (elaborateText p_big))).next).pc ≤ 57 ∨ 60 ≤ ((((u.ctl 0).atJoin (elaborateText
          p_big))).next).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ≤ 63 ∨ 66 ≤ ((((u.ctl
          0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ≤
          69 ∨ 72 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin (elaborateText
          p_big))).next).pc ≤ 73 ∨ 76 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl
          0).atJoin (elaborateText p_big))).next).pc ≤ 78 ∨ 81 ≤ ((((u.ctl 0).atJoin (elaborateText
          p_big))).next).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ≤ 87) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (9 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).next).pc ≤ 13 ∨ 94 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ≤ 97) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (82 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).next).pc ≤ 88) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (10 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).next).pc ≤ 14) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (11 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).next).pc ≤ 15) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (10 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).next).pc ≤ 13) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (11 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).next).pc ≤ 13) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (11 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).next).pc ≤ 14) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (82 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).next).pc ≤ 87) := h
        exact absurd h2 (by omega)
    · intro h
    have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).next).pc = 86) := h
    exact absurd h2 (by omega)
    · intro h
    have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).next).pc = 10 ∨ ((((u.ctl 0).atJoin (elaborateText
        p_big))).next).pc = 11) := h
    exact absurd h2 (by omega)
    · intro h
      have h2 : (103 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc) := h
      exact absurd h2 (by omega)
    · intro h
      exact hu.askedCount (by omega)
    · intro h
      have h2 : (87 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).next).pc ≤ 89) := h
      exact absurd h2 (by omega)
    · intro x hx cell hcell
      obtain ⟨c0, hc0, hgen, hfed, hne⟩ := hgenstate (x.1.1) cell hcell
      rcases hu.noncesStrict x hx c0 hc0 with h | h | ⟨hpair, -⟩
      · exact Or.inl (hgen.symm ▸ h)
      · refine Or.inr (Or.inl ?_)
        by_cases hx1 : (x.1.1) = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 3)).loc
        · intro hliv
          have hf := hfed hx1
          rw [hliv] at hf
          cases hf
        · intro hliv
          exact h (by rw [← hne hx1]; exact hliv)
      · by_cases hx1 : (x.1.1) = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 3)).loc
        · refine Or.inr (Or.inl ?_)
          intro hliv
          have hf := hfed hx1
          rw [hliv] at hf
          cases hf
        · exact absurd hpair (fun heq => hx1 (congrArg Prod.fst heq))
    · intro x hx cell hcell
      obtain ⟨c0, hc0, hgen, hfed, hne⟩ := hgenstate (x.1) cell hcell
      rcases hu.keysUsedStrict x hx c0 hc0 with h | h | ⟨hpair, -⟩
      · exact Or.inl (hgen.symm ▸ h)
      · refine Or.inr (Or.inl ?_)
        by_cases hx1 : (x.1) = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 3)).loc
        · intro hliv
          have hf := hfed hx1
          rw [hliv] at hf
          cases hf
        · intro hliv
          exact h (by rw [← hne hx1]; exact hliv)
      · by_cases hx1 : (x.1) = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 3)).loc
        · refine Or.inr (Or.inl ?_)
          intro hliv
          have hf := hfed hx1
          rw [hliv] at hf
          cases hf
        · exact absurd hpair (fun heq => hx1 (congrArg Prod.fst heq))
    · intro x hx cell hcell
      obtain ⟨c0, hc0, hgen, hfed, hne⟩ := hgenstate (x.1) cell hcell
      rcases hu.keysOnceStrict x hx c0 hc0 with h | h | ⟨hpair, -⟩
      · exact Or.inl (hgen.symm ▸ h)
      · refine Or.inr (Or.inl ?_)
        by_cases hx1 : (x.1) = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 3)).loc
        · intro hliv
          have hf := hfed hx1
          rw [hliv] at hf
          cases hf
        · intro hliv
          exact h (by rw [← hne hx1]; exact hliv)
      · by_cases hx1 : (x.1) = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 3)).loc
        · refine Or.inr (Or.inl ?_)
          intro hliv
          have hf := hfed hx1
          rw [hliv] at hf
          cases hf
        · exact absurd hpair (fun heq => hx1 (congrArg Prod.fst heq))
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ≤ 99) := h
      exact hu.ticketLocks.1 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).next).pc ≤ 99) := h
      exact hu.ticketLocks.2.1 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).next).pc = 100) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (101 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).next).pc) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).next).pc = 101) := h
      exact absurd h2 (by omega)
    · intro h
      exact hu.ticketLocks.2.2.2.2.2 (by omega)
  refine ⟨?_, fun st hst => ?_⟩
  · exact inv_freeStep hu rfl rfl hpcge hphase
  · simp only [Option.some.injEq] at hst
    subst hst
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))
    refine ⟨((u.ctl 0).atJoin (elaborateText p_big)).cap 3, d, rfl, ?_, ?_⟩
    · exact husable3
    · exact hwrite3
/-- Act classification at the cryptographic segment of `p_big`. -/
theorem act_cryptoWrap {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : 7 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 15)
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
    exact act_crypto7 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_crypto8 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_crypto9 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_crypto10 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_crypto11 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_crypto12 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_crypto13 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_crypto14 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_crypto15 hM hu rfl h hinstr' hexec
end Gabbro.Core.Goal.M1
