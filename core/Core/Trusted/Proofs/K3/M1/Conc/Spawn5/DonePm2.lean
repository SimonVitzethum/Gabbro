module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn5.DonePm

@[expose] public section

namespace Gabbro.Core.Goal.M1.Spawn5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.ProbB
open Gabbro.Core.Goal

/-- `PmBInv0` is preserved by an emitting step at the `p_preempt` table. -/
theorem pmBInv0_pres_emit {C : Code} (hInstr : PmInstrTable C) {hw : Hw}
    {x : Execution} {durF : Instr → Nat} :
    ∀ {t t' : TCtl} {ins : Instr} {e : Ev} {i dm w : Nat}, t.owed = none →
      C.instr t.pc = some ins →
      Emits x hw durF 0 i (t.atJoin C.joinAt) ins e t' → PmBInv0 t →
      PmBInv0 { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ } := by
  intro t t' ins e i dm w hown hins hem ht
  obtain ⟨hregne, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, hreg2, hreg0c, howed⟩ := ht
  have htInv : PmBInv0 t := ⟨hregne, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, hreg2,
    hreg0c, Or.inl ⟨hown, by
      rcases howed with ⟨-, hpc⟩ | ⟨qd, h0, -, -⟩ | ⟨qd, h0, -, -⟩
      · exact hpc
      · rw [h0] at hown
        cases hown
      · rw [h0] at hown
        cases hown⟩⟩
  rcases howed with ⟨-, hpcNone⟩ | ⟨qd, h0, -, -⟩ | ⟨qd, h0, -, -⟩
  · rcases hInstr t.pc ins hins with ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ |
      ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩
    · rw [rins] at hem
      cases hem
    · rw [rins] at hem
      have hreg01 := pmBInv0_reg_two htInv (Or.inl hpc)
      have hpc1 : (t.atJoin C.joinAt).pc + 1 = 6 := by
        show t.pc + 1 = 6
        rw [hpc]
      cases hem with
      | send q0 ppay lb ch0 rel auth ai hA =>
        refine ⟨?_, ?_, hrel, hcap, hcapLab, hmsg, hmsgLab, pmBInv0_atJoin_ctl htInv, ?_,
          ?_, Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inl ⟨rins, Or.inl hpc1⟩)⟩)⟩
        · intro r' hr'
          show t.reg r' = 0
          exact hregne r' hr'
        · intro r'
          show t.lab r' =
            if r' = 0 ∧ (t.atJoin C.joinAt).pc + 1 = 8 then 1 <<< 64 else 0
          rw [hlab r', if_neg (fun hh => by rw [hpc] at hh; cases hh.2),
            if_neg (fun hh => by rw [hpc1] at hh; cases hh.2)]
        · intro _
          show t.reg 0 = 2
          exact hreg01.1
        · intro hh
          exact absurd hpc1 hh.2.1
    · rw [rins] at hem
      have hreg01 := pmBInv0_reg_two htInv (Or.inr (Or.inl hpc))
      have hpc1 : (t.atJoin C.joinAt).pc + 1 = 7 := by
        show t.pc + 1 = 7
        rw [hpc]
      cases hem with
      | spawn r d =>
        refine ⟨?_, ?_, hrel, hcap, hcapLab, hmsg, hmsgLab, pmBInv0_atJoin_ctl htInv, ?_,
          ?_, Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rins, hpc1⟩))⟩)⟩
        · intro r' hr'
          show t.reg r' = 0
          exact hregne r' hr'
        · intro r'
          show t.lab r' =
            if r' = 0 ∧ (t.atJoin C.joinAt).pc + 1 = 8 then 1 <<< 64 else 0
          rw [hlab r', if_neg (fun hh => by rw [hpc] at hh; cases hh.2),
            if_neg (fun hh => by rw [hpc1] at hh; cases hh.2)]
        · intro _
          show t.reg 0 = 2
          exact hreg01.1
        · intro hh
          exact absurd hpc1 hh.2.2.1
    · rw [rins] at hem
      have hreg01 := pmBInv0_reg_two htInv (Or.inr (Or.inr hpc))
      have hpc1 : (t.atJoin C.joinAt).pc + 1 = 8 := by
        show t.pc + 1 = 8
        rw [hpc]
      cases hem with
      | preempt r hne hsp hfound hlocks =>
        refine ⟨?_, ?_, ?_, hcap, hcapLab, hmsg, hmsgLab, pmBInv0_atJoin_ctl htInv, ?_, ?_,
          Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rins, hpc1⟩)))⟩)⟩
        · intro r' hr'
          show (if r' = 0 then
            (distinct (x.heldList (t.reg 0) i)).length % 2 ^ 64
            else t.reg r') = 0
          rw [if_neg hr']
          exact hregne r' hr'
        · intro r'
          show (if r' = 0 then joinLabel (1 <<< 64) (t.atJoin C.joinAt).ctlLab
            else t.lab r') =
            if r' = 0 ∧ (t.atJoin C.joinAt).pc + 1 = 8 then 1 <<< 64 else 0
          by_cases hr' : r' = 0
          · subst hr'
            rw [if_pos rfl, pmBInv0_atJoin_ctlLab htInv, if_pos ⟨rfl, hpc1⟩]
            simp only [joinLabel, Nat.or_zero]
          · rw [if_neg hr', hlab r', if_neg (fun hh => hr' hh.1),
              if_neg (fun hh => hr' hh.1)]
        · intro r'
          show (if r' = 0 then false else t.rel r') = false
          by_cases hr' : r' = 0
          · subst hr'
            rw [if_pos rfl]
          · rw [if_neg hr']
            exact hrel r'
        · show ((t.atJoin C.joinAt).pc + 1 = 5 ∨ (t.atJoin C.joinAt).pc + 1 = 6 ∨
            (t.atJoin C.joinAt).pc + 1 = 7) → _
          intro hh
          rw [hpc1] at hh
          rcases hh with h | h | h <;> cases h
        · intro hh
          exact absurd hpc1 hh.2.2.2
    · rw [rins] at hem
      cases hem
    · rw [rins] at hem
      have hpcne : t.pc ≠ 5 ∧ t.pc ≠ 6 ∧ t.pc ≠ 7 ∧ t.pc ≠ 8 := by omega
      have hreg01 := pmBInv0_reg_zero htInv hpcne
      have hpc1 : (t.atJoin C.joinAt).pc + 1 = 10 := by
        show t.pc + 1 = 10
        rw [hpc]
      cases hem with
      | send q0 ppay lb ch0 rel auth ai hA =>
        refine ⟨?_, ?_, hrel, hcap, hcapLab, hmsg, hmsgLab, pmBInv0_atJoin_ctl htInv, ?_,
          ?_, Or.inr (Or.inl ⟨_, rfl, rfl, Or.inr (Or.inl ⟨rins, Or.inr hpc1⟩)⟩)⟩
        · intro r' hr'
          show t.reg r' = 0
          exact hregne r' hr'
        · intro r'
          show t.lab r' =
            if r' = 0 ∧ (t.atJoin C.joinAt).pc + 1 = 8 then 1 <<< 64 else 0
          rw [hlab r', if_neg (fun hh => by rw [hpc] at hh; cases hh.2),
            if_neg (fun hh => by rw [hpc1] at hh; cases hh.2)]
        · show ((t.atJoin C.joinAt).pc + 1 = 5 ∨ (t.atJoin C.joinAt).pc + 1 = 6 ∨
            (t.atJoin C.joinAt).pc + 1 = 7) → _
          intro hh
          rw [hpc1] at hh
          rcases hh with h | h | h <;> cases h
        · intro _
          show t.reg 0 = 0
          exact hreg01.1
    · rw [rins] at hem
      cases hem
    · exfalso
      rw [hpc] at hpcNone
      rcases hpcNone with h | h | h | h | h | h | h <;> cases h
    · rw [rins] at hem
      cases hem
  · rw [h0] at hown
    cases hown
  · rw [h0] at hown
    cases hown

/-- `PmBInv0` is preserved by the tick of an owed instruction. -/
theorem pmBInv0_pres_tick {t : TCtl} {p : Pending} (hown : t.owed = some p)
    (htk : p.ticked = false) (ht : PmBInv0 t) :
    PmBInv0 { t with owed := some { p with ticked := true } } := by
  obtain ⟨hregne, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, hreg2, hreg0, howed⟩ := ht
  rcases howed with ⟨h0, -⟩ | ⟨qd, h0, -, hdisj⟩ | ⟨qd, h0, htk0, -⟩
  · rw [h0] at hown
    cases hown
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    exact ⟨hregne, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, hreg2, hreg0,
      Or.inr (Or.inr ⟨_, rfl, rfl, hdisj⟩)⟩
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk

/-- `PmBInv0` is preserved by the touch of an owed instruction. -/
theorem pmBInv0_pres_touch {t : TCtl} {p : Pending} (hown : t.owed = some p)
    (htk : p.ticked = true) (ht : PmBInv0 t) :
    PmBInv0 { t with owed := none } := by
  obtain ⟨hregne, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, hreg2, hreg0, howed⟩ := ht
  rcases howed with ⟨h0, -⟩ | ⟨qd, h0, htk0, -⟩ | ⟨qd, h0, -, hdisj⟩
  · rw [h0] at hown
    cases hown
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    refine ⟨hregne, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, hreg2, hreg0,
      Or.inl ⟨rfl, ?_⟩⟩
    show t.pc = 4 ∨ t.pc = 5 ∨ t.pc = 6 ∨ t.pc = 7 ∨ t.pc = 8 ∨ t.pc = 9 ∨ t.pc = 10
    rcases hdisj with ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ <;> omega

/-- `PmBInv2` is preserved by a silent step at the `p_preempt` table. -/
theorem pmBInv2_pres_silent {C : Code} (hInstr : PmInstrTable C) {hw : Hw}
    {x : Execution} {hashf : Nat → Nat → Nat} {n : Nat} :
    ∀ {t t' : TCtl} {ins : Instr} {dm w : Nat}, t.owed = none →
      C.instr t.pc = some ins → Silent x hashf 2 n (t.atJoin C.joinAt) ins t' →
      PmBInv2 t →
      PmBInv2 { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ } := by
  intro t t' ins dm w hown hins hs ht
  obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
  rcases howed with ⟨-, hpc89⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
    ⟨qd, h0, -, -, -⟩
  · have hctl' : (t.atJoin C.joinAt).ctl = [] := by
      simp only [TCtl.atJoin, hctl, List.filter_nil]
    rcases hInstr t.pc ins hins with ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ |
      ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩
    · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
    · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
    · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
    · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
    · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
    · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
    · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
    · rw [rins] at hs
      cases hs
    · rw [rins] at hs
      cases hs with
      | jump k =>
        exact ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl',
          Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rins, rfl, rfl⟩)))⟩
  · rw [h0] at hown
    cases hown
  · rw [hown] at h0
    cases h0
  · rw [hown] at h0
    cases h0
  · rw [hown] at h0
    cases h0

/-- `PmBInv2` is preserved by an emitting step at the `p_preempt` table. -/
theorem pmBInv2_pres_emit {C : Code} (hInstr : PmInstrTable C) {hw : Hw}
    {x : Execution} {durF : Instr → Nat} :
    ∀ {t t' : TCtl} {ins : Instr} {e : Ev} {i dm w : Nat}, t.owed = none →
      C.instr t.pc = some ins →
      Emits x hw durF 2 i (t.atJoin C.joinAt) ins e t' → PmBInv2 t →
      PmBInv2 { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ } := by
  intro t t' ins e i dm w hown hins hem ht
  obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
  rcases howed with ⟨-, hpc89⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
    ⟨qd, h0, -, -, -⟩
  · have hctl' : (t.atJoin C.joinAt).ctl = [] := by
      simp only [TCtl.atJoin, hctl, List.filter_nil]
    rcases hInstr t.pc ins hins with ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ |
      ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩
    · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
    · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
    · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
    · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
    · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
    · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
    · rw [hpc] at hpc89; rcases hpc89 with h | h <;> cases h
    · rw [rins] at hem
      have hpc1 : (t.atJoin C.joinAt).pc + 1 = 12 := by
        show t.pc + 1 = 12
        rw [hpc]
      cases hem with
      | send q0 p0 lb ch rel auth ai hA =>
        exact ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl',
          Or.inr (Or.inl ⟨_, rfl, rins, rfl, hpc1⟩)⟩
    · rw [rins] at hem
      cases hem
  · rw [h0] at hown
    cases hown
  · rw [hown] at h0
    cases h0
  · rw [hown] at h0
    cases h0
  · rw [hown] at h0
    cases h0

/-- `PmBInv2` is preserved by the tick of an owed instruction. -/
theorem pmBInv2_pres_tick {t : TCtl} {p : Pending} (hown : t.owed = some p)
    (htk : p.ticked = false) (ht : PmBInv2 t) :
    PmBInv2 { t with owed := some { p with ticked := true } } := by
  obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
  rcases howed with ⟨h0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
    ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩
  · rw [h0] at hown
    cases hown
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    exact ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
      Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))⟩
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    exact ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, hins, rfl, hpc⟩)))⟩
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk

/-- `PmBInv2` is preserved by the touch of an owed instruction. -/
theorem pmBInv2_pres_touch {t : TCtl} {p : Pending} (hown : t.owed = some p)
    (htk : p.ticked = true) (ht : PmBInv2 t) :
    PmBInv2 { t with owed := none } := by
  obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
  rcases howed with ⟨h0, -⟩ | ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ |
    ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, hins, -, hpc⟩
  · rw [h0] at hown
    cases hown
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    exact ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
      Or.inl ⟨rfl, Or.inr hpc⟩⟩
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    exact ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
      Or.inl ⟨rfl, Or.inl hpc⟩⟩

end Gabbro.Core.Goal.M1.Spawn5
