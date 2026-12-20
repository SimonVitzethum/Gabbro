module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivHist2A

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-- History facts after a waiting step at `p_priv`: ask component 0. -/
theorem priv_hist_facts_step_none_ask0 {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) {h0 : List Choice} {d : Nat}
    (hinv : InvPriv (lastState (M.init p_priv) h0))
    (hpcEnd : (((lastState (M.init p_priv) h0).ctl 0).pc = pPrivD.length + actsCount 0 h0 ∧
        (lastState (M.init p_priv) h0).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) h0).ctl 0).pc = pPrivD.length + 25 ∧ (lastState (M.init p_priv) h0).ref.ended 0 = true ∧ actsCount 0 h0 = 26))
    (hnewest : ∀ q, newestReceived (lastState (M.init p_priv) h0).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q h0 = 0)
    (hform : ∀ ch ∈ h0, (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m, r ≠ some (.recv c2 m)) ∧
      (∀ c2 m, ch.1 = some (.env (.recv c2 m)) → c2 = 0))
    (hask0 : pPrivD.length + 4 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 0 h0)
    (hask1 : pPrivD.length + 7 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 1 h0)
    (hask2 : pPrivD.length + 10 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 2 h0)
    (hcond : (lastState (M.init p_priv) h0).ref.started 0 = true ∧ (lastState (M.init p_priv) h0).ref.ended 0 = false)
    (hrecvAt : recvAtPriv a (lastState (M.init p_priv) h0) = none)
    (hd : Drawable ((randomDraw (Decl.ofText p_priv)
      (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2)) d) :
    (pPrivD.length + 4 ≤ (((actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0).2).ctl 0).pc →
      1 ≤ asksBy 0 0 (h0 ++ [actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0])) := by
  set u := lastState (M.init p_priv) h0 with hu
  have hstarted : u.ref.started 0 = true := priv_started0 hinv
  have hAdv : privAdv hw (M.init p_priv) a h0 =
      actChoice (elaborateText p_priv) hw u 0 :=
    schedAdv_act (code := elaborateText p_priv) (hw := hw) hcond hrecvAt
  have hrnd : randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1 =
      none := by
    rw [hAdv]
    exact randomDraw_actChoice _ _ _ _ _
  have hlast : lastState (M.init p_priv) (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) =
      (actChoice (elaborateText p_priv) hw u 0).2 := lastState_append_singleton_gen
  obtain ⟨i, hi⟩ := priv_instr_exists_of_inv hf hc hinv hcond.2
  obtain ⟨r, vv, dd, cell, w, rd, hrdef, hf1⟩ := priv_actChoice_form hi
  have hstep := (priv_actChoice_step hf hc hinv hcond.2).1
  have hinv' := (priv_actChoice_step hf hc hinv hcond.2).2
  have hactc := (priv_class hf hc hinv hstep).2.1 r vv dd cell w rd hf1
  have hacts' : actsCount 0
      (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) = actsCount 0 h0 + 1 := by
    rw [actsCount_append, hf1]
    rfl
  have hrec' : (actChoice (elaborateText p_priv) hw u 0).2.ref.received =
      u.ref.received := priv_actChoice_received hi
  intro hle
  by_cases hpc7 : (u.ctl 0).pc = pPrivD.length + 3
  · have hi7 : (elaborateText p_priv).instr (u.ctl 0).pc = some (.ask 7) := by
      rw [hpc7]
      exact priv_instr_ask7
    have hreg : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 7 = 0 := by
      have h1 : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 7 =
          (u.ctl 0).reg 7 := rfl
      rw [h1]
      exact priv_reg7_of_pc7 hinv hpc7
    have hinc : asksBy 0 0 (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) =
        asksBy 0 0 h0 + 1 := priv_ask_increment hi7 hreg
    exact hinc ▸ Nat.le_add_left 1 (asksBy 0 0 h0)
  · rw [asksBy_append]
    have hge : 1 ≤ asksBy 0 0 h0 := by
      apply hask0
      rcases hactc.2.2.2.2.2 with h1 | ⟨h1, -⟩
      · rw [h1] at hle
        exact Nat.lt_of_le_of_ne (Nat.succ_le_succ_iff.mp hle) (Ne.symm hpc7)
      · rw [h1]
        exact Nat.le_add_left 14 21
    exact Nat.le_trans hge (Nat.le_add_right _ _)

/-- History facts after a waiting step at `p_priv`: ask component 1. -/
theorem priv_hist_facts_step_none_ask1 {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) {h0 : List Choice} {d : Nat}
    (hinv : InvPriv (lastState (M.init p_priv) h0))
    (hpcEnd : (((lastState (M.init p_priv) h0).ctl 0).pc = pPrivD.length + actsCount 0 h0 ∧
        (lastState (M.init p_priv) h0).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) h0).ctl 0).pc = pPrivD.length + 25 ∧ (lastState (M.init p_priv) h0).ref.ended 0 = true ∧ actsCount 0 h0 = 26))
    (hnewest : ∀ q, newestReceived (lastState (M.init p_priv) h0).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q h0 = 0)
    (hform : ∀ ch ∈ h0, (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m, r ≠ some (.recv c2 m)) ∧
      (∀ c2 m, ch.1 = some (.env (.recv c2 m)) → c2 = 0))
    (hask0 : pPrivD.length + 4 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 0 h0)
    (hask1 : pPrivD.length + 7 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 1 h0)
    (hask2 : pPrivD.length + 10 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 2 h0)
    (hcond : (lastState (M.init p_priv) h0).ref.started 0 = true ∧ (lastState (M.init p_priv) h0).ref.ended 0 = false)
    (hrecvAt : recvAtPriv a (lastState (M.init p_priv) h0) = none)
    (hd : Drawable ((randomDraw (Decl.ofText p_priv)
      (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2)) d) :
    (pPrivD.length + 7 ≤ (((actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0).2).ctl 0).pc →
      1 ≤ asksBy 0 1 (h0 ++ [actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0])) := by
  set u := lastState (M.init p_priv) h0 with hu
  have hstarted : u.ref.started 0 = true := priv_started0 hinv
  have hAdv : privAdv hw (M.init p_priv) a h0 =
      actChoice (elaborateText p_priv) hw u 0 :=
    schedAdv_act (code := elaborateText p_priv) (hw := hw) hcond hrecvAt
  have hrnd : randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1 =
      none := by
    rw [hAdv]
    exact randomDraw_actChoice _ _ _ _ _
  have hlast : lastState (M.init p_priv) (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) =
      (actChoice (elaborateText p_priv) hw u 0).2 := lastState_append_singleton_gen
  obtain ⟨i, hi⟩ := priv_instr_exists_of_inv hf hc hinv hcond.2
  obtain ⟨r, vv, dd, cell, w, rd, hrdef, hf1⟩ := priv_actChoice_form hi
  have hstep := (priv_actChoice_step hf hc hinv hcond.2).1
  have hinv' := (priv_actChoice_step hf hc hinv hcond.2).2
  have hactc := (priv_class hf hc hinv hstep).2.1 r vv dd cell w rd hf1
  have hacts' : actsCount 0
      (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) = actsCount 0 h0 + 1 := by
    rw [actsCount_append, hf1]
    rfl
  have hrec' : (actChoice (elaborateText p_priv) hw u 0).2.ref.received =
      u.ref.received := priv_actChoice_received hi
  intro hle
  by_cases hpc10 : (u.ctl 0).pc = pPrivD.length + 6
  · have hi10 : (elaborateText p_priv).instr (u.ctl 0).pc = some (.ask 8) := by
      rw [hpc10]
      exact priv_instr_ask8
    have hreg : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 8 = 1 := by
      have h1 : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 8 =
          (u.ctl 0).reg 8 := rfl
      rw [h1]
      exact priv_reg8_of_pc10 hinv hpc10
    have hinc : asksBy 0 1 (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) =
        asksBy 0 1 h0 + 1 := priv_ask_increment hi10 hreg
    exact hinc ▸ Nat.le_add_left 1 (asksBy 0 1 h0)
  · rw [asksBy_append]
    have hge : 1 ≤ asksBy 0 1 h0 := by
      apply hask1
      rcases hactc.2.2.2.2.2 with h1 | ⟨h1, -⟩
      · rw [h1] at hle
        exact Nat.lt_of_le_of_ne (Nat.succ_le_succ_iff.mp hle) (Ne.symm hpc10)
      · rw [h1]
        exact Nat.le_add_left 17 18
    exact Nat.le_trans hge (Nat.le_add_right _ _)

/-- History facts after a waiting step at `p_priv`: ask component 2. -/
theorem priv_hist_facts_step_none_ask2 {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) {h0 : List Choice} {d : Nat}
    (hinv : InvPriv (lastState (M.init p_priv) h0))
    (hpcEnd : (((lastState (M.init p_priv) h0).ctl 0).pc = pPrivD.length + actsCount 0 h0 ∧
        (lastState (M.init p_priv) h0).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) h0).ctl 0).pc = pPrivD.length + 25 ∧ (lastState (M.init p_priv) h0).ref.ended 0 = true ∧ actsCount 0 h0 = 26))
    (hnewest : ∀ q, newestReceived (lastState (M.init p_priv) h0).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q h0 = 0)
    (hform : ∀ ch ∈ h0, (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m, r ≠ some (.recv c2 m)) ∧
      (∀ c2 m, ch.1 = some (.env (.recv c2 m)) → c2 = 0))
    (hask0 : pPrivD.length + 4 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 0 h0)
    (hask1 : pPrivD.length + 7 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 1 h0)
    (hask2 : pPrivD.length + 10 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 2 h0)
    (hcond : (lastState (M.init p_priv) h0).ref.started 0 = true ∧ (lastState (M.init p_priv) h0).ref.ended 0 = false)
    (hrecvAt : recvAtPriv a (lastState (M.init p_priv) h0) = none)
    (hd : Drawable ((randomDraw (Decl.ofText p_priv)
      (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2)) d) :
    (pPrivD.length + 10 ≤ (((actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0).2).ctl 0).pc →
      1 ≤ asksBy 0 2 (h0 ++ [actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0])) := by
  set u := lastState (M.init p_priv) h0 with hu
  have hstarted : u.ref.started 0 = true := priv_started0 hinv
  have hAdv : privAdv hw (M.init p_priv) a h0 =
      actChoice (elaborateText p_priv) hw u 0 :=
    schedAdv_act (code := elaborateText p_priv) (hw := hw) hcond hrecvAt
  have hrnd : randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1 =
      none := by
    rw [hAdv]
    exact randomDraw_actChoice _ _ _ _ _
  have hlast : lastState (M.init p_priv) (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) =
      (actChoice (elaborateText p_priv) hw u 0).2 := lastState_append_singleton_gen
  obtain ⟨i, hi⟩ := priv_instr_exists_of_inv hf hc hinv hcond.2
  obtain ⟨r, vv, dd, cell, w, rd, hrdef, hf1⟩ := priv_actChoice_form hi
  have hstep := (priv_actChoice_step hf hc hinv hcond.2).1
  have hinv' := (priv_actChoice_step hf hc hinv hcond.2).2
  have hactc := (priv_class hf hc hinv hstep).2.1 r vv dd cell w rd hf1
  have hacts' : actsCount 0
      (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) = actsCount 0 h0 + 1 := by
    rw [actsCount_append, hf1]
    rfl
  have hrec' : (actChoice (elaborateText p_priv) hw u 0).2.ref.received =
      u.ref.received := priv_actChoice_received hi
  intro hle
  by_cases hpc13 : (u.ctl 0).pc = pPrivD.length + 9
  · have hi13 : (elaborateText p_priv).instr (u.ctl 0).pc = some (.ask 9) := by
      rw [hpc13]
      exact priv_instr_ask9
    have hreg : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 9 = 2 := by
      have h1 : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 9 =
          (u.ctl 0).reg 9 := rfl
      rw [h1]
      exact priv_reg9_of_pc13 hinv hpc13
    have hinc : asksBy 0 2 (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) =
        asksBy 0 2 h0 + 1 := priv_ask_increment hi13 hreg
    exact hinc ▸ Nat.le_add_left 1 (asksBy 0 2 h0)
  · rw [asksBy_append]
    have hge : 1 ≤ asksBy 0 2 h0 := by
      apply hask2
      rcases hactc.2.2.2.2.2 with h1 | ⟨h1, -⟩
      · rw [h1] at hle
        exact Nat.lt_of_le_of_ne (Nat.succ_le_succ_iff.mp hle) (Ne.symm hpc13)
      · rw [h1]
        exact Nat.le_add_left 20 15
    exact Nat.le_trans hge (Nat.le_add_right _ _)

end Gabbro.Core.Goal.M1
