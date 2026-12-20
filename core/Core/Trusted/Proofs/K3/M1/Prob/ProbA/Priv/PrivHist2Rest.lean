module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivHist2Ask

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-- History facts after a waiting step at `p_priv`: the `none` branch of
  the step case, with its newest, form and ask components, factored out. -/
theorem priv_hist_facts_step_none_rest {M : CodeModel} (hE : M.elaborate = elaborateText)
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
    (∀ q, newestReceived ((actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0).2).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q (h0 ++ [actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0]) = 0) ∧
    (∀ ch ∈ h0 ++ [actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0],
      (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m2, r ≠ some (.recv c2 m2)) ∧
      (∀ c2 m2, ch.1 = some (.env (.recv c2 m2)) → c2 = 0)) ∧
    (pPrivD.length + 4 ≤ (((actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0).2).ctl 0).pc →
      1 ≤ asksBy 0 0 (h0 ++ [actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0])) ∧
    (pPrivD.length + 7 ≤ (((actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0).2).ctl 0).pc →
      1 ≤ asksBy 0 1 (h0 ++ [actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0])) ∧
    (pPrivD.length + 10 ≤ (((actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0).2).ctl 0).pc →
      1 ≤ asksBy 0 2 (h0 ++ [actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0])) := by
  exact ⟨priv_hist_facts_step_none_newest hE hf hc ha hinv hpcEnd hnewest hform hask0 hask1 hask2 hcond hrecvAt hd,
    priv_hist_facts_step_none_form hE hf hc ha hinv hpcEnd hnewest hform hask0 hask1 hask2 hcond hrecvAt hd,
    priv_hist_facts_step_none_ask0 hE hf hc ha hinv hpcEnd hnewest hform hask0 hask1 hask2 hcond hrecvAt hd,
    priv_hist_facts_step_none_ask1 hE hf hc ha hinv hpcEnd hnewest hform hask0 hask1 hask2 hcond hrecvAt hd,
    priv_hist_facts_step_none_ask2 hE hf hc ha hinv hpcEnd hnewest hform hask0 hask1 hask2 hcond hrecvAt hd⟩
theorem priv_hist_facts_step_none_pcEnd {M : CodeModel} (hE : M.elaborate = elaborateText)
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
    (((actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0).2.ctl 0).pc =
        10 + actsCount 0 (h0 ++ [actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0]) ∧
      ((actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0).2.ref.ended 0 = false) ∨
    (((actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0).2.ctl 0).pc = pPrivD.length + 25 ∧
      ((actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0).2.ref.ended 0 = true ∧
        actsCount 0 (h0 ++ [actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0]) = 26))) := by
  set u := lastState (M.init p_priv) h0 with hu
  obtain ⟨i, hi⟩ := priv_instr_exists_of_inv hf hc hinv hcond.2
  obtain ⟨r, vv, dd, cell, w, rd, hrdef, hf1⟩ := priv_actChoice_form hi
  have hstep := (priv_actChoice_step hf hc hinv hcond.2).1
  have hinv' := (priv_actChoice_step hf hc hinv hcond.2).2
  have hactc := (priv_class hf hc hinv hstep).2.1 r vv dd cell w rd hf1
  have hacts' : actsCount 0
      (h0 ++ [actChoice (elaborateText p_priv) hw u 0]) = actsCount 0 h0 + 1 := by
    rw [actsCount_append, hf1]
    rfl
  rcases hpcEnd with ⟨hpcu, hendu⟩ | ⟨hpcu, hendu, -⟩
  · by_cases his : i = .stop
    · have hpc29 : (u.ctl 0).pc = pPrivD.length + 25 := priv_pc_eq_29_of_stop hi his
      refine Or.inr ⟨?_, ?_, ?_⟩
      · rcases hactc.2.2.2.2.2 with h1 | ⟨-, h1⟩
        · have hle := priv_pc_le_29 hinv'
          rw [h1, hpc29] at hle
          exact (Nat.not_succ_le_self 35 hle).elim
        · exact h1
      · exact priv_actChoice_ended_stop hi his
      · have h25 : actsCount 0 h0 = 25 :=
          Nat.add_left_cancel (show 10 + actsCount 0 h0 = 10 + 25 from by
            rw [hpc29] at hpcu
            exact hpcu.symm)
        rw [hacts', h25]
    · have hpcne : (u.ctl 0).pc ≠ pPrivD.length + 25 := by
        intro hpc29
        exact his (priv_stop_of_pc29 hi hpc29)
      refine Or.inl ⟨?_, ?_⟩
      · rcases hactc.2.2.2.2.2 with h1 | ⟨h1, -⟩
        · rw [h1, hpcu, hacts']
          exact Nat.add_assoc 10 (actsCount 0 h0) 1
        · exact absurd h1 hpcne
      · rw [priv_actChoice_ended_ne hi his, hendu]
  · rw [hcond.2] at hendu
    cases hendu

theorem priv_hist_facts_step_none {M : CodeModel} (hE : M.elaborate = elaborateText)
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
    InvPriv (lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])) ∧
    ((((lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ctl 0).pc =
        10 + actsCount 0 (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0]) ∧
        (lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ctl 0).pc = pPrivD.length + 25 ∧
        (lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ref.ended 0 = true ∧
        actsCount 0 (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0]) = 26)) ∧
    (∀ q, newestReceived (lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0]) = 0) ∧
    (∀ ch ∈ h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0],
      (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m2, r ≠ some (.recv c2 m2)) ∧
      (∀ c2 m2, ch.1 = some (.env (.recv c2 m2)) → c2 = 0)) ∧
    (pPrivD.length + 4 ≤ ((lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ctl 0).pc →
      1 ≤ asksBy 0 0 (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])) ∧
    (pPrivD.length + 7 ≤ ((lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ctl 0).pc →
      1 ≤ asksBy 0 1 (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])) ∧
    (pPrivD.length + 10 ≤ ((lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ctl 0).pc →
      1 ≤ asksBy 0 2 (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])) := by
  have hAdv : privAdv hw (M.init p_priv) a h0 =
      actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0 :=
    schedAdv_act (code := elaborateText p_priv) (hw := hw) hcond hrecvAt
  have hrnd : randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1 =
      none := by
    rw [hAdv]
    exact randomDraw_actChoice _ _ _ _ _
  have hmatch : (match (randomDraw (Decl.ofText p_priv)
        (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with
      | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d
      | none => privAdv hw (M.init p_priv) a h0) =
      privAdv hw (M.init p_priv) a h0 :=
    match_map_none_gen (u := lastState (M.init p_priv) h0) (d := d) (show ((randomDraw (Decl.ofText p_priv)
      (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2)) = none from by
    rw [hrnd]
    simp only [Option.map_none])
  have hlast : lastState (M.init p_priv)
        (h0 ++ [actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0]) =
      (actChoice (elaborateText p_priv) hw (lastState (M.init p_priv) h0) 0).2 :=
    lastState_append_singleton_gen
  refine ⟨?_, ?_, ?_⟩
  · rw [hmatch, hAdv, hlast]
    exact (priv_actChoice_step hf hc hinv hcond.2).2
  · rw [hmatch, hAdv, hlast]
    exact priv_hist_facts_step_none_pcEnd hE hf hc ha hinv hpcEnd hnewest hform hask0 hask1 hask2 hcond hrecvAt hd
  · rw [hmatch, hAdv, hlast]
    exact priv_hist_facts_step_none_rest hE hf hc ha hinv hpcEnd hnewest hform hask0 hask1 hask2 hcond hrecvAt hd

end Gabbro.Core.Goal.M1
