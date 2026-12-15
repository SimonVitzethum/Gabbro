module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.ChainSegBS
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The infinite traces of the output-first pair on S (assignment K3-W5 r4,
  NV:161): `p_sessC`'s initial output segment followed by its loop rounds,
  `p_sessB`'s loop rounds from the start, as prefix traces `cPref`/`bPref`.
  Each prefix is a run, its end state is forced, no step crashes or goes
  outside, and its sends and receives are exactly the loop calls.
-/

/-- The start thread of round `r` of `p_sessC`. -/
def cRoundThread (hw : S.SHw) : Nat → S.Thread
  | 0 => cT6 hw
  | r + 1 => cSegThreadAt hw (cRoundThread hw r) 13

/-- The start state of round `r` of `p_sessC`. -/
def cRoundState (hw : S.SHw) : Nat → S.SState
  | 0 => cS6 hw
  | r + 1 => cSegStateAt hw (cRoundState hw r) (cRoundThread hw r) 13

/-- Every `p_sessC` round start thread keeps the loop invariant. -/
theorem cRoundThread_inv (hw : S.SHw) : ∀ r, CLoopThreadInv (cRoundThread hw r) := by
  intro r
  induction r with
  | zero =>
    exact ⟨(cT6_facts hw).1, (cT6_facts hw).2.1, (cT6_facts hw).2.2.1,
      (cT6_facts hw).2.2.2.1, (cT6_facts hw).2.2.2.2.1, (cT6_facts hw).2.2.2.2.2.1,
      (cT6_facts hw).2.2.2.2.2.2.1, (cT6_facts hw).2.2.2.2.2.2.2.1,
      (cT6_facts hw).2.2.2.2.2.2.2.2⟩
  | succ r ih =>
    refine ⟨?_, (cSegThreadAt_done_buf (hw := hw) ih 13 (by omega)).1,
      cSegThreadAt_blocked_false (hw := hw) ih 13 (by omega) (by omega) (by omega),
      (cSegThreadAt_done_buf (hw := hw) ih 13 (by omega)).2,
      (cSegThreadAt_regs (hw := hw) ih 13 (by omega)).1,
      (cSegThreadAt_regs (hw := hw) ih 13 (by omega)).2.1,
      (cSegThreadAt_regs (hw := hw) ih 13 (by omega)).2.2.1,
      (cSegThreadAt_regs (hw := hw) ih 13 (by omega)).2.2.2.1,
      (cSegThreadAt_regs (hw := hw) ih 13 (by omega)).2.2.2.2⟩
    exact cSegThreadAt_rip (hw := hw) ih 13 (by omega)

/-- Thread `0` of every `p_sessC` round start state is the round thread. -/
theorem cRoundState_threads (hw : S.SHw) :
    ∀ r, (cRoundState hw r).threads 0 = some (cRoundThread hw r) := by
  intro r
  induction r with
  | zero => exact (cS_threads0 hw).2.2.2.2.2.1
  | succ r ih =>
    exact cSeg_threads (hw := hw) ih (cRoundThread_inv hw r) 13 (by omega)

/-- The start thread of round `r` of `p_sessB`. -/
def bRoundThread (hw : S.SHw) : Nat → S.Thread
  | 0 => cT0
  | r + 1 => bSegThreadAt hw (bRoundThread hw r) 13

/-- The start state of round `r` of `p_sessB`. -/
def bRoundState (hw : S.SHw) : Nat → S.SState
  | 0 => cS0
  | r + 1 => bSegStateAt hw (bRoundState hw r) (bRoundThread hw r) 13

/-- Every `p_sessB` round start thread keeps the loop invariant. -/
theorem bRoundThread_inv (hw : S.SHw) : ∀ r, BLoopThreadInv (bRoundThread hw r) := by
  intro r
  induction r with
  | zero =>
    refine ⟨cT0_facts.1, cT0_facts.2.1, cT0_facts.2.2.1, cT0_facts.2.2.2.1,
      cT0_facts.2.2.2.2.1, cT0_facts.2.2.2.2.2.1, cT0_facts.2.2.2.2.2.2.1,
      cT0_facts.2.2.2.2.2.2.2, ?_⟩
    rfl
  | succ r ih =>
    refine ⟨?_, (bSegThreadAt_done_buf (hw := hw) ih 13 (by omega)).1,
      bSegThreadAt_blocked_false (hw := hw) ih 13 (by omega) (by omega) (by omega),
      (bSegThreadAt_done_buf (hw := hw) ih 13 (by omega)).2,
      (bSegThreadAt_regs (hw := hw) ih 13 (by omega)).1,
      (bSegThreadAt_regs (hw := hw) ih 13 (by omega)).2.1,
      (bSegThreadAt_regs (hw := hw) ih 13 (by omega)).2.2.1,
      (bSegThreadAt_regs (hw := hw) ih 13 (by omega)).2.2.2.1,
      (bSegThreadAt_regs (hw := hw) ih 13 (by omega)).2.2.2.2⟩
    exact bSegThreadAt_rip (hw := hw) ih 13 (by omega)

/-- Thread `0` of every `p_sessB` round start state is the round thread. -/
theorem bRoundState_threads (hw : S.SHw) :
    ∀ r, (bRoundState hw r).threads 0 = some (bRoundThread hw r) := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih =>
    exact bSeg_threads (hw := hw) ih (bRoundThread_inv hw r) 13 (by omega)

/-- The state of `p_sessC` before step `i` of its initial segment. -/
def cInitStateAt (hw : S.SHw) : Nat → S.SState
  | 0 => cS0 | 1 => cS1 | 2 => cS2 | 3 => cS3 | 4 => cS4 | 5 => cS5 | _ => cS6 hw

/-- The thread of `p_sessC` before step `i` of its initial segment. -/
def cInitThreadAt (hw : S.SHw) : Nat → S.Thread
  | 0 => cT0 | 1 => cT1 | 2 => cT2 | 3 => cT3 | 4 => cT4 | 5 => cT5 | _ => cT6 hw

/-- The event of step `i` of `p_sessC`'s initial segment. -/
def cInitEvAt : Nat → S.SEv
  | 0 => .exec 0 0 | 1 => .exec 0 1 | 2 => .exec 0 2 | 3 => .exec 0 3 | 4 => .exec 0 4
  | _ => .call 0 (cT5.reg .rax) cT5.args 0 []

/-- The state of `p_sessC` before step `i` of its infinite trace. -/
def cStateAt (hw : S.SHw) (i : Nat) : S.SState :=
  if i < 6 then cInitStateAt hw i
  else cSegStateAt hw (cRoundState hw ((i - 6) / 13)) (cRoundThread hw ((i - 6) / 13))
    ((i - 6) % 13)

/-- The thread of `p_sessC` before step `i` of its infinite trace. -/
def cThreadAt (hw : S.SHw) (i : Nat) : S.Thread :=
  if i < 6 then cInitThreadAt hw i
  else cSegThreadAt hw (cRoundThread hw ((i - 6) / 13)) ((i - 6) % 13)

/-- The event of step `i` of `p_sessC`'s infinite trace. -/
def cEvAt (hw : S.SHw) (i : Nat) : S.SEv :=
  if i < 6 then cInitEvAt i
  else cSegEvAt hw (cRoundThread hw ((i - 6) / 13)) ((i - 6) % 13)

/-- Step `i` of `p_sessC`'s infinite trace, with its state. -/
def cStepAt (hw : S.SHw) (i : Nat) : S.SState × S.SEv := (cStateAt hw i, cEvAt hw i)

/-- The prefix of `p_sessC`'s infinite trace of length `n`. -/
def cPref (hw : S.SHw) (n : Nat) : S.STrace := (List.range n).map (cStepAt hw)

/-- The state of `p_sessB` before step `i` of its infinite trace. -/
def bStateAt (hw : S.SHw) (i : Nat) : S.SState :=
  bSegStateAt hw (bRoundState hw (i / 13)) (bRoundThread hw (i / 13)) (i % 13)

/-- The thread of `p_sessB` before step `i` of its infinite trace. -/
def bThreadAt (hw : S.SHw) (i : Nat) : S.Thread :=
  bSegThreadAt hw (bRoundThread hw (i / 13)) (i % 13)

/-- The event of step `i` of `p_sessB`'s infinite trace. -/
def bEvAt (hw : S.SHw) (i : Nat) : S.SEv :=
  bSegEvAt hw (bRoundThread hw (i / 13)) (i % 13)

/-- Step `i` of `p_sessB`'s infinite trace, with its state. -/
def bStepAt (hw : S.SHw) (i : Nat) : S.SState × S.SEv := (bStateAt hw i, bEvAt hw i)

/-- The prefix of `p_sessB`'s infinite trace of length `n`. -/
def bPref (hw : S.SHw) (n : Nat) : S.STrace := (List.range n).map (bStepAt hw)

/-- Thread `0` of `p_sessC`'s state before step `i` is its thread there. -/
theorem cStateAt_threads (hw : S.SHw) :
    ∀ i, (cStateAt hw i).threads 0 = some (cThreadAt hw i) := by
  intro i
  by_cases hi : i < 6
  · interval_cases i
    · rfl
    · exact (cS_threads0 hw).1
    · exact (cS_threads0 hw).2.1
    · exact (cS_threads0 hw).2.2.1
    · exact (cS_threads0 hw).2.2.2.1
    · exact (cS_threads0 hw).2.2.2.2.1
  · simp only [cStateAt, cThreadAt, hi, ↓reduceIte]
    exact cSeg_threads (hw := hw) (cRoundState_threads hw _) (cRoundThread_inv hw _)
      _ (Nat.le_of_lt (Nat.mod_lt _ (by omega)))

/-- Thread `0` of `p_sessB`'s state before step `i` is its thread there. -/
theorem bStateAt_threads (hw : S.SHw) :
    ∀ i, (bStateAt hw i).threads 0 = some (bThreadAt hw i) := by
  intro i
  exact bSeg_threads (hw := hw) (bRoundState_threads hw _) (bRoundThread_inv hw _)
    _ (Nat.le_of_lt (Nat.mod_lt _ (by omega)))

/-- The buffer of `p_sessC`'s thread before step `i` is empty. -/
theorem cThreadAt_buf (hw : S.SHw) : ∀ i, (cThreadAt hw i).buf = [] := by
  intro i
  by_cases hi : i < 6
  · interval_cases i
    · exact cT0_facts.2.2.2.1
    · exact cT1_facts.2.2.2
    · exact cT2_facts.2.2.2
    · exact cT3_facts.2.2.2
    · exact cT4_facts.2.2.2
    · exact cT5_facts.2.2.2.1
  · simp only [cThreadAt, hi, ↓reduceIte]
    exact (cSegThreadAt_done_buf (hw := hw) (cRoundThread_inv hw _) _
      (Nat.le_of_lt (Nat.mod_lt _ (by omega)))).2

/-- The buffer of `p_sessB`'s thread before step `i` is empty. -/
theorem bThreadAt_buf (hw : S.SHw) : ∀ i, (bThreadAt hw i).buf = [] :=
  fun i => (bSegThreadAt_done_buf (hw := hw) (bRoundThread_inv hw _) _
    (Nat.le_of_lt (Nat.mod_lt _ (by omega)))).2

/-- Every event of `p_sessC`'s infinite trace is an exec, call, wait or offer
    of thread `0`. -/
theorem cEvAt_form (hw : S.SHw) : ∀ i,
    (∃ rip, cEvAt hw i = .exec 0 rip) ∨
    (∃ n args r ps, cEvAt hw i = .call 0 n args r ps) ∨
    cEvAt hw i = .wait 0 ∨ (∃ nn, cEvAt hw i = .offer 0 nn) := by
  intro i
  by_cases hi : i < 6
  · interval_cases i <;> simp only [cEvAt, cInitEvAt, ↓reduceIte] <;>
      first
        | exact Or.inl ⟨_, rfl⟩
        | exact Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)
  · obtain ⟨r, j, hj, rfl⟩ : ∃ r j, j < 13 ∧ i = 6 + 13 * r + j :=
      ⟨(i - 6) / 13, (i - 6) % 13, Nat.mod_lt _ (by omega), by omega⟩
    have hd : (6 + 13 * r + j - 6) / 13 = r := by omega
    have hm : (6 + 13 * r + j - 6) % 13 = j := by omega
    simp only [cEvAt, show ¬ (6 + 13 * r + j < 6) by omega, ↓reduceIte, hd, hm]
    interval_cases j <;> simp only [cSegEvAt] <;>
      first
        | exact Or.inl ⟨_, rfl⟩
        | exact Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))

/-- Every event of `p_sessB`'s infinite trace is an exec, call, wait or offer
    of thread `0`. -/
theorem bEvAt_form (hw : S.SHw) : ∀ i,
    (∃ rip, bEvAt hw i = .exec 0 rip) ∨
    (∃ n args r ps, bEvAt hw i = .call 0 n args r ps) ∨
    bEvAt hw i = .wait 0 ∨ (∃ nn, bEvAt hw i = .offer 0 nn) := by
  intro i
  obtain ⟨r, j, hj, rfl⟩ : ∃ r j, j < 13 ∧ i = 13 * r + j :=
    ⟨i / 13, i % 13, Nat.mod_lt _ (by omega), by omega⟩
  have hd : (13 * r + j) / 13 = r := by omega
  have hm : (13 * r + j) % 13 = j := by omega
  simp only [bEvAt, hd, hm]
  interval_cases j <;> simp only [bSegEvAt] <;>
    first
      | exact Or.inl ⟨_, rfl⟩
      | exact Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))

/-- No step of `p_sessC`'s infinite trace is a crash. -/
theorem cEvAt_ne_crash (hw : S.SHw) : ∀ i, cEvAt hw i ≠ S.SEv.crash := by
  intro i h
  rcases cEvAt_form hw i with ⟨rip, he⟩ | ⟨n, args, r, ps, he⟩ | he | ⟨nn, he⟩ <;>
    rw [he] at h <;> cases h

/-- No step of `p_sessB`'s infinite trace is a crash. -/
theorem bEvAt_ne_crash (hw : S.SHw) : ∀ i, bEvAt hw i ≠ S.SEv.crash := by
  intro i h
  rcases bEvAt_form hw i with ⟨rip, he⟩ | ⟨n, args, r, ps, he⟩ | he | ⟨nn, he⟩ <;>
    rw [he] at h <;> cases h

/-- No step of `p_sessC`'s infinite trace is an outside write. -/
theorem cEvAt_ne_outside (hw : S.SHw) : ∀ i p a v, cEvAt hw i ≠ S.SEv.outside p a v := by
  intro i p a v h
  rcases cEvAt_form hw i with ⟨rip, he⟩ | ⟨n, args, r, ps, he⟩ | he | ⟨nn, he⟩ <;>
    rw [he] at h <;> cases h

/-- No step of `p_sessB`'s infinite trace is an outside write. -/
theorem bEvAt_ne_outside (hw : S.SHw) : ∀ i p a v, bEvAt hw i ≠ S.SEv.outside p a v := by
  intro i p a v h
  rcases bEvAt_form hw i with ⟨rip, he⟩ | ⟨n, args, r, ps, he⟩ | he | ⟨nn, he⟩ <;>
    rw [he] at h <;> cases h

/-- No step of `p_sessC`'s infinite trace is an outside read. -/
theorem cEvAt_ne_outsideRead (hw : S.SHw) : ∀ i p a, cEvAt hw i ≠ S.SEv.outsideRead p a := by
  intro i p a h
  rcases cEvAt_form hw i with ⟨rip, he⟩ | ⟨n, args, r, ps, he⟩ | he | ⟨nn, he⟩ <;>
    rw [he] at h <;> cases h

/-- No step of `p_sessB`'s infinite trace is an outside read. -/
theorem bEvAt_ne_outsideRead (hw : S.SHw) : ∀ i p a, bEvAt hw i ≠ S.SEv.outsideRead p a := by
  intro i p a h
  rcases bEvAt_form hw i with ⟨rip, he⟩ | ⟨n, args, r, ps, he⟩ | he | ⟨nn, he⟩ <;>
    rw [he] at h <;> cases h

/-- Step `i` of the prefix of length `n` is step `i` of the infinite trace. -/
theorem cPref_getElem {hw : S.SHw} {n i : Nat} (hi : i < n) :
    (cPref hw n)[i]? = some (cStepAt hw i) := by
  simp only [cPref, List.getElem?_map, List.getElem?_range, hi, ↓reduceIte, Option.map_some]

/-- Step `i` of the prefix of length `n` is step `i` of the infinite trace. -/
theorem bPref_getElem {hw : S.SHw} {n i : Nat} (hi : i < n) :
    (bPref hw n)[i]? = some (bStepAt hw i) := by
  simp only [bPref, List.getElem?_map, List.getElem?_range, hi, ↓reduceIte, Option.map_some]

/-- The length of a prefix of `p_sessC`'s infinite trace. -/
theorem cPref_length (hw : S.SHw) (n : Nat) : (cPref hw n).length = n := by
  simp only [cPref, List.length_map, List.length_range]

/-- The length of a prefix of `p_sessB`'s infinite trace. -/
theorem bPref_length (hw : S.SHw) (n : Nat) : (bPref hw n).length = n := by
  simp only [bPref, List.length_map, List.length_range]

/-- Extending a prefix of `p_sessC`'s infinite trace by one step. -/
theorem cPref_succ (hw : S.SHw) (n : Nat) :
    cPref hw (n + 1) = cPref hw n ++ [cStepAt hw n] := by
  simp only [cPref, List.range_succ, List.map_append, List.map_singleton]

/-- Extending a prefix of `p_sessB`'s infinite trace by one step. -/
theorem bPref_succ (hw : S.SHw) (n : Nat) :
    bPref hw (n + 1) = bPref hw n ++ [bStepAt hw n] := by
  simp only [bPref, List.range_succ, List.map_append, List.map_singleton]

/-- No step of a prefix of `p_sessC`'s infinite trace is a crash. -/
theorem cPref_no_crash (hw : S.SHw) : ∀ (n i : Nat) (s : S.SState),
    (cPref hw n)[i]? ≠ some (s, S.SEv.crash) := by
  intro n i s hi
  have hin : i < n := by
    by_contra hc
    have hnone : (cPref hw n)[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [cPref_length]; omega)
    rw [hnone] at hi
    cases hi
  rw [cPref_getElem hin] at hi
  have h2 : cEvAt hw i = S.SEv.crash := by
    have h3 := congrArg Prod.snd hi
    exact h3
  exact cEvAt_ne_crash hw i h2

/-- No step of a prefix of `p_sessB`'s infinite trace is a crash. -/
theorem bPref_no_crash (hw : S.SHw) : ∀ (n i : Nat) (s : S.SState),
    (bPref hw n)[i]? ≠ some (s, S.SEv.crash) := by
  intro n i s hi
  have hin : i < n := by
    by_contra hc
    have hnone : (bPref hw n)[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [bPref_length]; omega)
    rw [hnone] at hi
    cases hi
  rw [bPref_getElem hin] at hi
  have h2 : bEvAt hw i = S.SEv.crash := congrArg Prod.snd hi
  exact bEvAt_ne_crash hw i h2

/-- A prefix of `p_sessC`'s infinite trace keeps every window. -/
theorem cPref_outsideKeeps {img : S.SImage} {hw : S.SHw} (n : Nat) :
    S.OutsideKeeps (cPref hw n) img hw hw.confined := by
  refine ⟨fun i s p a v hi => ?_, fun i s p a hi => ?_⟩
  · have hin : i < n := by
      by_contra hc
      have hnone : (cPref hw n)[i]? = none :=
        List.getElem?_eq_none_iff.mpr (by rw [cPref_length]; omega)
      rw [hnone] at hi
      cases hi
    rw [cPref_getElem hin] at hi
    exact absurd (congrArg Prod.snd (Option.some.inj hi)) (cEvAt_ne_outside hw i p a v)
  · have hin : i < n := by
      by_contra hc
      have hnone : (cPref hw n)[i]? = none :=
        List.getElem?_eq_none_iff.mpr (by rw [cPref_length]; omega)
      rw [hnone] at hi
      cases hi
    rw [cPref_getElem hin] at hi
    exact absurd (congrArg Prod.snd (Option.some.inj hi)) (cEvAt_ne_outsideRead hw i p a)

/-- A prefix of `p_sessB`'s infinite trace keeps every window. -/
theorem bPref_outsideKeeps {img : S.SImage} {hw : S.SHw} (n : Nat) :
    S.OutsideKeeps (bPref hw n) img hw hw.confined := by
  refine ⟨fun i s p a v hi => ?_, fun i s p a hi => ?_⟩
  · have hin : i < n := by
      by_contra hc
      have hnone : (bPref hw n)[i]? = none :=
        List.getElem?_eq_none_iff.mpr (by rw [bPref_length]; omega)
      rw [hnone] at hi
      cases hi
    rw [bPref_getElem hin] at hi
    exact absurd (congrArg Prod.snd (Option.some.inj hi)) (bEvAt_ne_outside hw i p a v)
  · have hin : i < n := by
      by_contra hc
      have hnone : (bPref hw n)[i]? = none :=
        List.getElem?_eq_none_iff.mpr (by rw [bPref_length]; omega)
      rw [hnone] at hi
      cases hi
    rw [bPref_getElem hin] at hi
    exact absurd (congrArg Prod.snd (Option.some.inj hi)) (bEvAt_ne_outsideRead hw i p a)

/-- Each step of `p_sessC`'s infinite trace is a step on S. -/
theorem cStepAt_spec {M : CodeModel} {hw : S.SHw} (hbuf : hw.bufLimit = some 0)
    (hfC : M.srules.forms p_sessC = [p_sessC])
    (htC : M.srules.template p_sessC = sessCTemplate) :
    ∀ i, S.SStep (M.simage p_sessC).code S.genericOs hw
      (cStateAt hw i) (cEvAt hw i) (cStateAt hw (i + 1)) := by
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    sessC_simage_code_all17 hfC htC
  intro i
  by_cases hi : i < 6
  · interval_cases i
    · show S.SStep (M.simage p_sessC).code S.genericOs hw cS0 (.exec 0 0) cS1
      exact step_exec_movRI hbuf (by omega) rfl cT0_facts.2.1 cT0_facts.2.2.1
        cT0_facts.2.2.2.1 (by rw [cT0_facts.1]; exact hc0)
    · show S.SStep (M.simage p_sessC).code S.genericOs hw cS1 (.exec 0 1) cS2
      exact step_exec_movRI hbuf (by omega) (cS_threads0 hw).1 cT1_facts.2.1
        cT1_facts.2.2.1 cT1_facts.2.2.2 (by rw [cT1_facts.1]; exact hc1)
    · show S.SStep (M.simage p_sessC).code S.genericOs hw cS2 (.exec 0 2) cS3
      exact step_exec_movRI hbuf (by omega) (cS_threads0 hw).2.1 cT2_facts.2.1
        cT2_facts.2.2.1 cT2_facts.2.2.2 (by rw [cT2_facts.1]; exact hc2)
    · show S.SStep (M.simage p_sessC).code S.genericOs hw cS3 (.exec 0 3) cS4
      exact step_exec_movRI hbuf (by omega) (cS_threads0 hw).2.2.1 cT3_facts.2.1
        cT3_facts.2.2.1 cT3_facts.2.2.2 (by rw [cT3_facts.1]; exact hc3)
    · show S.SStep (M.simage p_sessC).code S.genericOs hw cS4 (.exec 0 4) cS5
      exact step_exec_movRI hbuf (by omega) (cS_threads0 hw).2.2.2.1 cT4_facts.2.1
        cT4_facts.2.2.1 cT4_facts.2.2.2 (by rw [cT4_facts.1]; exact hc4)
    · show S.SStep (M.simage p_sessC).code S.genericOs hw cS5
        (.call 0 (cT5.reg .rax) cT5.args 0 []) cS6
      exact step_call_out hbuf (cS_threads0 hw).2.2.2.2.1 cT5_facts.2.1
        (by rw [cT5_facts.1]; exact hc5) cT5_facts.2.2.2.2.1 cT5_facts.2.2.2.2.2.1
        cT5_facts.2.2.2.2.2.2.1 cT5_facts.2.2.2.1
  · obtain ⟨r, j, hj, rfl⟩ : ∃ r j, j < 13 ∧ i = 6 + 13 * r + j :=
      ⟨(i - 6) / 13, (i - 6) % 13, Nat.mod_lt _ (by omega), by omega⟩
    have hd : (6 + 13 * r + j - 6) / 13 = r := by omega
    have hm : (6 + 13 * r + j - 6) % 13 = j := by omega
    have hseg := cSeg_step hbuf hfC htC (cRoundState_threads hw r) (cRoundThread_inv hw r) j hj
    by_cases hj12 : j < 12
    · have hd1 : (6 + 13 * r + j + 1 - 6) / 13 = r := by omega
      have hm1 : (6 + 13 * r + j + 1 - 6) % 13 = j + 1 := by omega
      simp only [cStateAt, cEvAt, show ¬ (6 + 13 * r + j < 6) by omega,
        show ¬ (6 + 13 * r + j + 1 < 6) by omega, ↓reduceIte, hd, hm, hd1, hm1]
      exact hseg
    · have hj12' : j = 12 := by omega
      subst hj12'
      have hd1 : (6 + 13 * r + 12 + 1 - 6) / 13 = r + 1 := by omega
      have hm1 : (6 + 13 * r + 12 + 1 - 6) % 13 = 0 := by omega
      simp only [cStateAt, cEvAt, show ¬ (6 + 13 * r + 12 < 6) by omega,
        show ¬ (6 + 13 * r + 12 + 1 < 6) by omega, ↓reduceIte, hd, hm, hd1, hm1]
      exact hseg

/-- Each step of `p_sessB`'s infinite trace is a step on S. -/
theorem bStepAt_spec {M : CodeModel} {hw : S.SHw} (hbuf : hw.bufLimit = some 0)
    (hfB : M.srules.forms p_sessB = [p_sessB])
    (htB : M.srules.template p_sessB = Session.sessTemplate) :
    ∀ i, S.SStep (M.simage p_sessB).code S.genericOs hw
      (bStateAt hw i) (bEvAt hw i) (bStateAt hw (i + 1)) := by
  intro i
  obtain ⟨r, j, hj, rfl⟩ : ∃ r j, j < 13 ∧ i = 13 * r + j :=
    ⟨i / 13, i % 13, Nat.mod_lt _ (by omega), by omega⟩
  have hd : (13 * r + j) / 13 = r := by omega
  have hm : (13 * r + j) % 13 = j := by omega
  have hseg := bSeg_step hbuf hfB htB (bRoundState_threads hw r) (bRoundThread_inv hw r) j hj
  by_cases hj12 : j < 12
  · have hd1 : (13 * r + j + 1) / 13 = r := by omega
    have hm1 : (13 * r + j + 1) % 13 = j + 1 := by omega
    simp only [bStateAt, bEvAt, hd, hm, hd1, hm1]
    exact hseg
  · have hj12' : j = 12 := by omega
    subst hj12'
    have hd1 : (13 * r + 12 + 1) / 13 = r + 1 := by omega
    have hm1 : (13 * r + 12 + 1) % 13 = 0 := by omega
    simp only [bStateAt, bEvAt, hd, hm, hd1, hm1]
    exact hseg

/-- Every prefix of `p_sessC`'s infinite trace is a run to the state there. -/
theorem cPref_run {M : CodeModel} {hw : S.SHw} (hbuf : hw.bufLimit = some 0)
    (hfC : M.srules.forms p_sessC = [p_sessC])
    (htC : M.srules.template p_sessC = sessCTemplate) :
    ∀ n, S.SRun (M.simage p_sessC) S.genericOs hw cS0 (cPref hw n) (cStateAt hw n) := by
  intro n
  induction n with
  | zero => exact S.SRun.nil _
  | succ n ih =>
    rw [cPref_succ]
    exact srun_append_step ih (cStepAt_spec hbuf hfC htC n)

/-- Every prefix of `p_sessB`'s infinite trace is a run to the state there. -/
theorem bPref_run {M : CodeModel} {hw : S.SHw} (hbuf : hw.bufLimit = some 0)
    (hfB : M.srules.forms p_sessB = [p_sessB])
    (htB : M.srules.template p_sessB = Session.sessTemplate) :
    ∀ n, S.SRun (M.simage p_sessB) S.genericOs hw cS0 (bPref hw n) (bStateAt hw n) := by
  intro n
  induction n with
  | zero => exact S.SRun.nil _
  | succ n ih =>
    rw [bPref_succ]
    exact srun_append_step ih (bStepAt_spec hbuf hfB htB n)

/-- A step of `p_sessC`'s infinite trace from its state lands in the next
    state there (the step forms are forced). -/
theorem cStepAt_result_unique {M : CodeModel} {hw : S.SHw}
    (hfC : M.srules.forms p_sessC = [p_sessC])
    (htC : M.srules.template p_sessC = sessCTemplate) :
    ∀ i (s' : S.SState), S.SStep (M.simage p_sessC).code S.genericOs hw
      (cStateAt hw i) (cEvAt hw i) s' → s' = cStateAt hw (i + 1) := by
  intro i s' hstep
  by_cases hi : i < 6
  · interval_cases i
    · change S.SStep (M.simage p_sessC).code S.genericOs hw cS0 (.exec 0 0) s' at hstep
      cases hstep with
      | exec hth _ _ _ _ hexec _ _ _ =>
        have ht := Option.some.inj hth
        subst ht
        cases hexec
        rfl
      | _ => cases hstep
    · change S.SStep (M.simage p_sessC).code S.genericOs hw cS1 (.exec 0 1) s' at hstep
      cases hstep with
      | exec hth _ _ _ _ hexec _ _ _ =>
        have ht : _ = cT1 := Option.some.inj ((cS_threads0 hw).1.symm.trans hth)
        subst ht
        cases hexec
        rfl
      | _ => cases hstep
    · change S.SStep (M.simage p_sessC).code S.genericOs hw cS2 (.exec 0 2) s' at hstep
      cases hstep with
      | exec hth _ _ _ _ hexec _ _ _ =>
        have ht : _ = cT2 := Option.some.inj ((cS_threads0 hw).2.1.symm.trans hth)
        subst ht
        cases hexec
        rfl
      | _ => cases hstep
    · change S.SStep (M.simage p_sessC).code S.genericOs hw cS3 (.exec 0 3) s' at hstep
      cases hstep with
      | exec hth _ _ _ _ hexec _ _ _ =>
        have ht : _ = cT3 := Option.some.inj ((cS_threads0 hw).2.2.1.symm.trans hth)
        subst ht
        cases hexec
        rfl
      | _ => cases hstep
    · change S.SStep (M.simage p_sessC).code S.genericOs hw cS4 (.exec 0 4) s' at hstep
      cases hstep with
      | exec hth _ _ _ _ hexec _ _ _ =>
        have ht : _ = cT4 :=
          Option.some.inj ((cS_threads0 hw).2.2.2.1.symm.trans hth)
        subst ht
        cases hexec
        rfl
      | _ => cases hstep
    · change S.SStep (M.simage p_sessC).code S.genericOs hw cS5
        (.call 0 (cT5.reg .rax) cT5.args 0 []) s' at hstep
      cases hstep with
      | call hth _ _ _ _ _ _ _ _ _ _ =>
        have ht : _ = cT5 :=
          Option.some.inj ((cS_threads0 hw).2.2.2.2.1.symm.trans hth)
        subst ht
        rfl
      | _ => cases hstep
  · obtain ⟨r, j, hj, rfl⟩ : ∃ r j, j < 13 ∧ i = 6 + 13 * r + j :=
      ⟨(i - 6) / 13, (i - 6) % 13, Nat.mod_lt _ (by omega), by omega⟩
    have hd : (6 + 13 * r + j - 6) / 13 = r := by omega
    have hm : (6 + 13 * r + j - 6) % 13 = j := by omega
    simp only [cStateAt, cEvAt, show ¬ (6 + 13 * r + j < 6) by omega, ↓reduceIte, hd, hm] at hstep
    have hthj := cSeg_threads (hw := hw) (cRoundState_threads hw r) (cRoundThread_inv hw r)
    interval_cases j
    · cases hstep with
      | exec hth _ _ _ _ hexec _ _ _ =>
        have ht : _ = cSegThreadAt hw (cRoundThread hw r) 0 :=
          Option.some.inj ((hthj 0 (by omega)).symm.trans hth)
        subst ht
        cases hexec
        simp only [cStateAt, show ¬ (6 + 13 * r + 0 + 1 < 6) by omega, ↓reduceIte,
          show (6 + 13 * r + 0 + 1 - 6) / 13 = r by omega,
          show (6 + 13 * r + 0 + 1 - 6) % 13 = 1 by omega, cSegStateAt]
        rfl
      | _ => cases hstep
    · cases hstep with
      | exec hth _ _ _ _ hexec _ _ _ =>
        have ht : _ = cSegThreadAt hw (cRoundThread hw r) 1 :=
          Option.some.inj ((hthj 1 (by omega)).symm.trans hth)
        subst ht
        cases hexec
        simp only [cStateAt, show ¬ (6 + 13 * r + 1 + 1 < 6) by omega, ↓reduceIte,
          show (6 + 13 * r + 1 + 1 - 6) / 13 = r by omega,
          show (6 + 13 * r + 1 + 1 - 6) % 13 = 2 by omega, cSegStateAt]
        rfl
      | _ => cases hstep
    · cases hstep with
      | wait hth _ _ _ _ =>
        have ht : _ = cSegThreadAt hw (cRoundThread hw r) 2 :=
          Option.some.inj ((hthj 2 (by omega)).symm.trans hth)
        subst ht
        simp only [cStateAt, show ¬ (6 + 13 * r + 2 + 1 < 6) by omega, ↓reduceIte,
          show (6 + 13 * r + 2 + 1 - 6) / 13 = r by omega,
          show (6 + 13 * r + 2 + 1 - 6) % 13 = 3 by omega, cSegStateAt, cSegT2w]
        rfl
      | _ => cases hstep
    · cases hstep with
      | outsideOffer hth _ _ _ =>
        have ht : _ = cSegThreadAt hw (cRoundThread hw r) 3 :=
          Option.some.inj ((hthj 3 (by omega)).symm.trans hth)
        subst ht
        have hrax3 : (cSegThreadAt hw (cRoundThread hw r) 3).reg .rax = 0 := by
          have h := (cSegThreadAt_regs (hw := hw) (cRoundThread_inv hw r) 3 (by omega)).1
          simpa using h
        simp only [cStateAt, show ¬ (6 + 13 * r + 3 + 1 < 6) by omega, ↓reduceIte,
          show (6 + 13 * r + 3 + 1 - 6) / 13 = r by omega,
          show (6 + 13 * r + 3 + 1 - 6) % 13 = 4 by omega, cSegStateAt, cSegS4offer, hrax3]
      | _ => cases hstep
    · cases hstep with
      | call hth _ _ _ _ _ _ _ _ _ _ =>
        have ht : _ = cSegThreadAt hw (cRoundThread hw r) 4 :=
          Option.some.inj ((hthj 4 (by omega)).symm.trans hth)
        subst ht
        simp only [cStateAt, show ¬ (6 + 13 * r + 4 + 1 < 6) by omega, ↓reduceIte,
          show (6 + 13 * r + 4 + 1 - 6) / 13 = r by omega,
          show (6 + 13 * r + 4 + 1 - 6) % 13 = 5 by omega, cSegStateAt, cSegS5]
      | _ => cases hstep
    · cases hstep with
      | exec hth _ _ _ _ hexec _ _ _ =>
        have ht : _ = cSegThreadAt hw (cRoundThread hw r) 5 :=
          Option.some.inj ((hthj 5 (by omega)).symm.trans hth)
        subst ht
        cases hexec
        simp only [cStateAt, show ¬ (6 + 13 * r + 5 + 1 < 6) by omega, ↓reduceIte,
          show (6 + 13 * r + 5 + 1 - 6) / 13 = r by omega,
          show (6 + 13 * r + 5 + 1 - 6) % 13 = 6 by omega, cSegStateAt, cSegS6]
      | _ => cases hstep
    · cases hstep with
      | exec hth _ _ _ _ hexec _ _ _ =>
        have ht : _ = cSegThreadAt hw (cRoundThread hw r) 6 :=
          Option.some.inj ((hthj 6 (by omega)).symm.trans hth)
        subst ht
        cases hexec
        simp only [cStateAt, show ¬ (6 + 13 * r + 6 + 1 < 6) by omega, ↓reduceIte,
          show (6 + 13 * r + 6 + 1 - 6) / 13 = r by omega,
          show (6 + 13 * r + 6 + 1 - 6) % 13 = 7 by omega, cSegStateAt, cSegS7]
      | _ => cases hstep
    · cases hstep with
      | exec hth _ _ _ _ hexec _ _ _ =>
        have ht : _ = cSegThreadAt hw (cRoundThread hw r) 7 :=
          Option.some.inj ((hthj 7 (by omega)).symm.trans hth)
        subst ht
        cases hexec
        simp only [cStateAt, show ¬ (6 + 13 * r + 7 + 1 < 6) by omega, ↓reduceIte,
          show (6 + 13 * r + 7 + 1 - 6) / 13 = r by omega,
          show (6 + 13 * r + 7 + 1 - 6) % 13 = 8 by omega, cSegStateAt, cSegS8]
      | _ => cases hstep
    · cases hstep with
      | exec hth _ _ _ _ hexec _ _ _ =>
        have ht : _ = cSegThreadAt hw (cRoundThread hw r) 8 :=
          Option.some.inj ((hthj 8 (by omega)).symm.trans hth)
        subst ht
        cases hexec
        simp only [cStateAt, show ¬ (6 + 13 * r + 8 + 1 < 6) by omega, ↓reduceIte,
          show (6 + 13 * r + 8 + 1 - 6) / 13 = r by omega,
          show (6 + 13 * r + 8 + 1 - 6) % 13 = 9 by omega, cSegStateAt, cSegS9]
      | _ => cases hstep
    · cases hstep with
      | exec hth _ _ _ _ hexec _ _ _ =>
        have ht : _ = cSegThreadAt hw (cRoundThread hw r) 9 :=
          Option.some.inj ((hthj 9 (by omega)).symm.trans hth)
        subst ht
        cases hexec
        simp only [cStateAt, show ¬ (6 + 13 * r + 9 + 1 < 6) by omega, ↓reduceIte,
          show (6 + 13 * r + 9 + 1 - 6) / 13 = r by omega,
          show (6 + 13 * r + 9 + 1 - 6) % 13 = 10 by omega, cSegStateAt, cSegS10]
      | _ => cases hstep
    · cases hstep with
      | exec hth _ _ _ _ hexec _ _ _ =>
        have ht : _ = cSegThreadAt hw (cRoundThread hw r) 10 :=
          Option.some.inj ((hthj 10 (by omega)).symm.trans hth)
        subst ht
        cases hexec
        simp only [cStateAt, show ¬ (6 + 13 * r + 10 + 1 < 6) by omega, ↓reduceIte,
          show (6 + 13 * r + 10 + 1 - 6) / 13 = r by omega,
          show (6 + 13 * r + 10 + 1 - 6) % 13 = 11 by omega, cSegStateAt, cSegS11]
      | _ => cases hstep
    · cases hstep with
      | call hth _ _ _ _ _ _ _ _ _ _ =>
        have ht : _ = cSegThreadAt hw (cRoundThread hw r) 11 :=
          Option.some.inj ((hthj 11 (by omega)).symm.trans hth)
        subst ht
        simp only [cStateAt, show ¬ (6 + 13 * r + 11 + 1 < 6) by omega, ↓reduceIte,
          show (6 + 13 * r + 11 + 1 - 6) / 13 = r by omega,
          show (6 + 13 * r + 11 + 1 - 6) % 13 = 12 by omega, cSegStateAt, cSegS12]
      | _ => cases hstep
    · cases hstep with
      | exec hth _ _ _ _ hexec _ _ _ =>
        have ht : _ = cSegThreadAt hw (cRoundThread hw r) 12 :=
          Option.some.inj ((hthj 12 (by omega)).symm.trans hth)
        subst ht
        cases hexec
        simp only [cStateAt, show ¬ (6 + 13 * r + 12 + 1 < 6) by omega, ↓reduceIte,
          show (6 + 13 * r + 12 + 1 - 6) / 13 = r + 1 by omega,
          show (6 + 13 * r + 12 + 1 - 6) % 13 = 0 by omega, cSegStateAt, cRoundState,
          cSegS12, cSegT11]
        rfl
      | _ => cases hstep

/-- A step of `p_sessB`'s infinite trace from its state lands in the next
    state there (the step forms are forced). -/
theorem bStepAt_result_unique {M : CodeModel} {hw : S.SHw}
    (hfB : M.srules.forms p_sessB = [p_sessB])
    (htB : M.srules.template p_sessB = Session.sessTemplate) :
    ∀ i (s' : S.SState), S.SStep (M.simage p_sessB).code S.genericOs hw
      (bStateAt hw i) (bEvAt hw i) s' → s' = bStateAt hw (i + 1) := by
  intro i s' hstep
  obtain ⟨r, j, hj, rfl⟩ : ∃ r j, j < 13 ∧ i = 13 * r + j :=
    ⟨i / 13, i % 13, Nat.mod_lt _ (by omega), by omega⟩
  have hd : (13 * r + j) / 13 = r := by omega
  have hm : (13 * r + j) % 13 = j := by omega
  simp only [bStateAt, bEvAt, hd, hm] at hstep
  have hthj := bSeg_threads (hw := hw) (bRoundState_threads hw r) (bRoundThread_inv hw r)
  interval_cases j
  · cases hstep with
    | exec hth _ _ _ _ hexec _ _ _ =>
      have ht : _ = bSegThreadAt hw (bRoundThread hw r) 0 :=
        Option.some.inj ((hthj 0 (by omega)).symm.trans hth)
      subst ht
      cases hexec
      simp only [bStateAt, show (13 * r + 0 + 1) / 13 = r by omega,
        show (13 * r + 0 + 1) % 13 = 1 by omega, bSegStateAt]
      rfl
    | _ => cases hstep
  · cases hstep with
    | exec hth _ _ _ _ hexec _ _ _ =>
      have ht : _ = bSegThreadAt hw (bRoundThread hw r) 1 :=
        Option.some.inj ((hthj 1 (by omega)).symm.trans hth)
      subst ht
      cases hexec
      simp only [bStateAt, show (13 * r + 1 + 1) / 13 = r by omega,
        show (13 * r + 1 + 1) % 13 = 2 by omega, bSegStateAt]
      rfl
    | _ => cases hstep
  · cases hstep with
    | wait hth _ _ _ _ _ =>
      have ht : _ = bSegThreadAt hw (bRoundThread hw r) 2 :=
        Option.some.inj ((hthj 2 (by omega)).symm.trans hth)
      subst ht
      simp only [bStateAt, show (13 * r + 2 + 1) / 13 = r by omega,
        show (13 * r + 2 + 1) % 13 = 3 by omega, bSegStateAt, bSegT2w]
      rfl
    | _ => cases hstep
  · cases hstep with
    | outsideOffer hth _ _ _ =>
      have ht : _ = bSegThreadAt hw (bRoundThread hw r) 3 :=
        Option.some.inj ((hthj 3 (by omega)).symm.trans hth)
      subst ht
      have hrax3 : (bSegThreadAt hw (bRoundThread hw r) 3).reg .rax = 0 := by
        have h := (bSegThreadAt_regs (hw := hw) (bRoundThread_inv hw r) 3 (by omega)).1
        simpa using h
      simp only [bStateAt, show (13 * r + 3 + 1) / 13 = r by omega,
        show (13 * r + 3 + 1) % 13 = 4 by omega, bSegStateAt, bSegS4offer, hrax3]
    | _ => cases hstep
  · cases hstep with
    | call hth _ _ _ _ _ _ _ _ _ _ =>
      have ht : _ = bSegThreadAt hw (bRoundThread hw r) 4 :=
        Option.some.inj ((hthj 4 (by omega)).symm.trans hth)
      subst ht
      simp only [bStateAt, show (13 * r + 4 + 1) / 13 = r by omega,
        show (13 * r + 4 + 1) % 13 = 5 by omega, bSegStateAt, bSegS5]
    | _ => cases hstep
  · cases hstep with
    | exec hth _ _ _ _ hexec _ _ _ =>
      have ht : _ = bSegThreadAt hw (bRoundThread hw r) 5 :=
        Option.some.inj ((hthj 5 (by omega)).symm.trans hth)
      subst ht
      cases hexec
      simp only [bStateAt, show (13 * r + 5 + 1) / 13 = r by omega,
        show (13 * r + 5 + 1) % 13 = 6 by omega, bSegStateAt, bSegS6]
    | _ => cases hstep
  · cases hstep with
    | exec hth _ _ _ _ hexec _ _ _ =>
      have ht : _ = bSegThreadAt hw (bRoundThread hw r) 6 :=
        Option.some.inj ((hthj 6 (by omega)).symm.trans hth)
      subst ht
      cases hexec
      simp only [bStateAt, show (13 * r + 6 + 1) / 13 = r by omega,
        show (13 * r + 6 + 1) % 13 = 7 by omega, bSegStateAt, bSegS7]
    | _ => cases hstep
  · cases hstep with
    | exec hth _ _ _ _ hexec _ _ _ =>
      have ht : _ = bSegThreadAt hw (bRoundThread hw r) 7 :=
        Option.some.inj ((hthj 7 (by omega)).symm.trans hth)
      subst ht
      cases hexec
      simp only [bStateAt, show (13 * r + 7 + 1) / 13 = r by omega,
        show (13 * r + 7 + 1) % 13 = 8 by omega, bSegStateAt, bSegS8]
    | _ => cases hstep
  · cases hstep with
    | exec hth _ _ _ _ hexec _ _ _ =>
      have ht : _ = bSegThreadAt hw (bRoundThread hw r) 8 :=
        Option.some.inj ((hthj 8 (by omega)).symm.trans hth)
      subst ht
      cases hexec
      simp only [bStateAt, show (13 * r + 8 + 1) / 13 = r by omega,
        show (13 * r + 8 + 1) % 13 = 9 by omega, bSegStateAt, bSegS9]
    | _ => cases hstep
  · cases hstep with
    | exec hth _ _ _ _ hexec _ _ _ =>
      have ht : _ = bSegThreadAt hw (bRoundThread hw r) 9 :=
        Option.some.inj ((hthj 9 (by omega)).symm.trans hth)
      subst ht
      cases hexec
      simp only [bStateAt, show (13 * r + 9 + 1) / 13 = r by omega,
        show (13 * r + 9 + 1) % 13 = 10 by omega, bSegStateAt, bSegS10]
    | _ => cases hstep
  · cases hstep with
    | exec hth _ _ _ _ hexec _ _ _ =>
      have ht : _ = bSegThreadAt hw (bRoundThread hw r) 10 :=
        Option.some.inj ((hthj 10 (by omega)).symm.trans hth)
      subst ht
      cases hexec
      simp only [bStateAt, show (13 * r + 10 + 1) / 13 = r by omega,
        show (13 * r + 10 + 1) % 13 = 11 by omega, bSegStateAt, bSegS11]
    | _ => cases hstep
  · cases hstep with
    | call hth _ _ _ _ _ _ _ _ _ _ =>
      have ht : _ = bSegThreadAt hw (bRoundThread hw r) 11 :=
        Option.some.inj ((hthj 11 (by omega)).symm.trans hth)
      subst ht
      simp only [bStateAt, show (13 * r + 11 + 1) / 13 = r by omega,
        show (13 * r + 11 + 1) % 13 = 12 by omega, bSegStateAt, bSegS12]
    | _ => cases hstep
  · cases hstep with
    | exec hth _ _ _ _ hexec _ _ _ =>
      have ht : _ = bSegThreadAt hw (bRoundThread hw r) 12 :=
        Option.some.inj ((hthj 12 (by omega)).symm.trans hth)
      subst ht
      cases hexec
      simp only [bStateAt, show (13 * r + 12 + 1) / 13 = r + 1 by omega,
        show (13 * r + 12 + 1) % 13 = 0 by omega, bSegStateAt, bRoundState, bSegS12,
        bSegT11]
      rfl
    | _ => cases hstep

/-- The end state of a run of a prefix of `p_sessC`'s infinite trace is forced. -/
theorem cPref_end_unique {M : CodeModel} {hw : S.SHw}
    (hfC : M.srules.forms p_sessC = [p_sessC])
    (htC : M.srules.template p_sessC = sessCTemplate) :
    ∀ n (s : S.SState), S.SRun (M.simage p_sessC) S.genericOs hw cS0 (cPref hw n) s →
      s = cStateAt hw n := by
  intro n
  induction n with
  | zero =>
    intro s h
    cases h
    rfl
  | succ n ih =>
    intro s h
    rw [cPref_succ] at h
    obtain ⟨s1, h1, h2⟩ := srun_append_inv h
    have hs1 : s1 = cStateAt hw n := ih s1 h1
    subst hs1
    cases h2 with
    | cons hstep _ =>
      exact cStepAt_result_unique hfC htC n s hstep

/-- The end state of a run of a prefix of `p_sessB`'s infinite trace is forced. -/
theorem bPref_end_unique {M : CodeModel} {hw : S.SHw}
    (hfB : M.srules.forms p_sessB = [p_sessB])
    (htB : M.srules.template p_sessB = Session.sessTemplate) :
    ∀ n (s : S.SState), S.SRun (M.simage p_sessB) S.genericOs hw cS0 (bPref hw n) s →
      s = bStateAt hw n := by
  intro n
  induction n with
  | zero =>
    intro s h
    cases h
    rfl
  | succ n ih =>
    intro s h
    rw [bPref_succ] at h
    obtain ⟨s1, h1, h2⟩ := srun_append_inv h
    have hs1 : s1 = bStateAt hw n := ih s1 h1
    subst hs1
    cases h2 with
    | cons hstep _ =>
      exact bStepAt_result_unique hfB htB n s hstep

end Gabbro.Core.Goal.M1.Session2
