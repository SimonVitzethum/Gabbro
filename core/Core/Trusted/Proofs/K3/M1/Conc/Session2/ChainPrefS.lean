module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.ChainSegBS
public import Core.Trusted.Proofs.K3.M1.Conc.Session2.Arith13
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
      ⟨(i - 6) / 13, (i - 6) % 13, Nat.mod_lt _ (by omega),
        eq6_add_div_mod (not_lt.mp hi)⟩
    simp only [cEvAt, not_lt6_add, ↓reduceIte, div13_sub6 hj, mod13_sub6 hj]
    interval_cases j <;>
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
    ⟨i / 13, i % 13, Nat.mod_lt _ (by omega), (Nat.div_add_mod i 13).symm⟩
  simp only [bEvAt, div13_add hj, mod13_add hj]
  interval_cases j <;>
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
      List.getElem?_eq_none_iff.mpr (by rw [cPref_length]; exact not_lt.mp hc)
    rw [hnone] at hi
    cases hi
  rw [cPref_getElem hin] at hi
  have h2 : cEvAt hw i = S.SEv.crash :=
    congrArg Prod.snd (Option.some.inj hi)
  exact cEvAt_ne_crash hw i h2

/-- No step of a prefix of `p_sessB`'s infinite trace is a crash. -/
theorem bPref_no_crash (hw : S.SHw) : ∀ (n i : Nat) (s : S.SState),
    (bPref hw n)[i]? ≠ some (s, S.SEv.crash) := by
  intro n i s hi
  have hin : i < n := by
    by_contra hc
    have hnone : (bPref hw n)[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [bPref_length]; exact not_lt.mp hc)
    rw [hnone] at hi
    cases hi
  rw [bPref_getElem hin] at hi
  have h2 : bEvAt hw i = S.SEv.crash := congrArg Prod.snd (Option.some.inj hi)
  exact bEvAt_ne_crash hw i h2

/-- A prefix of `p_sessC`'s infinite trace keeps every window. -/
theorem cPref_outsideKeeps {img : S.SImage} {hw : S.SHw} (n : Nat) :
    S.OutsideKeeps (cPref hw n) img hw hw.confined := by
  refine ⟨fun i s p a v hi => ?_, fun i s p a hi => ?_⟩
  · have hin : i < n := by
      by_contra hc
      have hnone : (cPref hw n)[i]? = none :=
        List.getElem?_eq_none_iff.mpr (by rw [cPref_length]; exact not_lt.mp hc)
      rw [hnone] at hi
      cases hi
    rw [cPref_getElem hin] at hi
    exact absurd (congrArg Prod.snd (Option.some.inj hi)) (cEvAt_ne_outside hw i p a v)
  · have hin : i < n := by
      by_contra hc
      have hnone : (cPref hw n)[i]? = none :=
        List.getElem?_eq_none_iff.mpr (by rw [cPref_length]; exact not_lt.mp hc)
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
        List.getElem?_eq_none_iff.mpr (by rw [bPref_length]; exact not_lt.mp hc)
      rw [hnone] at hi
      cases hi
    rw [bPref_getElem hin] at hi
    exact absurd (congrArg Prod.snd (Option.some.inj hi)) (bEvAt_ne_outside hw i p a v)
  · have hin : i < n := by
      by_contra hc
      have hnone : (bPref hw n)[i]? = none :=
        List.getElem?_eq_none_iff.mpr (by rw [bPref_length]; exact not_lt.mp hc)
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
        cT0_facts.2.2.2.1 (by rw [cT0_facts.1]; exact hc0) (by simp only [cS5, cS4, cS3, cS2, cS1, cS0, stepState, S.callState, S.SState.stopped, S.genericOs, S.SState.start, S.Thread.next, S.Thread.set, S.word, ↓reduceIte, List.map_nil, List.not_mem_nil, not_false_eq_true, show (1 : Nat) % S.wordMod = 1 from Nat.mod_eq_of_lt (by rw [S.wordMod]; omega), show ¬ ((1 : Nat) % S.wordMod = 8) from by rw [Nat.mod_eq_of_lt (show (1 : Nat) < S.wordMod by rw [S.wordMod]; omega)]; omega])
    · show S.SStep (M.simage p_sessC).code S.genericOs hw cS1 (.exec 0 1) cS2
      exact step_exec_movRI hbuf (by omega) (cS_threads0 hw).1 cT1_facts.2.1
        cT1_facts.2.2.1 cT1_facts.2.2.2 (by rw [cT1_facts.1]; exact hc1) (by simp only [cS5, cS4, cS3, cS2, cS1, cS0, stepState, S.callState, S.SState.stopped, S.genericOs, S.SState.start, S.Thread.next, S.Thread.set, S.word, ↓reduceIte, List.map_nil, List.not_mem_nil, not_false_eq_true, show (1 : Nat) % S.wordMod = 1 from Nat.mod_eq_of_lt (by rw [S.wordMod]; omega), show ¬ ((1 : Nat) % S.wordMod = 8) from by rw [Nat.mod_eq_of_lt (show (1 : Nat) < S.wordMod by rw [S.wordMod]; omega)]; omega])
    · show S.SStep (M.simage p_sessC).code S.genericOs hw cS2 (.exec 0 2) cS3
      exact step_exec_movRI hbuf (by omega) (cS_threads0 hw).2.1 cT2_facts.2.1
        cT2_facts.2.2.1 cT2_facts.2.2.2 (by rw [cT2_facts.1]; exact hc2) (by simp only [cS5, cS4, cS3, cS2, cS1, cS0, stepState, S.callState, S.SState.stopped, S.genericOs, S.SState.start, S.Thread.next, S.Thread.set, S.word, ↓reduceIte, List.map_nil, List.not_mem_nil, not_false_eq_true, show (1 : Nat) % S.wordMod = 1 from Nat.mod_eq_of_lt (by rw [S.wordMod]; omega), show ¬ ((1 : Nat) % S.wordMod = 8) from by rw [Nat.mod_eq_of_lt (show (1 : Nat) < S.wordMod by rw [S.wordMod]; omega)]; omega])
    · show S.SStep (M.simage p_sessC).code S.genericOs hw cS3 (.exec 0 3) cS4
      exact step_exec_movRI hbuf (by omega) (cS_threads0 hw).2.2.1 cT3_facts.2.1
        cT3_facts.2.2.1 cT3_facts.2.2.2 (by rw [cT3_facts.1]; exact hc3) (by simp only [cS5, cS4, cS3, cS2, cS1, cS0, stepState, S.callState, S.SState.stopped, S.genericOs, S.SState.start, S.Thread.next, S.Thread.set, S.word, ↓reduceIte, List.map_nil, List.not_mem_nil, not_false_eq_true, show (1 : Nat) % S.wordMod = 1 from Nat.mod_eq_of_lt (by rw [S.wordMod]; omega), show ¬ ((1 : Nat) % S.wordMod = 8) from by rw [Nat.mod_eq_of_lt (show (1 : Nat) < S.wordMod by rw [S.wordMod]; omega)]; omega])
    · show S.SStep (M.simage p_sessC).code S.genericOs hw cS4 (.exec 0 4) cS5
      exact step_exec_movRI hbuf (by omega) (cS_threads0 hw).2.2.2.1 cT4_facts.2.1
        cT4_facts.2.2.1 cT4_facts.2.2.2 (by rw [cT4_facts.1]; exact hc4) (by simp only [cS5, cS4, cS3, cS2, cS1, cS0, stepState, S.callState, S.SState.stopped, S.genericOs, S.SState.start, S.Thread.next, S.Thread.set, S.word, ↓reduceIte, List.map_nil, List.not_mem_nil, not_false_eq_true, show (1 : Nat) % S.wordMod = 1 from Nat.mod_eq_of_lt (by rw [S.wordMod]; omega), show ¬ ((1 : Nat) % S.wordMod = 8) from by rw [Nat.mod_eq_of_lt (show (1 : Nat) < S.wordMod by rw [S.wordMod]; omega)]; omega])
    · show S.SStep (M.simage p_sessC).code S.genericOs hw cS5
        (.call 0 (cT5.reg .rax) cT5.args 0 []) (cS6 hw)
      exact step_call_out hbuf (cS_threads0 hw).2.2.2.2.1 cT5_facts.2.1
        (by rw [cT5_facts.1]; exact hc5) cT5_facts.2.2.2.2.1 cT5_facts.2.2.2.2.2.1
        cT5_facts.2.2.2.2.2.2.1 cT5_facts.2.2.2.2.2.2.2.1 cT5_facts.2.2.2.1 (by simp only [cS5, cS4, cS3, cS2, cS1, cS0, stepState, S.callState, S.SState.stopped, S.genericOs, S.SState.start, S.Thread.next, S.Thread.set, S.word, ↓reduceIte, List.map_nil, List.not_mem_nil, not_false_eq_true, show (1 : Nat) % S.wordMod = 1 from Nat.mod_eq_of_lt (by rw [S.wordMod]; omega), show ¬ ((1 : Nat) % S.wordMod = 8) from by rw [Nat.mod_eq_of_lt (show (1 : Nat) < S.wordMod by rw [S.wordMod]; omega)]; omega])
  have hroundstop : ∀ r, (cRoundState hw r).stopping = [] := by
    intro r
    induction r with
    | zero =>
      simp only [cRoundState, cS6, cS5, cS4, cS3, cS2, cS1, cS0, cT5, stepState, S.callState,
        S.SState.stopped, S.genericOs, S.SState.start, S.Thread.next, S.Thread.set, S.word,
        ↓reduceIte, List.map_nil, List.not_mem_nil, not_false_eq_true,
        show ¬ ((1 : Nat) % S.wordMod = 8) from by
          rw [Nat.mod_eq_of_lt (show (1 : Nat) < S.wordMod by rw [S.wordMod]; omega)]; omega,
        show ¬ ((1 : Nat) = 8) from by omega,
        show (1 : Nat) % S.wordMod = 1 from
          Nat.mod_eq_of_lt (by rw [S.wordMod]; omega)]
    | succ r ih =>
      show (cSegStateAt hw (cRoundState hw r) (cRoundThread hw r) 13).stopping = []
      rw [cSegStateAt_stopping (cRoundThread_inv hw r) 13 (by omega), ih]
  · obtain ⟨r, j, hj, rfl⟩ : ∃ r j, j < 13 ∧ i = 6 + 13 * r + j :=
      ⟨(i - 6) / 13, (i - 6) % 13, Nat.mod_lt _ (by omega),
        eq6_add_div_mod (not_lt.mp hi)⟩
    have hseg := cSeg_step hbuf hfC htC (cRoundState_threads hw r) (cRoundThread_inv hw r)
      (by rw [hroundstop r]; exact List.not_mem_nil) j hj
    by_cases hj12 : j < 12
    · simp only [cStateAt, cEvAt, not_lt6_add, not_lt6_add1, ↓reduceIte,
        div13_sub6 hj, mod13_sub6 hj, div13_sub6_add1 r j hj12, mod13_sub6_add1 r j hj12]
      exact hseg
    · have hj12' : j = 12 :=
        le_antisymm (Nat.le_of_lt_succ hj) (not_lt.mp hj12)
      subst hj12'
      simp only [cStateAt, cEvAt, not_lt6_add, not_lt6_add1, ↓reduceIte,
        div13_sub6 hj, mod13_sub6 hj, div13_sub6_12, mod13_sub6_12]
      exact hseg

/-- Each step of `p_sessB`'s infinite trace is a step on S. -/
theorem bStepAt_spec {M : CodeModel} {hw : S.SHw} (hbuf : hw.bufLimit = some 0)
    (hfB : M.srules.forms p_sessB = [p_sessB])
    (htB : M.srules.template p_sessB = Session.sessTemplate) :
    ∀ i, S.SStep (M.simage p_sessB).code S.genericOs hw
      (bStateAt hw i) (bEvAt hw i) (bStateAt hw (i + 1)) := by
  intro i
  obtain ⟨r, j, hj, rfl⟩ : ∃ r j, j < 13 ∧ i = 13 * r + j :=
    ⟨i / 13, i % 13, Nat.mod_lt _ (by omega), (Nat.div_add_mod i 13).symm⟩
  have hroundstopB : ∀ r, (bRoundState hw r).stopping = [] := by
    intro r
    induction r with
    | zero =>
      simp only [bRoundState, cS0, S.SState.start, List.map_nil, List.not_mem_nil, not_false_eq_true]
    | succ r ih =>
      show (bSegStateAt hw (bRoundState hw r) (bRoundThread hw r) 13).stopping = []
      rw [bSegStateAt_stopping (bRoundThread_inv hw r) 13 (by omega), ih]
  have hseg := bSeg_step hbuf hfB htB (bRoundState_threads hw r) (bRoundThread_inv hw r)
    (by rw [hroundstopB r]; exact List.not_mem_nil) j hj
  by_cases hj12 : j < 12
  · simp only [bStateAt, bEvAt, div13_add hj, mod13_add hj, div13_add1 r j hj12,
      mod13_add1 r j hj12]
    exact hseg
  · have hj12' : j = 12 :=
      le_antisymm (Nat.le_of_lt_succ hj) (not_lt.mp hj12)
    subst hj12'
    simp only [bStateAt, bEvAt, div13_add hj, mod13_add hj, div13_12, mod13_12]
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

end Gabbro.Core.Goal.M1.Session2
