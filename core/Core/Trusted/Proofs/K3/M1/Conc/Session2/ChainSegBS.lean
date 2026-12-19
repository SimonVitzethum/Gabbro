module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.ChainSegS
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The loop segment of `p_sessB` on S (assignment K3-W5 r4, NV:161): the
  thirteen-step round (input segment, payload move, output segment, jump back
  to the head) from any start state/thread satisfying its loop-start
  invariant. The rounds are chained in `ChainPrefS.lean`.
-/

/-- The image code of `p_sessB` at all eleven template addresses. -/
theorem sessB_simage_code_all11 {M : CodeModel}
    (hf : M.srules.forms p_sessB = [p_sessB])
    (ht : M.srules.template p_sessB = Session.sessTemplate) :
    (M.simage p_sessB).code 0 = some (.movRI .rax 0) ∧
    (M.simage p_sessB).code 1 = some (.movRI .rdi 0) ∧
    (M.simage p_sessB).code 2 = some .syscall ∧
    (M.simage p_sessB).code 3 = some (.movRR .rdx .rax) ∧
    (M.simage p_sessB).code 4 = some (.movRI .rdi 0) ∧
    (M.simage p_sessB).code 5 = some (.movRI .rsi 0) ∧
    (M.simage p_sessB).code 6 = some (.movRI .rcx 0) ∧
    (M.simage p_sessB).code 7 = some (.movRI .r8 0) ∧
    (M.simage p_sessB).code 8 = some (.movRI .rax 1) ∧
    (M.simage p_sessB).code 9 = some .syscall ∧
    (M.simage p_sessB).code 10 = some (.jmp 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [Session.sess_simage_code hf ht] <;> rfl

/-- The loop-start invariant of a `p_sessB` thread: at the segment head, live
    and unblocked, buffer empty, the segment registers at `0`. -/
def BLoopThreadInv (t : S.Thread) : Prop :=
  t.rip = 0 ∧ t.done = false ∧ t.blocked = false ∧ t.buf = [] ∧
  t.reg .rax = 0 ∧ t.reg .rdi = 0 ∧ t.reg .rsi = 0 ∧ t.reg .rdx = 0 ∧ t.reg .r8 = 0

/-- The `p_sessB` loop thread after `movRI rax 0`. -/
def bSegT1 (t0 : S.Thread) : S.Thread := (t0.set .rax 0).next

/-- After `movRI rdi 0`, at the input call. -/
def bSegT2 (t0 : S.Thread) : S.Thread := ((bSegT1 t0).set .rdi 0).next

/-- Blocked at the input call, after the wait step. -/
def bSegT2w (t0 : S.Thread) : S.Thread := { bSegT2 t0 with blocked := true }

/-- After the input call (answer `0`). -/
def bSegT3 (hw : S.SHw) (t0 : S.Thread) : S.Thread := callThread hw (bSegT2w t0) 0

/-- After the payload move `movRR rdx rax`. -/
def bSegT4 (hw : S.SHw) (t0 : S.Thread) : S.Thread :=
  ((bSegT3 hw t0).set .rdx ((bSegT3 hw t0).reg .rax)).next

/-- After `movRI rdi 0` of the output segment. -/
def bSegT5 (hw : S.SHw) (t0 : S.Thread) : S.Thread := ((bSegT4 hw t0).set .rdi 0).next

/-- After `movRI rsi 0`. -/
def bSegT6 (hw : S.SHw) (t0 : S.Thread) : S.Thread := ((bSegT5 hw t0).set .rsi 0).next

/-- After `movRI rcx 0`. -/
def bSegT7 (hw : S.SHw) (t0 : S.Thread) : S.Thread := ((bSegT6 hw t0).set .rcx 0).next

/-- After `movRI r8 0`. -/
def bSegT8 (hw : S.SHw) (t0 : S.Thread) : S.Thread := ((bSegT7 hw t0).set .r8 0).next

/-- After `movRI rax 1`, at the output call. -/
def bSegT9 (hw : S.SHw) (t0 : S.Thread) : S.Thread := ((bSegT8 hw t0).set .rax 1).next

/-- After the output call (answer `0`). -/
def bSegT10 (hw : S.SHw) (t0 : S.Thread) : S.Thread := callThread hw (bSegT9 hw t0) 0

/-- After the jump back to the segment head. -/
def bSegT11 (hw : S.SHw) (t0 : S.Thread) : S.Thread := { bSegT10 hw t0 with rip := 0 }

/-- The thread of the `p_sessB` loop segment before step `j`. -/
def bSegThreadAt (hw : S.SHw) (t0 : S.Thread) : Nat → S.Thread
  | 0 => t0
  | 1 => bSegT1 t0
  | 2 => bSegT2 t0
  | 3 => bSegT2w t0
  | 4 => bSegT2w t0
  | 5 => bSegT3 hw t0
  | 6 => bSegT4 hw t0
  | 7 => bSegT5 hw t0
  | 8 => bSegT6 hw t0
  | 9 => bSegT7 hw t0
  | 10 => bSegT8 hw t0
  | 11 => bSegT9 hw t0
  | 12 => bSegT10 hw t0
  | _ => bSegT11 hw t0

/-- The address of the `p_sessB` loop thread before step `j`. -/
def bSegRip : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 2 | 5 => 3 | 6 => 4 | 7 => 5
  | 8 => 6 | 9 => 7 | 10 => 8 | 11 => 9 | 12 => 10 | _ => 0

/-- The `p_sessB` loop state after the offer step, before the input call. -/
def bSegS4offer (s0 : S.SState) (t0 : S.Thread) : S.SState :=
  { stepState (stepState (stepState s0 (bSegT1 t0)) (bSegT2 t0)) (bSegT2w t0) with
    offer := (0, 0) :: (stepState (stepState (stepState s0 (bSegT1 t0)) (bSegT2 t0))
      (bSegT2w t0)).offer }

/-- After the input call. -/
def bSegS5 (hw : S.SHw) (s0 : S.SState) (t0 : S.Thread) : S.SState :=
  S.callState S.genericOs hw (bSegS4offer s0 t0) 0 (bSegT2w t0) 0 []

/-- After the payload move. -/
def bSegS6 (hw : S.SHw) (s0 : S.SState) (t0 : S.Thread) : S.SState :=
  stepState (bSegS5 hw s0 t0) (bSegT4 hw t0)

/-- After `movRI rdi 0` of the output segment. -/
def bSegS7 (hw : S.SHw) (s0 : S.SState) (t0 : S.Thread) : S.SState :=
  stepState (bSegS6 hw s0 t0) (bSegT5 hw t0)

/-- After `movRI rsi 0`. -/
def bSegS8 (hw : S.SHw) (s0 : S.SState) (t0 : S.Thread) : S.SState :=
  stepState (bSegS7 hw s0 t0) (bSegT6 hw t0)

/-- After `movRI rcx 0`. -/
def bSegS9 (hw : S.SHw) (s0 : S.SState) (t0 : S.Thread) : S.SState :=
  stepState (bSegS8 hw s0 t0) (bSegT7 hw t0)

/-- After `movRI r8 0`. -/
def bSegS10 (hw : S.SHw) (s0 : S.SState) (t0 : S.Thread) : S.SState :=
  stepState (bSegS9 hw s0 t0) (bSegT8 hw t0)

/-- After `movRI rax 1`, at the output call. -/
def bSegS11 (hw : S.SHw) (s0 : S.SState) (t0 : S.Thread) : S.SState :=
  stepState (bSegS10 hw s0 t0) (bSegT9 hw t0)

/-- After the output call. -/
def bSegS12 (hw : S.SHw) (s0 : S.SState) (t0 : S.Thread) : S.SState :=
  S.callState S.genericOs hw (bSegS11 hw s0 t0) 0 (bSegT9 hw t0) 0 []

/-- The state of the `p_sessB` loop segment before step `j`, from the start
    state `s0`. -/
def bSegStateAt (hw : S.SHw) (s0 : S.SState) (t0 : S.Thread) : Nat → S.SState
  | 0 => s0
  | 1 => stepState s0 (bSegT1 t0)
  | 2 => stepState (stepState s0 (bSegT1 t0)) (bSegT2 t0)
  | 3 => stepState (stepState (stepState s0 (bSegT1 t0)) (bSegT2 t0)) (bSegT2w t0)
  | 4 => bSegS4offer s0 t0
  | 5 => bSegS5 hw s0 t0
  | 6 => bSegS6 hw s0 t0
  | 7 => bSegS7 hw s0 t0
  | 8 => bSegS8 hw s0 t0
  | 9 => bSegS9 hw s0 t0
  | 10 => bSegS10 hw s0 t0
  | 11 => bSegS11 hw s0 t0
  | 12 => bSegS12 hw s0 t0
  | _ => stepState (bSegS12 hw s0 t0) (bSegT11 hw t0)

/-- The event of step `j` of the `p_sessB` loop segment. -/
def bSegEvAt (hw : S.SHw) (t0 : S.Thread) : Nat → S.SEv
  | 0 => .exec 0 (bSegThreadAt hw t0 0).rip
  | 1 => .exec 0 (bSegThreadAt hw t0 1).rip
  | 2 => .wait 0
  | 3 => .offer 0 ((bSegThreadAt hw t0 3).reg .rax)
  | 4 => .call 0 ((bSegThreadAt hw t0 4).reg .rax) (bSegThreadAt hw t0 4).args 0 []
  | 5 => .exec 0 (bSegThreadAt hw t0 5).rip
  | 6 => .exec 0 (bSegThreadAt hw t0 6).rip
  | 7 => .exec 0 (bSegThreadAt hw t0 7).rip
  | 8 => .exec 0 (bSegThreadAt hw t0 8).rip
  | 9 => .exec 0 (bSegThreadAt hw t0 9).rip
  | 10 => .exec 0 (bSegThreadAt hw t0 10).rip
  | 11 => .call 0 ((bSegThreadAt hw t0 11).reg .rax) (bSegThreadAt hw t0 11).args 0 []
  | 12 => .exec 0 (bSegThreadAt hw t0 12).rip
  | _ => .exec 0 (bSegThreadAt hw t0 13).rip

/-- The address of the `p_sessB` loop thread before each step. -/
theorem bSegThreadAt_rip {hw : S.SHw} {t0 : S.Thread} (h0 : BLoopThreadInv t0) :
    ∀ j, j ≤ 13 → (bSegThreadAt hw t0 j).rip = bSegRip j := by
  obtain ⟨hrip, -, -, -, -, -, -, -, -⟩ := h0
  intro j hj
  interval_cases j <;>
    simp only [bSegThreadAt, bSegT1, bSegT2, bSegT2w, bSegT3, bSegT4, bSegT5, bSegT6,
      bSegT7, bSegT8, bSegT9, bSegT10, bSegT11, bSegRip, callThread, S.Thread.next,
      S.Thread.set, hrip] <;> omega

/-- The finished flag and buffer of the `p_sessB` loop thread. -/
theorem bSegThreadAt_done_buf {hw : S.SHw} {t0 : S.Thread} (h0 : BLoopThreadInv t0) :
    ∀ j, j ≤ 13 → (bSegThreadAt hw t0 j).done = false ∧ (bSegThreadAt hw t0 j).buf = [] := by
  obtain ⟨-, hdone, -, hbuf, hrax, -, -, -, -⟩ := h0
  intro j hj
  interval_cases j <;>
    simp only [bSegThreadAt, bSegT1, bSegT2, bSegT2w, bSegT3, bSegT4, bSegT5, bSegT6,
      bSegT7, bSegT8, bSegT9, bSegT10, bSegT11, callThread, S.Thread.next, S.Thread.set,
      hdone, hbuf, hrax, S.genericOs, S.word, Nat.zero_mod, List.append_nil, true_and,
      and_true, reduceCtorEq, ↓reduceIte] <;> rfl

/-- The blocked flag of the `p_sessB` loop thread away from the wait steps. -/
theorem bSegThreadAt_blocked_false {hw : S.SHw} {t0 : S.Thread} (h0 : BLoopThreadInv t0) :
    ∀ j, j ≤ 13 → j ≠ 3 → j ≠ 4 → (bSegThreadAt hw t0 j).blocked = false := by
  obtain ⟨-, -, hblocked, -, -, -, -, -, -⟩ := h0
  intro j hj h3 h4
  interval_cases j <;>
    simp only [bSegThreadAt, bSegT1, bSegT2, bSegT2w, bSegT3, bSegT4, bSegT5, bSegT6,
      bSegT7, bSegT8, bSegT9, bSegT10, bSegT11, callThread, S.Thread.next, S.Thread.set,
      hblocked] <;> omega

/-- The blocked flag of the `p_sessB` loop thread at the wait and offer steps. -/
theorem bSegThreadAt_blocked_true {hw : S.SHw} {t0 : S.Thread} :
    (bSegThreadAt hw t0 3).blocked = true ∧ (bSegThreadAt hw t0 4).blocked = true :=
  ⟨rfl, rfl⟩

/-- The registers of the `p_sessB` loop thread before each step. -/
theorem bSegThreadAt_regs {hw : S.SHw} {t0 : S.Thread} (h0 : BLoopThreadInv t0) :
    ∀ j, j ≤ 13 → (bSegThreadAt hw t0 j).reg .rax = (if j = 11 then 1 else 0) ∧
      (bSegThreadAt hw t0 j).reg .rdi = 0 ∧ (bSegThreadAt hw t0 j).reg .rsi = 0 ∧
      (bSegThreadAt hw t0 j).reg .rdx = 0 ∧ (bSegThreadAt hw t0 j).reg .r8 = 0 := by
  obtain ⟨-, -, -, -, hrax, hrdi, hrsi, hrdx, hr8⟩ := h0
  have hw1 : S.word 1 = 1 := Nat.mod_eq_of_lt (show (1 : Nat) < 2 ^ 64 by omega)
  intro j hj
  interval_cases j <;>
    simp only [bSegThreadAt, bSegT1, bSegT2, bSegT2w, bSegT3, bSegT4, bSegT5, bSegT6,
      bSegT7, bSegT8, bSegT9, bSegT10, bSegT11, callThread, S.Thread.next, S.Thread.set,
      hrax, hrdi, hrsi, hrdx, hr8, S.word, Nat.zero_mod, hw1, ↓reduceIte, true_and, and_true,
      reduceCtorEq] <;> rfl

/-- Thread `0` of each `p_sessB` loop state is the segment thread. -/
theorem bSeg_threads {hw : S.SHw} {s0 : S.SState} {t0 : S.Thread}
    (hth : s0.threads 0 = some t0) (h0 : BLoopThreadInv t0) :
    ∀ j, j ≤ 13 → (bSegStateAt hw s0 t0 j).threads 0 = some (bSegThreadAt hw t0 j) := by
  intro j hj
  have hrax4 : (bSegThreadAt hw t0 4).reg .rax = 0 := by
    have h := (bSegThreadAt_regs (hw := hw) h0 4 (by omega)).1
    split at h <;> rename_i hc <;> first | exact h | exact absurd hc (by decide)
  have hrax11 : (bSegThreadAt hw t0 11).reg .rax = 1 := by
    have h := (bSegThreadAt_regs (hw := hw) h0 11 (by omega)).1
    split at h <;> rename_i hc <;> first | exact h | exact absurd hc (by decide)
  interval_cases j
  · exact hth
  · rfl
  · rfl
  · rfl
  · rfl
  · exact callState_threads0 (Or.inl hrax4)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact callState_threads0 (Or.inr hrax11)
  · rfl

/-- The stopping list is unchanged along the `p_sessB` loop segment: only the two calls of the
    segment signal no thread (the generic host stops only call `8`). -/
theorem bSegStateAt_stopping {hw : S.SHw} {s0 : S.SState} {t0 : S.Thread}
    (h0 : BLoopThreadInv t0) :
    ∀ j, j ≤ 13 → (bSegStateAt hw s0 t0 j).stopping = s0.stopping := by
  have hreg := bSegThreadAt_regs (hw := hw) h0
  have hrax4 : (bSegT2w t0).reg .rax = 0 := (hreg 4 (by omega)).1
  have hrax11 : (bSegT9 hw t0).reg .rax = 1 := by
    show (bSegThreadAt hw t0 11).reg .rax = 1
    simpa only [bSegThreadAt, ↓reduceIte] using (hreg 11 (by omega)).1
  have hword1 : (1 : Nat) % S.wordMod = 1 :=
    Nat.mod_eq_of_lt (by rw [S.wordMod]; omega)
  have h18 : ¬ ((1 : Nat) = 8) := by omega
  have h08 : ¬ ((0 : Nat) = 8) := by omega
  intro j hj
  interval_cases j <;>
    simp only [bSegStateAt, bSegS12, bSegS11, bSegS10, bSegS9, bSegS8, bSegS7, bSegS6, bSegS5,
      bSegS4offer, bSegT9, stepState, S.callState, S.SState.stopped, S.genericOs, S.Thread.next,
      S.Thread.set, S.word, ↓reduceIte, reduceCtorEq, hrax4, hrax11, hword1, Nat.zero_mod, h18,
      h08]

/-- Each step of the `p_sessB` loop segment is a step on S. -/
theorem bSeg_step {M : CodeModel} {hw : S.SHw} (hbuf : hw.bufLimit = some 0)
    (hfB : M.srules.forms p_sessB = [p_sessB])
    (htB : M.srules.template p_sessB = Session.sessTemplate)
    {s0 : S.SState} {t0 : S.Thread} (hth : s0.threads 0 = some t0)
    (h0 : BLoopThreadInv t0) (hstop0 : (0 : Nat) ∉ s0.stopping.map Prod.fst) :
    ∀ j, j < 13 → S.SStep (M.simage p_sessB).code S.genericOs hw
      (bSegStateAt hw s0 t0 j) (bSegEvAt hw t0 j) (bSegStateAt hw s0 t0 (j + 1)) := by
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10⟩ :=
    sessB_simage_code_all11 hfB htB
  intro j hj
  have hthj := bSeg_threads (hw := hw) hth h0
  have hrip := bSegThreadAt_rip (hw := hw) h0
  have hdonebuf := bSegThreadAt_done_buf (hw := hw) h0
  have hblockedF := bSegThreadAt_blocked_false (hw := hw) h0
  have hreg := bSegThreadAt_regs (hw := hw) h0
  have hrax4 : (bSegT2w t0).reg .rax = 0 := (hreg 4 (by omega)).1
  have hrax11 : (bSegT9 hw t0).reg .rax = 1 := by
    show (bSegThreadAt hw t0 11).reg .rax = 1
    simpa only [bSegThreadAt, ↓reduceIte] using (hreg 11 (by omega)).1
  have hword1 : (1 : Nat) % S.wordMod = 1 :=
    Nat.mod_eq_of_lt (by rw [S.wordMod]; omega)
  have h18 : ¬ ((1 : Nat) = 8) := by omega
  have h08 : ¬ ((0 : Nat) = 8) := by omega
  have hstopping : ∀ j, j < 13 → (bSegStateAt hw s0 t0 j).stopping = s0.stopping := by
    intro j hj
    interval_cases j <;>
      simp only [bSegStateAt, bSegS12, bSegS11, bSegS10, bSegS9, bSegS8, bSegS7, bSegS6, bSegS5,
        bSegS4offer, bSegT9, stepState, S.callState, S.SState.stopped, S.genericOs, S.Thread.next,
        S.Thread.set, S.word, ↓reduceIte, reduceCtorEq, hrax4, hrax11, hword1, Nat.zero_mod, h18,
        h08]
  interval_cases j
  · exact step_exec_movRI hbuf (by omega) (hthj 0 (by omega)) (hdonebuf 0 (by omega)).1
      (hblockedF 0 (by omega) (by omega) (by omega)) (hdonebuf 0 (by omega)).2
      (by rw [hrip 0 (by omega)]; exact hc0) (by rw [hstopping _ (by omega)]; exact hstop0)
  · exact step_exec_movRI hbuf (by omega) (hthj 1 (by omega)) (hdonebuf 1 (by omega)).1
      (hblockedF 1 (by omega) (by omega) (by omega)) (hdonebuf 1 (by omega)).2
      (by rw [hrip 1 (by omega)]; exact hc1) (by rw [hstopping _ (by omega)]; exact hstop0)
  · exact step_wait (hthj 2 (by omega)) (hdonebuf 2 (by omega)).1
      (hblockedF 2 (by omega) (by omega) (by omega))
      (by convert hc2 using 2
          show (bSegThreadAt hw t0 2).rip = 2
          rw [hrip 2 (by omega)]
          rfl)
      (hreg 2 (by omega)).1 (by rw [hstopping _ (by omega)]; exact hstop0)
  · exact step_offer (hthj 3 (by omega)) (hdonebuf 3 (by omega)).1
      (by rw [hrip 3 (by omega)]; exact hc2)
      (by have h := (hreg 3 (by omega)).1; split at h <;> rename_i hc <;> first | exact h | exact absurd hc (by decide))
      (by rw [hstopping _ (by omega)]; exact hstop0)
  · refine step_call_in hbuf (hthj 4 (by omega)) (hdonebuf 4 (by omega)).1
      bSegThreadAt_blocked_true.2 ?_
      (by rw [hrip 4 (by omega)]; exact hc2)
      (by have h := (hreg 4 (by omega)).1; split at h <;> rename_i hc <;> first | exact h | exact absurd hc (by decide))
      (hdonebuf 4 (by omega)).2 (by rw [hstopping _ (by omega)]; exact hstop0)
    simp only [bSegStateAt, bSegS4offer, List.mem_cons, List.mem_singleton, or_true]
    exact Or.inl True.intro
  · exact step_exec_movRR hbuf (hthj 5 (by omega)) (hdonebuf 5 (by omega)).1
      (hblockedF 5 (by omega) (by omega) (by omega)) (hdonebuf 5 (by omega)).2
      (by rw [hrip 5 (by omega)]; exact hc3) (by rw [hstopping _ (by omega)]; exact hstop0)
  · exact step_exec_movRI hbuf (by omega) (hthj 6 (by omega)) (hdonebuf 6 (by omega)).1
      (hblockedF 6 (by omega) (by omega) (by omega)) (hdonebuf 6 (by omega)).2
      (by rw [hrip 6 (by omega)]; exact hc4) (by rw [hstopping _ (by omega)]; exact hstop0)
  · exact step_exec_movRI hbuf (by omega) (hthj 7 (by omega)) (hdonebuf 7 (by omega)).1
      (hblockedF 7 (by omega) (by omega) (by omega)) (hdonebuf 7 (by omega)).2
      (by rw [hrip 7 (by omega)]; exact hc5) (by rw [hstopping _ (by omega)]; exact hstop0)
  · exact step_exec_movRI hbuf (by omega) (hthj 8 (by omega)) (hdonebuf 8 (by omega)).1
      (hblockedF 8 (by omega) (by omega) (by omega)) (hdonebuf 8 (by omega)).2
      (by rw [hrip 8 (by omega)]; exact hc6) (by rw [hstopping _ (by omega)]; exact hstop0)
  · exact step_exec_movRI hbuf (by omega) (hthj 9 (by omega)) (hdonebuf 9 (by omega)).1
      (hblockedF 9 (by omega) (by omega) (by omega)) (hdonebuf 9 (by omega)).2
      (by rw [hrip 9 (by omega)]; exact hc7) (by rw [hstopping _ (by omega)]; exact hstop0)
  · exact step_exec_movRI hbuf (by omega) (hthj 10 (by omega)) (hdonebuf 10 (by omega)).1
      (hblockedF 10 (by omega) (by omega) (by omega)) (hdonebuf 10 (by omega)).2
      (by rw [hrip 10 (by omega)]; exact hc8) (by rw [hstopping _ (by omega)]; exact hstop0)
  · exact step_call_out hbuf (hthj 11 (by omega)) (hdonebuf 11 (by omega)).1
      (by rw [hrip 11 (by omega)]; exact hc9)
      (by have h := (hreg 11 (by omega)).1;
          split at h <;> rename_i hc <;> first | exact h | exact absurd hc (by decide))
      (hreg 11 (by omega)).2.1 (hreg 11 (by omega)).2.2.1 (hreg 11 (by omega)).2.2.2.2
      (hdonebuf 11 (by omega)).2 (by rw [hstopping _ (by omega)]; exact hstop0)
  · exact step_exec_jmp hbuf (hthj 12 (by omega)) (hdonebuf 12 (by omega)).1
      (hblockedF 12 (by omega) (by omega) (by omega)) (hdonebuf 12 (by omega)).2
      (by rw [hrip 12 (by omega)]; exact hc10) (by rw [hstopping _ (by omega)]; exact hstop0)

end Gabbro.Core.Goal.M1.Session2
