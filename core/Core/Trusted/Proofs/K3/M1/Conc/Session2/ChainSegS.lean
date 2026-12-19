module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.PairS
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The loop segment of `p_sessC` on S (assignment K3-W5 r4, NV:161): the
  thirteen-step loop round (input segment, payload move, output segment,
  jump back to the input segment) from any start state/thread satisfying
  its loop-start invariant, plus generic S step/run lemmas. The `p_sessB`
  segment is in `ChainSegBS.lean`; the rounds are chained in
  `ChainPrefS.lean` and the schedule is in `ChainS.lean`.
-/

/-- An exec step of a `jmp` instruction of thread `0` on S. -/
theorem step_exec_jmp {img : S.SImage} {hw : S.SHw} (hbuf : hw.bufLimit = some 0)
    {s : S.SState} {t : S.Thread} {target : Nat}
    (hth : s.threads 0 = some t) (hdone : t.done = false) (hblocked : t.blocked = false)
    (hbufT : t.buf = []) (hcode : img.code t.rip = some (.jmp target))
    (hstopn : (0 : Nat) ∉ s.stopping.map Prod.fst) :
    S.SStep img.code S.genericOs hw s (.exec 0 t.rip) (stepState s { t with rip := target }) := by
  have hstep : S.SStep img.code S.genericOs hw s (.exec 0 t.rip)
      ⟨fun j => if j = 0 then some { t with rip := target } else s.threads j, s.mem, s.durable,
       s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping⟩ :=
    S.SStep.exec hth hdone hblocked hcode rfl (S.Exec.jmp target)
      (fun n hn => by
        rw [hbuf] at hn
        injection hn with hn
        subst hn
        show ({ t with rip := target }).buf.length ≤ 1
        simp only [hbufT]
        exact Nat.zero_le _) (fun h => by cases h) (fun o r h => by
        rcases h with h | h <;> cases h) hstopn
  exact hstep

/-- A generic-host call answered `0` or `1` keeps every other thread. -/
theorem callState_threads_ne {hw : S.SHw} {s : S.SState} {t : S.Thread} {r : Nat}
    (hrax : t.reg .rax = 0 ∨ t.reg .rax = 1) {j : Nat} (hj : j ≠ 0) :
    (S.callState S.genericOs hw s 0 t r []).threads j = s.threads j := by
  have hstops : S.genericOs.stops (t.reg .rax) t.args = none := by
    change (if t.reg .rax = 8 then some (t.args.getD 0 0) else none) = none
    rw [if_neg (by omega)]
  have hstop : s.stopped S.genericOs 0 t = none := by
    simp only [S.SState.stopped, hstops]
  have hmaps : S.genericOs.maps (t.reg .rax) t.args r = none := by
    change (if (t.reg .rax = 2 ∨ t.reg .rax = 5 ∧ r = t.args.getD 0 0) ∧
      2 ^ 32 ≤ r ∧ r % 4096 = 0 ∧
      r + t.args.getD (if t.reg .rax = 2 then 0 else 1) 0 ≤ 2 ^ 47
      then some (r, t.args.getD (if t.reg .rax = 2 then 0 else 1) 0) else none) = none
    rw [if_neg (by rintro ⟨h | ⟨h, -⟩, -⟩ <;> omega)]
  have hspawn : S.genericOs.spawn (t.reg .rax) t.args = none := by
    change (if t.reg .rax = 3 then some (t.args.getD 0 0, t.args.getD 1 0) else none) = none
    rw [if_neg (by omega)]
  simp only [S.callState, hstop, hmaps, hspawn, hj, ↓reduceIte, reduceCtorEq, Option.map_none]

/-- Appending one step to a run. -/
theorem srun_append_step {img : S.SImage} {os : S.Os} {hw : S.SHw} {s s1 s2 : S.SState}
    {l : S.STrace} {e : S.SEv}
    (h : S.SRun img os hw s l s1) (hstep : S.SStep img.code os hw s1 e s2) :
    S.SRun img os hw s (l ++ [(s1, e)]) s2 := by
  induction h with
  | nil s =>
    exact S.SRun.cons hstep (S.SRun.nil _)
  | cons hstep1 _ ih =>
    simp only [List.cons_append]
    exact S.SRun.cons hstep1 (ih hstep)

/-- Inverting an appended run. -/
theorem srun_append_inv {img : S.SImage} {os : S.Os} {hw : S.SHw} {s s2 : S.SState}
    {l1 l2 : S.STrace}
    (h : S.SRun img os hw s (l1 ++ l2) s2) :
    ∃ s1, S.SRun img os hw s l1 s1 ∧ S.SRun img os hw s1 l2 s2 := by
  induction l1 generalizing s with
  | nil =>
    exact ⟨s, S.SRun.nil s, h⟩
  | cons a l1 ih =>
    cases h with
    | cons hstep hrest =>
      obtain ⟨s1, h1, h2⟩ := ih hrest
      exact ⟨s1, S.SRun.cons hstep h1, h2⟩

/-- After a step of thread `k`, thread `k` was there before it. -/
theorem sstep_thread_some {code : Nat → Option S.SInstr} {os : S.Os} {hw : S.SHw}
    {s s' : S.SState} {e : S.SEv} (h : S.SStep code os hw s e s') {k : Nat}
    (hk : e.thread = some k) : ∃ t, s.threads k = some t := by
  cases h <;> simp only [S.SEv.thread, Option.some.injEq, reduceCtorEq] at hk <;> subst hk
  · exact ⟨_, ‹_›⟩
  · exact ⟨_, ‹_›⟩
  · exact ⟨_, ‹_›⟩
  · exact ⟨_, ‹_›⟩
  · exact ⟨_, ‹_›⟩
  · exact ⟨_, ‹_›⟩
  · exact ⟨_, ‹_›⟩
  · rename_i x1 x2 x3 x4 x5 x6 x7
    exact ⟨x3, x4⟩

/-- The image code of `p_sessC` at all seventeen template addresses. -/
theorem sessC_simage_code_all17 {M : CodeModel}
    (hf : M.srules.forms p_sessC = [p_sessC])
    (ht : M.srules.template p_sessC = sessCTemplate) :
    (M.simage p_sessC).code 0 = some (.movRI .rdi 0) ∧
    (M.simage p_sessC).code 1 = some (.movRI .rsi 0) ∧
    (M.simage p_sessC).code 2 = some (.movRI .rcx 0) ∧
    (M.simage p_sessC).code 3 = some (.movRI .r8 0) ∧
    (M.simage p_sessC).code 4 = some (.movRI .rax 1) ∧
    (M.simage p_sessC).code 5 = some .syscall ∧
    (M.simage p_sessC).code 6 = some (.movRI .rax 0) ∧
    (M.simage p_sessC).code 7 = some (.movRI .rdi 0) ∧
    (M.simage p_sessC).code 8 = some .syscall ∧
    (M.simage p_sessC).code 9 = some (.movRR .rdx .rax) ∧
    (M.simage p_sessC).code 10 = some (.movRI .rdi 0) ∧
    (M.simage p_sessC).code 11 = some (.movRI .rsi 0) ∧
    (M.simage p_sessC).code 12 = some (.movRI .rcx 0) ∧
    (M.simage p_sessC).code 13 = some (.movRI .r8 0) ∧
    (M.simage p_sessC).code 14 = some (.movRI .rax 1) ∧
    (M.simage p_sessC).code 15 = some .syscall ∧
    (M.simage p_sessC).code 16 = some (.jmp 6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [sessC_simage_code hf ht] <;> rfl

/-! The loop segment of `p_sessC`, from a thread at its input segment `6`. -/

/-- The loop-start invariant of a `p_sessC` thread: at the input segment, live
    and unblocked, buffer empty, the segment registers at `0`. -/
def CLoopThreadInv (t : S.Thread) : Prop :=
  t.rip = 6 ∧ t.done = false ∧ t.blocked = false ∧ t.buf = [] ∧
  t.reg .rax = 0 ∧ t.reg .rdi = 0 ∧ t.reg .rsi = 0 ∧ t.reg .rdx = 0 ∧ t.reg .r8 = 0

/-- The `p_sessC` loop thread after `movRI rax 0`. -/
def cSegT1 (t0 : S.Thread) : S.Thread := (t0.set .rax 0).next

/-- After `movRI rdi 0`, at the input call. -/
def cSegT2 (t0 : S.Thread) : S.Thread := ((cSegT1 t0).set .rdi 0).next

/-- Blocked at the input call, after the wait step. -/
def cSegT2w (t0 : S.Thread) : S.Thread := { cSegT2 t0 with blocked := true }

/-- After the input call (answer `0`). -/
def cSegT3 (hw : S.SHw) (t0 : S.Thread) : S.Thread := callThread hw (cSegT2w t0) 0

/-- After the payload move `movRR rdx rax`. -/
def cSegT4 (hw : S.SHw) (t0 : S.Thread) : S.Thread :=
  ((cSegT3 hw t0).set .rdx ((cSegT3 hw t0).reg .rax)).next

/-- After `movRI rdi 0` of the output segment. -/
def cSegT5 (hw : S.SHw) (t0 : S.Thread) : S.Thread := ((cSegT4 hw t0).set .rdi 0).next

/-- After `movRI rsi 0`. -/
def cSegT6 (hw : S.SHw) (t0 : S.Thread) : S.Thread := ((cSegT5 hw t0).set .rsi 0).next

/-- After `movRI rcx 0`. -/
def cSegT7 (hw : S.SHw) (t0 : S.Thread) : S.Thread := ((cSegT6 hw t0).set .rcx 0).next

/-- After `movRI r8 0`. -/
def cSegT8 (hw : S.SHw) (t0 : S.Thread) : S.Thread := ((cSegT7 hw t0).set .r8 0).next

/-- After `movRI rax 1`, at the output call. -/
def cSegT9 (hw : S.SHw) (t0 : S.Thread) : S.Thread := ((cSegT8 hw t0).set .rax 1).next

/-- After the output call (answer `0`). -/
def cSegT10 (hw : S.SHw) (t0 : S.Thread) : S.Thread := callThread hw (cSegT9 hw t0) 0

/-- After the jump back to the input segment. -/
def cSegT11 (hw : S.SHw) (t0 : S.Thread) : S.Thread := { cSegT10 hw t0 with rip := 6 }

/-- The thread of the `p_sessC` loop segment before step `j`. -/
def cSegThreadAt (hw : S.SHw) (t0 : S.Thread) : Nat → S.Thread
  | 0 => t0
  | 1 => cSegT1 t0
  | 2 => cSegT2 t0
  | 3 => cSegT2w t0
  | 4 => cSegT2w t0
  | 5 => cSegT3 hw t0
  | 6 => cSegT4 hw t0
  | 7 => cSegT5 hw t0
  | 8 => cSegT6 hw t0
  | 9 => cSegT7 hw t0
  | 10 => cSegT8 hw t0
  | 11 => cSegT9 hw t0
  | 12 => cSegT10 hw t0
  | _ => cSegT11 hw t0

/-- The address of the `p_sessC` loop thread before step `j`. -/
def cSegRip : Nat → Nat
  | 0 => 6 | 1 => 7 | 2 => 8 | 3 => 8 | 4 => 8 | 5 => 9 | 6 => 10 | 7 => 11
  | 8 => 12 | 9 => 13 | 10 => 14 | 11 => 15 | 12 => 16 | _ => 6

/-- The `p_sessC` loop state after the offer step, before the input call. -/
def cSegS4offer (s0 : S.SState) (t0 : S.Thread) : S.SState :=
  { stepState (stepState (stepState s0 (cSegT1 t0)) (cSegT2 t0)) (cSegT2w t0) with
    offer := (0, 0) :: (stepState (stepState (stepState s0 (cSegT1 t0)) (cSegT2 t0))
      (cSegT2w t0)).offer }

/-- After the input call. -/
def cSegS5 (hw : S.SHw) (s0 : S.SState) (t0 : S.Thread) : S.SState :=
  S.callState S.genericOs hw (cSegS4offer s0 t0) 0 (cSegT2w t0) 0 []

/-- After the payload move. -/
def cSegS6 (hw : S.SHw) (s0 : S.SState) (t0 : S.Thread) : S.SState :=
  stepState (cSegS5 hw s0 t0) (cSegT4 hw t0)

/-- After `movRI rdi 0` of the output segment. -/
def cSegS7 (hw : S.SHw) (s0 : S.SState) (t0 : S.Thread) : S.SState :=
  stepState (cSegS6 hw s0 t0) (cSegT5 hw t0)

/-- After `movRI rsi 0`. -/
def cSegS8 (hw : S.SHw) (s0 : S.SState) (t0 : S.Thread) : S.SState :=
  stepState (cSegS7 hw s0 t0) (cSegT6 hw t0)

/-- After `movRI rcx 0`. -/
def cSegS9 (hw : S.SHw) (s0 : S.SState) (t0 : S.Thread) : S.SState :=
  stepState (cSegS8 hw s0 t0) (cSegT7 hw t0)

/-- After `movRI r8 0`. -/
def cSegS10 (hw : S.SHw) (s0 : S.SState) (t0 : S.Thread) : S.SState :=
  stepState (cSegS9 hw s0 t0) (cSegT8 hw t0)

/-- After `movRI rax 1`, at the output call. -/
def cSegS11 (hw : S.SHw) (s0 : S.SState) (t0 : S.Thread) : S.SState :=
  stepState (cSegS10 hw s0 t0) (cSegT9 hw t0)

/-- After the output call. -/
def cSegS12 (hw : S.SHw) (s0 : S.SState) (t0 : S.Thread) : S.SState :=
  S.callState S.genericOs hw (cSegS11 hw s0 t0) 0 (cSegT9 hw t0) 0 []

/-- The state of the `p_sessC` loop segment before step `j`, from the start
    state `s0`. -/
def cSegStateAt (hw : S.SHw) (s0 : S.SState) (t0 : S.Thread) : Nat → S.SState
  | 0 => s0
  | 1 => stepState s0 (cSegT1 t0)
  | 2 => stepState (stepState s0 (cSegT1 t0)) (cSegT2 t0)
  | 3 => stepState (stepState (stepState s0 (cSegT1 t0)) (cSegT2 t0)) (cSegT2w t0)
  | 4 => cSegS4offer s0 t0
  | 5 => cSegS5 hw s0 t0
  | 6 => cSegS6 hw s0 t0
  | 7 => cSegS7 hw s0 t0
  | 8 => cSegS8 hw s0 t0
  | 9 => cSegS9 hw s0 t0
  | 10 => cSegS10 hw s0 t0
  | 11 => cSegS11 hw s0 t0
  | 12 => cSegS12 hw s0 t0
  | _ => stepState (cSegS12 hw s0 t0) (cSegT11 hw t0)

/-- The event of step `j` of the `p_sessC` loop segment. -/
def cSegEvAt (hw : S.SHw) (t0 : S.Thread) : Nat → S.SEv
  | 0 => .exec 0 (cSegThreadAt hw t0 0).rip
  | 1 => .exec 0 (cSegThreadAt hw t0 1).rip
  | 2 => .wait 0
  | 3 => .offer 0 ((cSegThreadAt hw t0 3).reg .rax)
  | 4 => .call 0 ((cSegThreadAt hw t0 4).reg .rax) (cSegThreadAt hw t0 4).args 0 []
  | 5 => .exec 0 (cSegThreadAt hw t0 5).rip
  | 6 => .exec 0 (cSegThreadAt hw t0 6).rip
  | 7 => .exec 0 (cSegThreadAt hw t0 7).rip
  | 8 => .exec 0 (cSegThreadAt hw t0 8).rip
  | 9 => .exec 0 (cSegThreadAt hw t0 9).rip
  | 10 => .exec 0 (cSegThreadAt hw t0 10).rip
  | 11 => .call 0 ((cSegThreadAt hw t0 11).reg .rax) (cSegThreadAt hw t0 11).args 0 []
  | 12 => .exec 0 (cSegThreadAt hw t0 12).rip
  | _ => .exec 0 (cSegThreadAt hw t0 13).rip

/-- The address of the `p_sessC` loop thread before each step. -/
theorem cSegThreadAt_rip {hw : S.SHw} {t0 : S.Thread} (h0 : CLoopThreadInv t0) :
    ∀ j, j ≤ 13 → (cSegThreadAt hw t0 j).rip = cSegRip j := by
  obtain ⟨hrip, -, -, -, -, -, -, -, -⟩ := h0
  intro j hj
  interval_cases j <;>
    simp only [cSegThreadAt, cSegT1, cSegT2, cSegT2w, cSegT3, cSegT4, cSegT5, cSegT6,
      cSegT7, cSegT8, cSegT9, cSegT10, cSegT11, cSegRip, callThread, S.Thread.next,
      S.Thread.set, hrip] <;> omega

/-- The finished flag and buffer of the `p_sessC` loop thread. -/
theorem cSegThreadAt_done_buf {hw : S.SHw} {t0 : S.Thread} (h0 : CLoopThreadInv t0) :
    ∀ j, j ≤ 13 → (cSegThreadAt hw t0 j).done = false ∧ (cSegThreadAt hw t0 j).buf = [] := by
  obtain ⟨-, hdone, -, hbuf, hrax, -, -, -, -⟩ := h0
  intro j hj
  interval_cases j <;>
    simp only [cSegThreadAt, cSegT1, cSegT2, cSegT2w, cSegT3, cSegT4, cSegT5, cSegT6,
      cSegT7, cSegT8, cSegT9, cSegT10, cSegT11, callThread, S.Thread.next, S.Thread.set,
      hdone, hbuf, hrax, S.genericOs, S.word, Nat.zero_mod, List.append_nil, true_and,
      and_true, reduceCtorEq, ↓reduceIte] <;> rfl

/-- The blocked flag of the `p_sessC` loop thread away from the wait steps. -/
theorem cSegThreadAt_blocked_false {hw : S.SHw} {t0 : S.Thread} (h0 : CLoopThreadInv t0) :
    ∀ j, j ≤ 13 → j ≠ 3 → j ≠ 4 → (cSegThreadAt hw t0 j).blocked = false := by
  obtain ⟨-, -, hblocked, -, -, -, -, -, -⟩ := h0
  intro j hj h3 h4
  interval_cases j <;>
    simp only [cSegThreadAt, cSegT1, cSegT2, cSegT2w, cSegT3, cSegT4, cSegT5, cSegT6,
      cSegT7, cSegT8, cSegT9, cSegT10, cSegT11, callThread, S.Thread.next, S.Thread.set,
      hblocked] <;> omega

/-- The blocked flag of the `p_sessC` loop thread at the wait and offer steps. -/
theorem cSegThreadAt_blocked_true {hw : S.SHw} {t0 : S.Thread} :
    (cSegThreadAt hw t0 3).blocked = true ∧ (cSegThreadAt hw t0 4).blocked = true :=
  ⟨rfl, rfl⟩

/-- The registers of the `p_sessC` loop thread before each step. -/
theorem cSegThreadAt_regs {hw : S.SHw} {t0 : S.Thread} (h0 : CLoopThreadInv t0) :
    ∀ j, j ≤ 13 → (cSegThreadAt hw t0 j).reg .rax = (if j = 11 then 1 else 0) ∧
      (cSegThreadAt hw t0 j).reg .rdi = 0 ∧ (cSegThreadAt hw t0 j).reg .rsi = 0 ∧
      (cSegThreadAt hw t0 j).reg .rdx = 0 ∧ (cSegThreadAt hw t0 j).reg .r8 = 0 := by
  obtain ⟨-, -, -, -, hrax, hrdi, hrsi, hrdx, hr8⟩ := h0
  have hw1 : S.word 1 = 1 := Nat.mod_eq_of_lt (show (1 : Nat) < 2 ^ 64 by omega)
  intro j hj
  interval_cases j <;>
    simp only [cSegThreadAt, cSegT1, cSegT2, cSegT2w, cSegT3, cSegT4, cSegT5, cSegT6,
      cSegT7, cSegT8, cSegT9, cSegT10, cSegT11, callThread, S.Thread.next, S.Thread.set,
      hrax, hrdi, hrsi, hrdx, hr8, S.word, Nat.zero_mod, hw1, ↓reduceIte, true_and, and_true,
      reduceCtorEq] <;> rfl

/-- Thread `0` of each `p_sessC` loop state is the segment thread. -/
theorem cSeg_threads {hw : S.SHw} {s0 : S.SState} {t0 : S.Thread}
    (hth : s0.threads 0 = some t0) (h0 : CLoopThreadInv t0) :
    ∀ j, j ≤ 13 → (cSegStateAt hw s0 t0 j).threads 0 = some (cSegThreadAt hw t0 j) := by
  intro j hj
  have hrax4 : (cSegThreadAt hw t0 4).reg .rax = 0 := by
    have h := (cSegThreadAt_regs (hw := hw) h0 4 (by omega)).1
    split at h <;> rename_i hc <;> first | exact h | exact absurd hc (by decide)
  have hrax11 : (cSegThreadAt hw t0 11).reg .rax = 1 := by
    have h := (cSegThreadAt_regs (hw := hw) h0 11 (by omega)).1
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

/-- The stopping list is unchanged along the `p_sessC` loop segment: only the two calls of the
    segment signal no thread (the generic host stops only call `8`). -/
theorem cSegStateAt_stopping {hw : S.SHw} {s0 : S.SState} {t0 : S.Thread}
    (h0 : CLoopThreadInv t0) :
    ∀ j, j ≤ 13 → (cSegStateAt hw s0 t0 j).stopping = s0.stopping := by
  have hreg := cSegThreadAt_regs (hw := hw) h0
  have hrax4 : (cSegT2w t0).reg .rax = 0 := (hreg 4 (by omega)).1
  have hrax11 : (cSegT9 hw t0).reg .rax = 1 := by
    show (cSegThreadAt hw t0 11).reg .rax = 1
    simpa only [cSegThreadAt, ↓reduceIte] using (hreg 11 (by omega)).1
  have hword1 : (1 : Nat) % S.wordMod = 1 :=
    Nat.mod_eq_of_lt (by rw [S.wordMod]; omega)
  have h18 : ¬ ((1 : Nat) = 8) := by omega
  have h08 : ¬ ((0 : Nat) = 8) := by omega
  intro j hj
  interval_cases j <;>
    simp only [cSegStateAt, cSegS12, cSegS11, cSegS10, cSegS9, cSegS8, cSegS7, cSegS6, cSegS5,
      cSegS4offer, cSegT9, stepState, S.callState, S.SState.stopped, S.genericOs, S.Thread.next,
      S.Thread.set, S.word, ↓reduceIte, reduceCtorEq, hrax4, hrax11, hword1, Nat.zero_mod, h18, h08]

/-- Each step of the `p_sessC` loop segment is a step on S. -/
theorem cSeg_step {M : CodeModel} {hw : S.SHw} (hbuf : hw.bufLimit = some 0)
    (hfC : M.srules.forms p_sessC = [p_sessC])
    (htC : M.srules.template p_sessC = sessCTemplate)
    {s0 : S.SState} {t0 : S.Thread} (hth : s0.threads 0 = some t0)
    (h0 : CLoopThreadInv t0) (hstop0 : (0 : Nat) ∉ s0.stopping.map Prod.fst) :
    ∀ j, j < 13 → S.SStep (M.simage p_sessC).code S.genericOs hw
      (cSegStateAt hw s0 t0 j) (cSegEvAt hw t0 j) (cSegStateAt hw s0 t0 (j + 1)) := by
  obtain ⟨-, -, -, -, -, -, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16⟩ :=
    sessC_simage_code_all17 hfC htC
  intro j hj
  have hthj := cSeg_threads (hw := hw) hth h0
  have hrip := cSegThreadAt_rip (hw := hw) h0
  have hdonebuf := cSegThreadAt_done_buf (hw := hw) h0
  have hblockedF := cSegThreadAt_blocked_false (hw := hw) h0
  have hreg := cSegThreadAt_regs (hw := hw) h0
  have hrax4 : (cSegT2w t0).reg .rax = 0 := (hreg 4 (by omega)).1
  have hrax11 : (cSegT9 hw t0).reg .rax = 1 := by
    show (cSegThreadAt hw t0 11).reg .rax = 1
    simpa only [cSegThreadAt, ↓reduceIte] using (hreg 11 (by omega)).1
  have hword1 : (1 : Nat) % S.wordMod = 1 :=
    Nat.mod_eq_of_lt (by rw [S.wordMod]; omega)
  have h18 : ¬ ((1 : Nat) = 8) := by omega
  have h08 : ¬ ((0 : Nat) = 8) := by omega
  have hstopping : ∀ j, j < 13 → (cSegStateAt hw s0 t0 j).stopping = s0.stopping := by
    intro j hj
    interval_cases j <;>
      simp only [cSegStateAt, cSegS12, cSegS11, cSegS10, cSegS9, cSegS8, cSegS7, cSegS6, cSegS5,
        cSegS4offer, cSegT9, stepState, S.callState, S.SState.stopped, S.genericOs, S.Thread.next,
        S.Thread.set, S.word, ↓reduceIte, reduceCtorEq, hrax4, hrax11, hword1, Nat.zero_mod, h18, h08]
  interval_cases j
  · exact step_exec_movRI hbuf (by omega) (hthj 0 (by omega)) (hdonebuf 0 (by omega)).1
      (hblockedF 0 (by omega) (by omega) (by omega)) (hdonebuf 0 (by omega)).2
      (by rw [hrip 0 (by omega)]; exact hc6) (by rw [hstopping _ (by omega)]; exact hstop0)
  · exact step_exec_movRI hbuf (by omega) (hthj 1 (by omega)) (hdonebuf 1 (by omega)).1
      (hblockedF 1 (by omega) (by omega) (by omega)) (hdonebuf 1 (by omega)).2
      (by rw [hrip 1 (by omega)]; exact hc7) (by rw [hstopping _ (by omega)]; exact hstop0)
  · exact step_wait (hthj 2 (by omega)) (hdonebuf 2 (by omega)).1
      (hblockedF 2 (by omega) (by omega) (by omega))
      (by convert hc8 using 2
          show (cSegThreadAt hw t0 2).rip = 8
          rw [hrip 2 (by omega)]
          rfl)
      (hreg 2 (by omega)).1 (by rw [hstopping _ (by omega)]; exact hstop0)
  · exact step_offer (hthj 3 (by omega)) (hdonebuf 3 (by omega)).1
      (by rw [hrip 3 (by omega)]; exact hc8)
      (by have h := (hreg 3 (by omega)).1; split at h <;> rename_i hc <;> first | exact h | exact absurd hc (by decide))
      (by rw [hstopping _ (by omega)]; exact hstop0)
  · refine step_call_in hbuf (hthj 4 (by omega)) (hdonebuf 4 (by omega)).1
      cSegThreadAt_blocked_true.2 ?_
      (by rw [hrip 4 (by omega)]; exact hc8)
      (by have h := (hreg 4 (by omega)).1; split at h <;> rename_i hc <;> first | exact h | exact absurd hc (by decide))
      (hdonebuf 4 (by omega)).2 (by rw [hstopping _ (by omega)]; exact hstop0)
    simp only [cSegStateAt, cSegS4offer, List.mem_cons, List.mem_singleton, or_true]
    exact Or.inl True.intro
  · exact step_exec_movRR hbuf (hthj 5 (by omega)) (hdonebuf 5 (by omega)).1
      (hblockedF 5 (by omega) (by omega) (by omega)) (hdonebuf 5 (by omega)).2
      (by rw [hrip 5 (by omega)]; exact hc9) (by rw [hstopping _ (by omega)]; exact hstop0)
  · exact step_exec_movRI hbuf (by omega) (hthj 6 (by omega)) (hdonebuf 6 (by omega)).1
      (hblockedF 6 (by omega) (by omega) (by omega)) (hdonebuf 6 (by omega)).2
      (by rw [hrip 6 (by omega)]; exact hc10) (by rw [hstopping _ (by omega)]; exact hstop0)
  · exact step_exec_movRI hbuf (by omega) (hthj 7 (by omega)) (hdonebuf 7 (by omega)).1
      (hblockedF 7 (by omega) (by omega) (by omega)) (hdonebuf 7 (by omega)).2
      (by rw [hrip 7 (by omega)]; exact hc11) (by rw [hstopping _ (by omega)]; exact hstop0)
  · exact step_exec_movRI hbuf (by omega) (hthj 8 (by omega)) (hdonebuf 8 (by omega)).1
      (hblockedF 8 (by omega) (by omega) (by omega)) (hdonebuf 8 (by omega)).2
      (by rw [hrip 8 (by omega)]; exact hc12) (by rw [hstopping _ (by omega)]; exact hstop0)
  · exact step_exec_movRI hbuf (by omega) (hthj 9 (by omega)) (hdonebuf 9 (by omega)).1
      (hblockedF 9 (by omega) (by omega) (by omega)) (hdonebuf 9 (by omega)).2
      (by rw [hrip 9 (by omega)]; exact hc13) (by rw [hstopping _ (by omega)]; exact hstop0)
  · exact step_exec_movRI hbuf (by omega) (hthj 10 (by omega)) (hdonebuf 10 (by omega)).1
      (hblockedF 10 (by omega) (by omega) (by omega)) (hdonebuf 10 (by omega)).2
      (by rw [hrip 10 (by omega)]; exact hc14) (by rw [hstopping _ (by omega)]; exact hstop0)
  · exact step_call_out hbuf (hthj 11 (by omega)) (hdonebuf 11 (by omega)).1
      (by rw [hrip 11 (by omega)]; exact hc15)
      (by have h := (hreg 11 (by omega)).1;
          split at h <;> rename_i hc <;> first | exact h | exact absurd hc (by decide))
      (hreg 11 (by omega)).2.1 (hreg 11 (by omega)).2.2.1 (hreg 11 (by omega)).2.2.2.2
      (hdonebuf 11 (by omega)).2 (by rw [hstopping _ (by omega)]; exact hstop0)
  · exact step_exec_jmp hbuf (hthj 12 (by omega)) (hdonebuf 12 (by omega)).1
      (hblockedF 12 (by omega) (by omega) (by omega)) (hdonebuf 12 (by omega)).2
      (by rw [hrip 12 (by omega)]; exact hc16) (by rw [hstopping _ (by omega)]; exact hstop0)

end Gabbro.Core.Goal.M1.Session2
