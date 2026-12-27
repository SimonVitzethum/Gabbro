module

public import Core.Trusted.Platform.S.Contract
public import Core.Trusted.Platform.S.Legs
public import Core.Trusted.Platform.S.Machine
public import Core.Trusted.Platform.S.System
import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.Platform.S.Satisfiable.SatisfiableSteps

/- The single-step satisfiability witnesses (`exec_erfuellbar` on), split out of `Platform.S.Satisfiable`
   so that file stays below the size guard; the trace witnesses before them stand in `SatisfiableSteps`. -/

@[expose] public section

namespace Gabbro.Core.S

/-- Satisfiable: an architecture step of an unblocked thread runs (`SStep.exec`, `blocked = false`). -/
theorem exec_erfuellbar : ∃ s e s', SStep (fun _ => some (.cmp .rax .rax)) genericOs shwZero s e s' ∧
    e = .exec 0 0 := by
  have hstep : ∃ s', SStep (fun _ => some (.cmp .rax .rax)) genericOs shwZero (SState.start genericOs)
      (.exec 0 0) s' := ⟨_, @SStep.exec (fun _ => some (.cmp .rax .rax)) genericOs shwZero (SState.start genericOs) 0 (Thread.start genericOs.startRegs genericOs.startFlags) _ (.cmp .rax .rax) _ rfl rfl rfl rfl rfl (Exec.cmp .rax .rax)
        (fun n h => by change (none : Option Nat) = some n at h; cases h)
        (by intro h; cases h)
        (by intro _ _ _ h; cases h) List.not_mem_nil⟩
  obtain ⟨s', hs'⟩ := hstep
  exact ⟨SState.start genericOs, .exec 0 0, s', hs', rfl⟩

/-- Satisfiable: `movRI` runs transiently in a real step of S (`SStep.spec`, script `[.exec]`). -/
theorem transient_movRI_erfuellbar : ∃ s s' obs,
    SStep (fun _ => some (.movRI .rax 5)) genericOs shwZero s (.spec 0 [.exec] obs) s' ∧
      (SInstr.movRI .rax 5).encodable = true ∧ 5 < 2 ^ 64 := by
  refine ⟨SState.start genericOs,
    { (SState.start genericOs) with quot := (lastQuot [(2, 5, 0)]).getD (SState.start genericOs).quot },
    [(2, 5, 0)], ?_, ?_, Nat.le_of_ble_eq_true rfl⟩
  · refine SStep.spec rfl rfl rfl ?_ List.not_mem_nil
    exact Or.inl (Transient.exec (code := fun _ => some (.movRI .rax 5)) (hw := shwZero)
      (samp := (SState.start genericOs).sampleOf shwZero 0) (start := (SState.start genericOs).starts)
      (t := Thread.start genericOs.startRegs genericOs.startFlags) (m := (SState.start genericOs).mem)
      (i := .movRI .rax 5) rfl (by simp only [SInstr.encodable, decide_eq_true_eq]; exact Nat.le_of_ble_eq_true rfl)
      (fun h => by cases h) (fun h => by cases h)
      (Exec.movRI .rax 5) rfl (Transient.stop _ _))
  · simp only [SInstr.encodable, decide_eq_true_eq]
    exact Nat.le_of_ble_eq_true rfl

/-- Satisfiable: a faulting division ends every thread (`SStep.trap`: the whole program ends), with every
    register and the flags cleared, as `Erasure` demands at a trap. -/
theorem trap_erfuellbar : ∃ s s', SStep (fun a => if a = 0 then some (.div .rax) else none) genericOs
    shwZero s (.trap 0) s' ∧ ∀ j t, s'.threads j = some t → t.done = true ∧ t.buf = [] ∧
      (∀ r, r ≠ .rsp → t.reg r = 0) ∧ t.flags = cmpFlags 0 0 := by
  refine ⟨SState.start genericOs, _, SStep.trap rfl rfl rfl rfl (fun h => h.1 rfl) List.not_mem_nil, ?_⟩
  · intro j t hj
    change ((SState.start genericOs).threads j).map (fun u => { u with done := true, buf := if j = 0 then [] else u.buf, reg := fun _ => 0, flags := cmpFlags 0 0 }) = some t at hj
    cases h : (SState.start genericOs).threads j with
    | none => rw [h] at hj; cases hj
    | some u =>
      have hj0 : j = 0 := by
        by_contra hj0
        change (if j = 0 then some (Thread.start genericOs.startRegs genericOs.startFlags) else none) = some u at h
        rw [if_neg hj0] at h; cases h
      rw [h, Option.map_some] at hj
      injection hj with hj'
      rw [← hj']
      refine ⟨rfl, by show (if j = 0 then ([] : List Pending) else u.buf) = []; rw [if_pos hj0], ?_, rfl⟩
      intro r hr
      rfl

/-- Satisfiable: a session walk on S is existential: from state `0` the second of two transitions on the
    same question may continue the walk, and a complete session comes back to `0`. -/
theorem sessionWalks_erfuellbar :
    SessionWalks [(0, false, 0, 1), (0, false, 0, 2)] 0 [(false, 0)] 2 ∧
    SessionWalks [(0, false, 0, 1), (1, true, 0, 0)] 0 [(false, 0), (true, 0)] 0 :=
  ⟨.step (List.mem_cons_of_mem _ List.mem_cons_self) (.nil 2),
    .step List.mem_cons_self (.step (List.mem_cons_of_mem _ List.mem_cons_self) (.nil 0))⟩

/-- Satisfiable: `Erasure` holds on a one-step trap trace from the start state: the trap drains the only
    thread's buffer, every buffer is empty in the end state, no secret was stored before the trap, and the
    `rsp` and quotient taints after it are zero. -/
theorem erasureTrap_erfuellbar : ∃ (s s' : SState),
    SStep (fun a => if a = 0 then some (.div .rax) else none) genericOs shwZero s (.trap 0) s' ∧
    Erasure [(s, SEv.trap 0)] witImg s' := by
  refine ⟨SState.start genericOs, _, SStep.trap rfl rfl rfl rfl (fun h => h.1 rfl) List.not_mem_nil,
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro f base c size label hf
    match f, hf with
    | 0, hf => rcases hf with ⟨_, hf⟩ | hf | hf <;> cases hf
    | f + 1, hf => rcases hf with ⟨_, hf⟩ | hf | hf <;> cases hf
  · intro f base c size label hf
    match f, hf with
    | 0, hf => cases hf
    | f + 1, hf => cases hf
  · intro i st k n args r ps htr
    match i, htr with
    | 0, htr => cases htr
    | i + 1, htr => cases htr
  · intro i k kt st htr
    cases i with
    | succ n =>
      rw [List.getElem?_cons_succ, List.getElem?_nil] at htr
      cases htr
    | zero =>
      cases htr
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t ht
        change (none : Option Thread) = some t at ht
        cases ht
      · intro t _ ht
        change ((SState.start genericOs).threads k).map (fun u => { u with done := true, buf := if k = 0 then [] else u.buf, reg := fun _ => 0, flags := cmpFlags 0 0 }) = some t at ht
        cases h : (SState.start genericOs).threads k with
        | none => rw [h] at ht; cases ht
        | some u =>
          have hk0 : k = 0 := by
            by_contra hk0
            change (if k = 0 then some (Thread.start genericOs.startRegs genericOs.startFlags)
              else none) = some u at h
            rw [if_neg hk0] at h; cases h
          rw [h, Option.map_some] at ht
          injection ht with ht'
          rw [← ht']
          refine ⟨?_, rfl, fun _ => ?_⟩
          · intro r hr
            rfl
          · show (if k = 0 then ([] : List Pending) else u.buf) = []
            rw [if_pos hk0]
      · intro j t ht
        change ((SState.start genericOs).threads j).map (fun u => { u with done := true, buf := if j = 0 then [] else u.buf, reg := fun _ => 0, flags := cmpFlags 0 0 }) = some t at ht
        cases h : (SState.start genericOs).threads j with
        | none => rw [h] at ht; cases ht
        | some u =>
          have hj0 : j = 0 := by
            by_contra hj0
            change (if j = 0 then some (Thread.start genericOs.startRegs genericOs.startFlags)
              else none) = some u at h
            rw [if_neg hj0] at h; cases h
          rw [h, Option.map_some] at ht
          injection ht with ht'
          rw [← ht']
          show (if j = 0 then ([] : List Pending) else u.buf) = []
          rw [if_pos hj0]
      · intro w _ _ hw
        exact absurd hw (Nat.not_lt_zero w)
      · have h0 : (STrace.taint [(SState.start genericOs, SEv.trap 0)] witImg (0 + 1)).reg k .rsp = 0 := rfl
        simp only [LFlows, h0]
        rfl
      · have h0 : (STrace.taint [(SState.start genericOs, SEv.trap 0)] witImg (0 + 1)).quot = 0 := rfl
        simp only [LFlows, h0]
        rfl
  · intro i k d' hthread hop
    cases i with
    | succ n =>
      change (none : Option Nat) = some k at hthread
      cases hthread
    | zero =>
      have hop0 : STrace.op [(SState.start genericOs, SEv.trap 0)] witImg 0 = none := rfl
      rw [hop0] at hop
      cases hop

/-- Satisfiable: a line-crossing locked instruction traps under split-lock detection. -/
theorem splitTrap_erfuellbar : ∃ s s', SStep
    (fun a => if a = 0 then some (.locked .xchg ⟨.rax, 60⟩ .rax) else none) genericOs
    { shwZero with splitDetect := true } s (.trap 0) s' := by
  exact ⟨SState.start genericOs, _, SStep.splitTrap rfl rfl rfl rfl rfl rfl (by decide) List.not_mem_nil⟩

/-- Satisfiable: the answer to a call unblocks its caller (`callState` sets `blocked := false`), so a
    further blocking call waits again. -/
theorem blocked_callState_erfuellbar (os : Os) (hw : SHw) (s : SState) (t : Thread) (r : Nat)
    (ps : List Pending) :
    ((callState os hw s 0 t r ps).threads 0).map Thread.blocked = some false := rfl

/-- Satisfiable: an outside write unblocks nobody (it releases no waiting thread). -/
theorem outside_blocked_erfuellbar : ∃ s s', SStep (fun _ => none) genericOs shwZero s (.outside 0 0 7) s' ∧
    ∀ j, (s'.threads j).map Thread.blocked = (s.threads j).map Thread.blocked := by
  exact ⟨SState.start genericOs, _, SStep.outside (by omega), fun j => rfl⟩

/-- Satisfiable: a fixed mapping is recorded in `mapped` like a host-chosen one, and a mapping call
    drains the caller's buffered stores before zeroing the fresh range (a buffered store into the fresh
    range does not show past the nulling; one outside it lands). -/
theorem mapped_erfuellbar : ∃ t, t.reg .rax = 5 ∧
    (callState genericOs shwZero (SState.start genericOs) 0 t (2 ^ 32) []).mapped = [(2 ^ 32, 4096)] ∧
    (callState genericOs shwZero (SState.start genericOs) 0 t (2 ^ 32) []).mem (2 ^ 32) = 0 ∧
    (callState genericOs shwZero (SState.start genericOs) 0 t (2 ^ 32) []).mem 0 = 9 ∧
    ((callState genericOs shwZero (SState.start genericOs) 0 t (2 ^ 32) []).threads 0).map Thread.buf =
      some [] := by
  refine ⟨{ (((Thread.start (fun _ => 0)
      ⟨false, false, false, false, false, false⟩).set .rax 5).set .rdi (2 ^ 32)).set .rsi
      4096 with buf := [⟨0, [9]⟩, ⟨2 ^ 32, [7]⟩] }, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

end Gabbro.Core.S
