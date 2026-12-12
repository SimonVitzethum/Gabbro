module

public import Core.Trusted.Platform.S.Contract
public import Core.Trusted.Platform.S.Legs
public import Core.Trusted.Platform.S.Machine

@[expose] public section

namespace Gabbro.Core.S

/-- Satisfiable: `Disjoint` (its layout clause: every slot has width `8`) holds on the empty trace, for
    every image. -/
theorem disjoint_erfuellbar (img : SImage) : Disjoint [] img := by
  refine ⟨?_, ?_, ?_⟩
  · intro c b s l h
    obtain ⟨k, p, ly, hh⟩ := h
    have hop : STrace.op [] img c = none := rfl
    rw [hop] at hh; cases hh
  · intro c b s l k p ly hh
    have hop : STrace.op [] img c = none := rfl
    rw [hop] at hh; cases hh
  · intro i c c' b s l b' s' l' hlive _ _ _ _ _
    obtain ⟨base, size, label, halloc, -, -, -⟩ := hlive
    obtain ⟨k, p, ly, hh⟩ := halloc
    have hop : STrace.op [] img c = none := rfl
    rw [hop] at hh; cases hh

/-- Satisfiable: `MemSafe` (including its trap clause: no step is a trap) holds on the empty trace,
    for every image. -/
theorem memSafe_erfuellbar (img : SImage) : MemSafe [] img := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c base size label s e k t _ htr
    rw [List.getElem?_nil] at htr; cases htr
  · intro c base size label b n halloc
    obtain ⟨k, p, ly, hh⟩ := halloc
    have hop : STrace.op [] img c = none := rfl
    rw [hop] at hh; cases hh
  · intro c c' b n size l k p ly size' l' k' p' ly' _ _ h1
    have hop : STrace.op [] img c = none := rfl
    rw [hop] at h1; cases h1
  · intro i j s s' k k' n n' args args' r r' ps ps' a len a' len' _ _ hi
    rw [List.getElem?_nil] at hi; cases hi
  · intro i s k n args r ps a len b m hi
    rw [List.getElem?_nil] at hi; cases hi
  · intro i a hacc
    have hacc0 : STrace.access [] img i = none := rfl
    rw [hacc0] at hacc; cases hacc
  · intro i s k n args r ps a len hi
    rw [List.getElem?_nil] at hi; cases hi
  · intro i s k a hi
    rw [List.getElem?_nil] at hi; cases hi
  · intro f k b _ hend
    have hop : STrace.op [] img f = none := rfl
    rcases hend with ⟨r, hh⟩ | hh <;> rw [hop] at hh <;> cases hh
  · intro i s k htr
    rw [List.getElem?_nil] at htr; cases htr

/-- Satisfiable: an architecture step of an unblocked thread runs (`SStep.exec`, `blocked = false`). -/
theorem exec_erfuellbar : ∃ s e s', SStep (fun _ => some (.cmp .rax .rax)) genericOs shwZero s e s' ∧
    e = .exec 0 0 := by
  have hstep : ∃ s', SStep (fun _ => some (.cmp .rax .rax)) genericOs shwZero (SState.start genericOs)
      (.exec 0 0) s' := ⟨_, @SStep.exec (fun _ => some (.cmp .rax .rax)) genericOs shwZero (SState.start genericOs) 0 (Thread.start genericOs.startRegs genericOs.startFlags) _ (.cmp .rax .rax) _ rfl rfl rfl rfl rfl (Exec.cmp .rax .rax)
        (fun n h => by change (none : Option Nat) = some n at h; cases h)
        (by rintro (h | ⟨o, r, h⟩ | ⟨o, r, h⟩) <;> cases h)
        (by intro o r h; rcases h with h | h <;> cases h)⟩
  obtain ⟨s', hs'⟩ := hstep
  exact ⟨SState.start genericOs, .exec 0 0, s', hs', rfl⟩

/-- Satisfiable: `movRI` with a 64-bit immediate is encodable and runs transiently (`Transient.exec`
    demands `encodable` too). -/
theorem transient_movRI_erfuellbar : ∃ obs, Transient (fun _ => some (.movRI .rax 0)) shwZero
    (fun _ _ => none) 0 (Thread.start (fun _ => 0) ⟨false, false, false, 0⟩) (fun _ => 0) [.exec] obs := by
  refine ⟨[], ?_⟩
  exact Transient.exec rfl rfl (fun h => by cases h) (fun h => by cases h) (fun d k a h => by cases h)
    (Exec.movRI .rax 0) (Transient.stop _ _)

/-- Satisfiable: a faulting division ends every thread (`SStep.trap`: the whole program ends). -/
theorem trap_erfuellbar : ∃ s s', SStep (fun a => if a = 0 then some (.div .rax) else none) genericOs
    shwZero s (.trap 0) s' ∧ ∀ j t, s'.threads j = some t → t.done = true := by
  refine ⟨SState.start genericOs, _, SStep.trap rfl rfl rfl rfl (fun h => h.1 rfl), ?_⟩
  · intro j t hj
    change ((SState.start genericOs).threads j).map (fun u => { u with done := true, buf := [] }) = some t at hj
    cases h : (SState.start genericOs).threads j with
    | none => rw [h] at hj; cases hj
    | some u =>
      rw [h, Option.map_some] at hj
      injection hj with hj'
      rw [← hj']

/-- Satisfiable: a locked instruction crossing a cache line traps (`SStep.splitTrap`, step `.trap 0`). -/
theorem splitTrap_erfuellbar : ∃ s s', SStep
    (fun a => if a = 0 then some (.xchg ⟨.rax, 60⟩ .rax) else none) genericOs shwZero s (.trap 0) s' := by
  exact ⟨SState.start genericOs, _, SStep.splitTrap rfl rfl rfl (Or.inl rfl) (by decide)⟩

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
  refine ⟨{ (((Thread.start (fun _ => 0) ⟨false, false, false, 0⟩).set .rax 5).set .rdi (2 ^ 32)).set .rsi
      4096 with buf := [⟨0, [9]⟩, ⟨2 ^ 32, [7]⟩] }, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

end Gabbro.Core.S
