module

public import Core.Trusted.Axiomatic.Thread.Exec
public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Proofs.Memory.Order.OnB

/-
  Who queues a write of a device: only a context outside the program. Such a context is never spawned and is not
  context `0`, so the clauses of `ErasesOrdered` about queued writes, which ask for a context of the program, speak of
  no execution of an accepted program.
-/

public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Whether an event queues a write of a device. -/
def queues : Ev → Bool
  | .devWrite _ _ => true
  | _ => false

/-- A thread queues no write of a device. -/
theorem thread_queues_none {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {t : TCtl} {evs : List (Nat × Ev)}
    (h : Thread x code hw c t evs) : ∀ p ∈ evs, queues p.2 = false := by
  have one : ∀ {i : Nat} {e : Ev} {l : List (Nat × Ev)}, queues e = false → (∀ p ∈ l, queues p.2 = false) →
      ∀ p ∈ (i, e) :: l, queues p.2 = false := fun h1 h2 p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h1
    · exact h2 p hp
  have two : ∀ {l l' : List (Nat × Ev)}, (∀ p ∈ l, queues p.2 = false) → (∀ p ∈ l', queues p.2 = false) →
      ∀ p ∈ l ++ l', queues p.2 = false := fun h1 h2 p hp => (List.mem_append.mp hp).elim (h1 p) (h2 p)
  have mild : ∀ {l : List (Nat × Ev)} {a : Ev} {b : Nat × Ev → Ev},
      (∀ p ∈ l, (∃ m, p.2 = .recv c m) ∨ p.2 = a ∨ p.2 = b p) → queues a = false → (∀ p, queues (b p) = false) →
      ∀ p ∈ l, queues p.2 = false := fun h ha hb p hp => by
    rcases h p hp with ⟨m, h2⟩ | h2 | h2
    · rw [h2]
      rfl
    · rw [h2]
      exact ha
    · rw [h2]
      exact hb p
  induction h with
  | done t => exact fun p hp => nomatch hp
  | silent _ _ _ _ _ _ _ _ _ ih => exact ih
  | emit _ _ _ _ hem _ _ _ ih => exact one (by cases hem <;> rfl) ih
  | tick _ _ _ ih | touch _ _ _ ih | glitch _ _ _ ih | undSet _ _ _ ih => exact one rfl ih
  | spec _ _ _ _ _ _ _ ih => exact one rfl ih
  | stop _ _ _ _ hend => exact one rfl (mild hend.1 rfl fun _ => rfl)
  | stopCrash _ _ _ _ hend _ _ ih => exact one rfl (two (mild hend.1 rfl fun _ => rfl) (one rfl ih))
  | answer _ ih | resetDev _ ih => exact one rfl ih
  | crash _ _ ih | crashWarm _ _ ih => exact one rfl ih
  | stopResetDev _ _ _ _ hend _ ih => exact one rfl (two (mild hend.1 rfl fun _ => rfl) (one rfl ih))
  | stopCrashWarm _ _ _ _ hend _ _ ih => exact one rfl (two (mild hend.1 rfl fun _ => rfl) (one rfl ih))
  | glitchPc _ _ _ _ ih => exact one rfl ih

variable {code : Code} {hw : Hw} {outside device : Ctx → Bool} {clearance : Ctx → Nat} {dom0 : Ctx → Nat}
  {t0 : Ctx → TCtl} {img ua0 : Nat → Nat} {x : Execution}

/-- A queued write of a device comes from a context outside the program. -/
theorem devWrite_outside (hx : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x) {i : Nat}
    {h : Handle} {e : Event} (hi : x.event i = some (.devWrite h e)) : outside e.ctx = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hc, -⟩ := hx
  obtain ⟨evs, h1, h2, -⟩ := hc e.ctx
  cases ho : outside e.ctx with
  | true => rfl
  | false =>
    exact Bool.noConfusion (thread_queues_none (h2 ho).1 _ (h1.1 i _ hi (.inl ⟨rfl, rfl⟩)))

/-- The context of a queued write of a device is none of the program, where context `0` is one and the program starts
    none outside it (`OutsideCleared`). -/
theorem devWrite_not_started (hx : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x)
    (hz : outside 0 = false) (hs : ∀ i c c' d, x.event i = some (.spawn c c' d) → outside c' = false) {i j : Nat}
    {h : Handle} {e : Event} (hi : x.event i = some (.devWrite h e)) : ¬ x.StartedAt e.ctx j := fun h1 => by
  have h2 := MemoryOrder.startedAt_program hz hs h1
  rw [devWrite_outside hx hi] at h2
  cases h2

end Gabbro.Core.Axiomatic
