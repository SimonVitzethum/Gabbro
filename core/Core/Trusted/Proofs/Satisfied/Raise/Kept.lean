module

public import Core.Trusted.Proofs.Satisfied.Raise.Order
public import Core.Trusted.Proofs.AB.Agree.Step.DeviceCells

/-
  Both machines on the run of the driver and its timer. The registers and the interrupt lines are device memory, which
  the timer reaches with the two orders of device memory only (`tick_registers`, `tick_registersB`), and B orders the
  run read as events as A does (`tick_orderedB`).
-/

public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.AB

variable {s₀ s₁ s₂ s₃ n : Nat} {e₀ e₁ e₂ e₃ : Event}

/-- Where the run accesses memory. -/
theorem tick_accesses {k : Nat} {c : Ctx} {via : Cap} {ev : Event} {a : Option Msg} {d : Nat}
    (h : (tickRun s₀ s₁ s₂ s₃ n e₀ e₁ e₂ e₃)[k]? = some (.access c via ev a d)) : k = 22 ∨ k = 40 ∨ k = 58 ∨ k = 61 := by
  have hall : ((tickRun s₀ s₁ s₂ s₃ n e₀ e₁ e₂ e₃).zipIdx.all fun p => match p.1 with
    | .access .. => p.2 == 22 || p.2 == 40 || p.2 == 58 || p.2 == 61
    | _ => true) = true := rfl
  have hm := List.all_eq_true.mp hall (.access c via ev a d, k) (List.mk_mem_zipIdx_iff_getElem?.mpr h)
  simp only [Bool.or_eq_true, beq_iff_eq] at hm
  omega

/-- **On A the timer reaches only device memory with the orders of device memory**, and the driver takes no word of it
    at once. -/
theorem tick_registers (E : TickEvents e₀ e₁ e₂ e₃) (dom : Ctx → Domain) (device outside : Ctx → Bool)
    (hd : device 1 = true) :
    Ref.RegistersKept device outside (State.empty dom none) (tickRun s₀ s₁ s₂ s₃ n e₀ e₁ e₂ e₃) := by
  intro k st hk
  cases st with
  | access c via ev a d =>
    rcases tick_accesses hk with rfl | rfl | rfl | rfl
    · cases hk
      refine ⟨fun _ _ => ⟨_, rfl, rfl⟩, fun _ _ h => ?_⟩
      rw [E.asks.2.1.1, E.asks.2.1.2] at h
      rcases h with h | h <;> cases h
    · cases hk
      refine ⟨fun _ _ => ⟨_, rfl, rfl⟩, fun h _ _ => ?_⟩
      exact absurd (hd.symm.trans h) nofun
    · cases hk
      refine ⟨fun _ _ => ⟨_, rfl, rfl⟩, fun _ _ h => ?_⟩
      rw [E.raises.2.1.1, E.raises.2.1.2] at h
      rcases h with h | h <;> cases h
    · cases hk
      refine ⟨fun _ _ => ⟨_, rfl, rfl⟩, fun _ _ h => ?_⟩
      rw [E.looks.2.1.1, E.looks.2.1.2] at h
      rcases h with h | h <;> cases h
  | _ => exact True.intro

/-- The run read as events of B. -/
@[expose] def tickX (dom : Ctx → Domain) (s₀ s₁ s₂ s₃ n : Nat) (e₀ e₁ e₂ e₃ : Event) : Execution :=
  readX dom none (fun _ => 0) (tickRun s₀ s₁ s₂ s₃ n e₀ e₁ e₂ e₃)

/-- Both pages are device memory for every access of the run on B. -/
theorem tick_deviceAt {dom : Ctx → Domain} {i : Nat} {c : Ctx} {via : Cap} {ev : Event} {a : Option Msg} {d : Nat}
    (h : (tickRun s₀ s₁ s₂ s₃ n e₀ e₁ e₂ e₃)[i]? = some (.access c via ev a d)) :
    DeviceAt (tickX dom s₀ s₁ s₂ s₃ n e₀ e₁ e₂ e₃).event i (toHandle via) := by
  have h2 := ev_of_run (dom := dom) (dR := none) (ua := fun _ => 0) (k := 2)
    (rfl : (tickRun s₀ s₁ s₂ s₃ n e₀ e₁ e₂ e₃)[2]? = some _)
  have h7 := ev_of_run (dom := dom) (dR := none) (ua := fun _ => 0) (k := 7)
    (rfl : (tickRun s₀ s₁ s₂ s₃ n e₀ e₁ e₂ e₃)[7]? = some _)
  rcases tick_accesses h with rfl | rfl | rfl | rfl <;> cases h
  · exact ⟨2, _, _, _, _, _, _, _, _, by omega, .inl h2⟩
  · exact ⟨2, _, _, _, _, _, _, _, _, by omega, .inl h2⟩
  · exact ⟨7, _, _, _, _, _, _, _, _, by omega, .inl h7⟩
  · exact ⟨7, _, _, _, _, _, _, _, _, by omega, .inl h7⟩

/-- **On B the timer reaches only device memory with the orders of device memory**, as on A. -/
theorem tick_registersB (E : TickEvents e₀ e₁ e₂ e₃) (dom : Ctx → Domain) (device outside : Ctx → Bool)
    (hd : device 1 = true) :
    Axiomatic.RegistersKept (tickX dom s₀ s₁ s₂ s₃ n e₀ e₁ e₂ e₃) device outside := by
  intro i h e a d hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom none) [] _)[i]? = _)
  obtain ⟨c, via, ev, authBy, hr, rfl⟩ := readStep_access_inv he.symm
  have hr' : (tickRun s₀ s₁ s₂ s₃ n e₀ e₁ e₂ e₃)[i]? = some (.access c via ev authBy d) := by
    rw [List.getElem?_eq_getElem hk, hr]
  have hh : h = toHandle via := by
    rw [hr] at he
    cases he
    rfl
  refine ⟨fun _ _ => hh ▸ tick_deviceAt hr', fun h1 _ h2 => ?_⟩
  rcases tick_accesses hr' with rfl | rfl | rfl | rfl <;> cases hr'
  · rcases h2 with h2 | h2
    · cases E.asks.2.1.1.symm.trans h2
    · exact absurd ((congrArg Option.isSome E.asks.2.1.2).symm.trans h2) nofun
  · exact absurd ((congrArg device E.takes.1).symm.trans h1 ▸ hd) nofun
  · rcases h2 with h2 | h2
    · cases E.raises.2.1.1.symm.trans h2
    · exact absurd ((congrArg Option.isSome E.raises.2.1.2).symm.trans h2) nofun
  · rcases h2 with h2 | h2
    · cases E.looks.2.1.1.symm.trans h2
    · exact absurd ((congrArg Option.isSome E.looks.2.1.2).symm.trans h2) nofun

/-- **On B the raise orders as on A.** -/
theorem tick_orderedB (E : TickEvents e₀ e₁ e₂ e₃) (dom : Ctx → Domain) :
    (tickX dom s₀ s₁ s₂ s₃ n e₀ e₁ e₂ e₃).ThroughDevice 58 61 := by
  have hW : (tickRun s₀ s₁ s₂ s₃ n e₀ e₁ e₂ e₃)[58]? = some (.access 1 linePage e₂ none 1) := rfl
  have hR : (tickRun s₀ s₁ s₂ s₃ n e₀ e₁ e₂ e₃)[61]? = some (.access 0 linePage e₃ none 1) := rfl
  have hl : e₂.loc = e₃.loc := E.raises.2.2.1.trans E.looks.2.2.1.symm
  have hp : e₂.part = e₃.part := E.raises.2.2.2.2.1.trans E.looks.2.2.2.2.1.symm
  refine ⟨58, 61, _, _, _, _, _, _, _, _, ev_of_run hW, ev_of_run hR, ?_, ?_, hl, hp, by omega, tick_deviceAt hW,
    .inl ⟨rfl, E.raises.2.2.2.1⟩, .inl ⟨rfl, E.looks.2.2.2.1⟩⟩
  · show e₂.kind.writes = true
    rw [E.raises.2.1.1]
    rfl
  · show (if e₃.kind = .write then none else _) = some 58
    rw [if_neg (by rw [E.looks.2.1.1]; nofun), ← hl]
    refine visible_read (dR := none) (dom := dom) (by omega) (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hR).1) hW
      (by rw [E.raises.2.1.1]; rfl) (by rw [← hp, E.raises.2.2.2.2.1]; rfl) fun k hk hk' s hs => ?_
    obtain rfl | rfl : k = 59 ∨ k = 60 := by omega
    all_goals
      cases hs
      rfl

end Gabbro.Core.Goal
