module

public import Core.Trusted.Code
public import Core.Trusted.Runs.CodeTransient
public import Core.Trusted.Proofs.Code.Faithful

/-
  Time isolation of the code machine, for every program. The duration of an instruction depends only on the
  state of its domain's timing cell, and only the instructions of that domain change that state; the elapsed
  time of a domain grows only by the ticks of its own instructions; and the clock of a time-partitioned domain
  shows exactly its elapsed time. So for a domain whose timing cell no other domain shares, nothing another
  domain or the outside does changes what the domain can observe of time. Where the hardware row shares a
  timing cell between domains, the other domain's instructions change the shared state and with it the
  durations: that is a timing channel the model shows, and the guarantee is not claimed.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Charging another domain leaves the elapsed time of `d` unchanged. -/
theorem charge_other (s : State) (c : Ctx) (dur d : Nat) (h : s.dom c ≠ d) :
    (s.charge c dur).elapsed d = s.elapsed d := by
  simp only [State.charge, upd]
  rw [if_neg (fun e => h e.symm)]

/-- Charging nothing leaves every elapsed time unchanged. -/
theorem charge_zero (s : State) (c : Ctx) (d : Nat) : (s.charge c 0).elapsed d = s.elapsed d := by
  simp only [State.charge, upd]
  split
  · rename_i hd
    rw [hd]
    rfl
  · rfl

/-- Every step an instruction of context `c` performs is a step of `c` and no crash. -/
theorem exec_ctx {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Step} {l' : Ctl}
    (h : Exec hw s c l d tl i (some r) l') : r.ctx = c ∧ r ≠ .crash := by
  cases h <;> exact ⟨rfl, fun e => by cases e⟩

/-- No instruction step is a restore (row 27): the step a host restore takes is no step any
    instruction of the code performs. -/
theorem exec_ne_restore {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)}
    {i : Instr} {r : Step} {l' : Ctl}
    (h : Exec hw s c l d tl i (some r) l') : ∀ snap : Snap, r ≠ .restore snap := by
  cases h <;> exact fun _ e => by cases e

/-- A step of a context of another domain leaves the elapsed time of `d` unchanged, unless it is
    a restore (row 27), which rewinds the clock with the rest of the state. -/
theorem apply_elapsed_other (s : State) (r : Step) (d : Nat) (hc : r ≠ .crash)
    (hr : ∀ snap : Snap, r ≠ .restore snap) (h : s.dom r.ctx ≠ d) :
    (r.apply s).elapsed d = s.elapsed d := by
  cases r with
  | tick c dur => exact charge_other _ c dur d h
  | spec c _ _ _ _ _ durSum => exact charge_other _ c durSum d h
  | crash => exact absurd rfl hc
  | restore snap => exact absurd rfl (hr snap)
  | drainDev l =>
    cases hf : s.devPending.find? (fun p => p.2.2.loc = l) <;> simp only [Step.apply, hf]
  | _ => rfl

/-- The clock of a time-partitioned domain shows its elapsed time. -/
theorem clock_isolated {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {r : Reg} {v : Nat} {l' : Ctl}
    (h : Exec hw s c l d tl (.clock r) (some (.clockRead c v)) l') (hiso : hw.isolated (s.dom c) = true) :
    v = s.elapsed (s.dom c) := by
  cases h with
  | clock _ _ hv => exact hv.1 hiso

/-- Time isolation: when the timing cell of domain `d` belongs to `d` alone and the outside does not share it,
    a step of a context of another domain that stays outside `d` (a context that switches into `d` charges
    the switch to `d`), a transient execution of such a context and every step of the
    outside leave both the elapsed time of `d` and the state of its timing cell unchanged. -/
theorem cstep_time_isolated {code : Code} {decl : Decl} {hw : Hw} {u t : CSys} {e : Option CEv} {d : Nat}
    (h : CStep code decl hw u e t) (hpart : ∀ d', hw.timingCell d' = hw.timingCell d → d' = d)
    (hother : ∀ c r v dur cell w rd, e = some (.act c r v dur cell w rd) → u.ref.dom c ≠ d ∧ t.ref.dom c ≠ d)
    (hspec : ∀ c pc n cell w sc ds, e = some (.spec c pc n cell w sc ds) → u.ref.dom c ≠ d)
    (hout : hw.outsideTouches (hw.timingCell d) = false) (hmem : hw.memPartitioned d = true)
    (hcore : hw.corePartitioned d = true)
    (hstable : hw.stableHw = true) (hres : hw.noRestore = true) :
    t.ref.elapsed d = u.ref.elapsed d ∧ t.uarch (hw.timingCell d) = u.uarch (hw.timingCell d) := by
  cases h with
  | @act c i r l _ _ _ _ _ hx =>
    obtain ⟨hd, hd'⟩ := hother c r _ _ _ _ _ rfl
    refine ⟨?_, ?_⟩
    · show ((applyOpt u.ref r).charge c _).elapsed d = _
      rw [charge_other (applyOpt u.ref r) c _ d hd']
      cases r with
      | none => rfl
      | some r' =>
        obtain ⟨hctx, hcr⟩ := exec_ctx hx
        exact apply_elapsed_other _ r' d hcr (exec_ne_restore hx) (by rw [hctx]; exact hd)
    · have hne : hw.timingCell d ≠ hw.timingCell (u.ref.dom c) := fun e => hd (hpart _ e.symm)
      simp only [upd]
      rw [if_neg hne]
  | @spec c _ _ _ ds _ _ _ _ _ _ =>
    have hd := hspec c _ _ _ _ _ _ rfl
    refine ⟨charge_other _ c ds d hd, ?_⟩
    have hne : hw.timingCell d ≠ hw.timingCell (u.ref.dom c) := fun e => hd (hpart _ e.symm)
    simp only [upd]
    rw [if_neg hne]
  | @noise cell w hn =>
    refine ⟨rfl, ?_⟩
    have hne : hw.timingCell d ≠ cell := fun e => by
      rcases hn with h1 | ⟨d', hd', hmem'⟩ | ⟨d', hd', hcore'⟩ | h2
      · rw [← e] at h1; rw [h1] at hout; cases hout
      · have : d' = d := hpart d' (hd'.trans e.symm)
        rw [this] at hmem'; rw [hmem] at hmem'; cases hmem'
      · have : d' = d := hpart d' (hd'.trans e.symm)
        rw [this] at hcore'; rw [hcore] at hcore'; cases hcore'
      · rw [hstable] at h2; cases h2
    simp only [upd]
    rw [if_neg hne]
  | @env r _ ho _ =>
    refine ⟨?_, rfl⟩
    cases r with
    | drainDev l =>
      cases hf : u.ref.devPending.find? (fun p => p.2.2.loc = l) <;> simp only [Step.apply, hf]
    | restore snap => exact ho.elim
    | _ => first | rfl | exact ho.elim
  | glitch _ _ _ _ _ => exact ⟨rfl, rfl⟩
  | glitchPc _ _ _ _ _ _ => exact ⟨rfl, rfl⟩
  | clockJump _ => exact ⟨rfl, rfl⟩
  | undSet _ _ _ _ _ _ _ => exact ⟨rfl, rfl⟩
  | undRegRead => exact ⟨rfl, rfl⟩
  | physObsCF => exact ⟨rfl, rfl⟩
  | restore hno => rw [hres] at hno; cases hno

end Gabbro.Core.Ref
