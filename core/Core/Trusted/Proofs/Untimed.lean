module

public import Core.Trusted.Goal.Statement

/-!
  A text that reads no clock, on hardware whose operands may move durations: each of its contexts does what it does on
  hardware where none does, and there the legs over two runs hold.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The hardware `h` with its times taken away: every instruction takes one step, a comparison the one time it has, and
    none leaves a trace. -/
def _root_.Gabbro.Core.Ref.Hw.untimed (h : Hw) : Hw :=
  { h with
    dur := fun ins _ _ => match ins with
      | .ctEq .. => h.dur (.ctEq 0 0 0) 0 ⟨0, fun _ => 0, 0, []⟩
      | _ => 1
    touch := fun _ _ _ => 0 }

theorem untimed_row5 (h : Hw) : (catalogue 5).holds h.untimed :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

/-- Every row that holds of `h` holds of it without its times. -/
theorem untimed_row {h : Hw} {i : Nat} (hold : (catalogue i).holds h) : (catalogue i).holds h.untimed := by
  have hlt : i % 32 < 32 := Nat.mod_lt _ (by omega)
  unfold catalogue at hold ⊢
  generalize i % 32 = k at hlt hold ⊢
  match k, hlt with
  | 4, _ =>
    refine ⟨hold.1, fun ins w v => ?_⟩
    cases ins with
    | ctEq r a b => exact hold.2 (.ctEq 0 0 0) 0 ⟨0, fun _ => 0, 0, []⟩
    | _ => exact Nat.mul_pos hold.1 (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right 1 _))
  | 5, _ =>
    change Row.holds (if i / 32 = 1 then _ else _) _ at hold
    show Row.holds (if i / 32 = 1 then _ else _) _
    by_cases ha : i / 32 = 1
    · rw [if_pos ha] at hold ⊢
      exact hold
    · rw [if_neg ha]
      exact untimed_row5 h
  | 6, _ => exact ⟨hold.1, fun _ _ _ _ _ => hold.2 0 0 0 0 _⟩
  | 13, _ | 22, _ | 24, _ =>
    change Row.holds (if i / 32 = 1 then _ else _) _ at hold
    show Row.holds (if i / 32 = 1 then _ else _) _
    by_cases ha : i / 32 = 1
    · rw [if_pos ha] at hold ⊢
      exact hold
    · rw [if_neg ha] at hold ⊢
      exact hold
  | 14, _ => exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | 15, _ => exact ⟨hold.1, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  | 0, _ | 1, _ | 2, _ | 3, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 21, _ | 23, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => exact hold
  | k + 32, h => exact absurd h (by omega)

theorem untimed_rowsHold {M : CodeModel} {p : String} {h : Hw} (hh : M.rowsHold p h) : M.rowsHold p h.untimed := by
  obtain ⟨h1, h2, h3⟩ := hh
  refine ⟨fun i hi => untimed_row (h1 i hi), ⟨h2.1, fun ins w v => ?_⟩, h3⟩
  cases ins with
  | ctEq r a b => exact h2.2 ..
  | _ => exact Nat.one_pos

/-- Over an accepted text that reads no clock, on every hardware its rows admit, whatever its operands do to the time:
    the text does, context for context and times aside, exactly what it does on that hardware without its times, on A
    and on B; and there it is noninterferent at every level, on A, on B and in probability. -/
theorem untimed_noninterference {M : CodeModel} (hM : GabbroLegs M) {p : String} {h : Hw} (hp : M.accepts p)
    (hh : M.rowsHold p h) (hf : h.faults = false) (hc : h.cpuFaults = false) (hclk : Code.ClockFree (M.code p)) :
    ((∀ x, M.execsA p h x → ∃ y, M.execsA p h.untimed y ∧ SameThreads Ev.untimed x y) ∧
      (∀ y, M.execsA p h.untimed y → ∃ x, M.execsA p h x ∧ SameThreads Ev.untimed y x) ∧
      (∀ x, M.execsB p h x → ∃ y, M.execsB p h.untimed y ∧ SameThreads Ev.untimed x y) ∧
      ∀ y, M.execsB p h.untimed y → ∃ x, M.execsB p h x ∧ SameThreads Ev.untimed y x) ∧
    ∀ ℓ, M.SecureA p h.untimed ℓ ∧ M.Secure p h.untimed ℓ (M.execsB p) ∧
      ProbNoninterferent (M.code p) (M.decl p) h.untimed.simulated (M.init p) ℓ (M.lowObs p h.untimed.simulated ℓ) ∧
      ProbNoninterferentB (M.execsB p h.untimed.simulated) (M.decl p) (M.initDom p) ℓ
        (M.lowObsB p h.untimed.simulated ℓ) h.freshRandom := by
  have hu := untimed_rowsHold hh
  have hsec := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hport := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 := hport p h h.untimed hp hh hu rfl rfl rfl rfl rfl rfl rfl rfl hclk
  have h2 := hport p h.untimed h hp hu hh rfl rfl rfl rfl rfl rfl rfl rfl hclk
  exact ⟨⟨h1.1, h2.1, h1.2 id, h2.2 id⟩, hsec p h.untimed hp hu hf hc fun _ => untimed_row5 h⟩

end Gabbro.Core.Goal
