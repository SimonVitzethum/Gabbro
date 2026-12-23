module

public import Core.Lang.M0a.Proofs.Place.Closed

/-
  The instructions of a core text the runs are proved for: those of a program of one context, and with several contexts
  also a start, a wait, and the points of the order of start.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The instructions a tree is made of. -/
def InstrForm : Instr → Prop
  | .const .. | .arith .. | .jump _ | .branch .. | .free _ | .ask _ | .take .. | .msgPresent .. | .msgPayload ..
    | .assert _ | .stop => True
  | .load _ _ _ o t w => o = .na ∧ t = 0 ∧ w = 1
  | .store _ _ _ o t w a => o = .na ∧ t = 0 ∧ w = 1 ∧ a = none
  | .allocS _ _ _ l kd pu ly ex => l = 0 ∧ kd = 0 ∧ pu = 0 ∧ ly = (fun _ => some (0, 1)) ∧ ex = false
  | .send _ _ l _ rel au => l = 0 ∧ rel = false ∧ au = none
  | _ => False

/-- The instructions of a text of several contexts: these, and those that start and join contexts and order points. -/
def CrewForm : Instr → Prop
  | .spawn .. | .join _ | .mark _ | .require _ => True
  | i => InstrForm i

theorem InstrForm.crew {i : Instr} (h : InstrForm i) : CrewForm i := by
  cases i <;> first | exact h | trivial

theorem instrForm_expr (ρ : Nat → Reg) (e : KExpr) : ∀ d t, ∀ i ∈ e.instrs ρ d t, InstrForm i := by
  induction e with
  | lit n => intro d t i hi; rw [List.mem_singleton.mp hi]; exact trivial
  | reg r => intro d t i hi; rw [List.mem_singleton.mp hi]; exact trivial
  | bin o a b iha ihb =>
    intro d t i hi
    rcases List.mem_append.mp hi with hi | hi
    · rcases List.mem_append.mp hi with hi | hi
      · exact iha _ _ i hi
      · exact ihb _ _ i hi
    · rw [List.mem_singleton.mp hi]
      exact trivial

theorem instrForm_atom (ρ : Nat → Reg) (a : Atom) (hm : ∀ x h, a ≠ .more x h) : InstrForm (a.instr ρ) := by
  cases a
  case more => exact absurd rfl (hm _ _)
  all_goals first
    | exact trivial
    | exact ⟨rfl, rfl, rfl⟩
    | exact ⟨rfl, rfl, rfl, rfl⟩
    | exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem instrForm_code (ρ : Nat → Reg) (t : Reg) (k : KCode) : ∀ j a, ∀ x ∈ k.instrs ρ t j a, InstrForm x.1 := by
  induction k with
  | done => intro j a x hx; cases hx
  | set r e k ih =>
    intro j a x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact instrForm_expr ρ e _ _ i hi
    · exact ih _ _ x hx
  | atom s k ih =>
    intro j a x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact instrForm_atom ρ s fun x h _ => x.off h
    · exact ih _ _ x hx
  | cond r b k ihb ihk | loop r b k ihb ihk =>
    intro j a x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact trivial
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact trivial
        · exact ihb _ _ x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact trivial
      · exact ihk _ _ x hx
  | alt r b e k ihb ihe ihk =>
    intro j a x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact trivial
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact trivial
          · exact ihb _ _ x hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact trivial
        · exact ihe _ _ x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact trivial
      · exact ihk _ _ x hx

end Gabbro.Core.Lang.M0a
