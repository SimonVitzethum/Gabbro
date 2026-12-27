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

/-- The lines of `Extra` are none of these. -/
theorem Extra.not_form {x : Extra} (on : x.on = true) (ρ : Nat → Reg) : ¬ InstrForm (x.instr ρ) := by
  rcases Extra.on_cases on with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
    first
    | exact id
    | (rintro ⟨_, _, rfl, _⟩; exact Bool.false_ne_true on)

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

/-- The line is of no thin form. -/
def Atom.Plain : Atom → Prop
  | .more .. => False
  | _ => True

/-- Every line of the tree that is an instruction has the property `P`. -/
def KCode.All (P : Atom → Prop) : KCode → Prop
  | .done => True
  | .set _ _ k => k.All P
  | .atom a k => P a ∧ k.All P
  | .cond _ t k | .loop _ t k => t.All P ∧ k.All P
  | .alt _ t e k => t.All P ∧ e.All P ∧ k.All P

theorem KCode.All.lines {P : Atom → Prop} {a : Atom} : ∀ {k : KCode}, k.All P → .atom a ∈ k.lines → P a
  | .done, _, h => by cases h
  | .set _ _ k, h, h' => (List.mem_cons.mp h').elim (fun h => by cases h) (KCode.All.lines (k := k) h)
  | .atom b k, h, h' => (List.mem_cons.mp h').elim (fun e => by cases e; exact h.1) h.2.lines
  | .cond _ t k, h, h' | .loop _ t k, h, h' => by
    simp only [KCode.lines, List.mem_cons, List.mem_append, List.cons_append, reduceCtorEq, false_or] at h'
    exact h'.elim h.1.lines h.2.lines
  | .alt _ t e k, h, h' => by
    simp only [KCode.lines, List.mem_cons, List.mem_append, List.cons_append, reduceCtorEq, false_or] at h'
    rcases h' with h' | h' | h'
    · exact h.1.lines h'
    · exact h.2.1.lines h'
    · exact h.2.2.lines h'

/-- What holds of every instruction line of a tree holds all over it. -/
theorem KCode.All.of {P : Atom → Prop} : ∀ {k : KCode}, (∀ a, KLine.atom a ∈ k.lines → P a) → k.All P
  | .done, _ => trivial
  | .set _ _ k, h => KCode.All.of (k := k) fun a ha => h a (List.mem_cons_of_mem _ ha)
  | .atom a k, h => ⟨h a List.mem_cons_self, KCode.All.of (k := k) fun a ha => h a (List.mem_cons_of_mem _ ha)⟩
  | .cond _ t k, h | .loop _ t k, h =>
    ⟨KCode.All.of (k := t) fun a ha => h a (List.mem_cons_of_mem _ (List.mem_append_left _ ha)),
      KCode.All.of (k := k) fun a ha => h a (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ ha)))⟩
  | .alt _ t e k, h =>
    ⟨KCode.All.of (k := t) fun a ha => h a (List.mem_cons_of_mem _ (List.mem_append_left _ ha)),
      KCode.All.of (k := e) fun a ha => h a (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_left _ ha)))),
      KCode.All.of (k := k) fun a ha => h a (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_of_mem _ ha)))))⟩

theorem instrForm_code (ρ : Nat → Reg) (t : Reg) (k : KCode) : k.All Atom.Plain → ∀ j a, ∀ x ∈ k.instrs ρ t j a,
    InstrForm x.1 := by
  induction k with
  | done => intro _ j a x hx; cases hx
  | set r e k ih =>
    intro h j a x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact instrForm_expr ρ e _ _ i hi
    · exact ih h _ _ x hx
  | atom s k ih =>
    intro h j a x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact instrForm_atom ρ s fun _ _ e => by rw [e] at h; exact h.1
    · exact ih h.2 _ _ x hx
  | cond r b k ihb ihk | loop r b k ihb ihk =>
    intro h j a x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact trivial
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact trivial
        · exact ihb h.1 _ _ x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact trivial
      · exact ihk h.2 _ _ x hx
  | alt r b e k ihb ihe ihk =>
    intro h j a x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact trivial
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact trivial
          · exact ihb h.1 _ _ x hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact trivial
        · exact ihe h.2.1 _ _ x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact trivial
      · exact ihk h.2.2 _ _ x hx

/-- The instructions of a team: those of a text of several contexts, and those that take and give back a lock and make
    its place or pass it on. -/
def TeamForm : Instr → Prop
  | .lock .. | .unlock _ | .share .. | .pick .. => True
  | .grant _ _ a => a = none
  | .allocS _ _ _ l kd _ ly ex => l = 0 ∧ kd = 0 ∧ ly = (fun _ => some (0, 1)) ∧ ex = false
  | i => CrewForm i

theorem CrewForm.team {i : Instr} (h : CrewForm i) : TeamForm i := by
  cases i
  case allocS => exact ⟨h.1, h.2.1, h.2.2.2⟩
  all_goals first | exact h | trivial

end Gabbro.Core.Lang.M0a
