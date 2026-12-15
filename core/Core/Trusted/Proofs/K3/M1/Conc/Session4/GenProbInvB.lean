module

public import Core.Trusted.Proofs.K3.M1.Conc.Session4.GenProbZeroB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.Session2
open Gabbro.Core.Goal.M1.Session
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB3

/-!
  Determinacy equipment over B for the generalised session body (assignment
  K3-W5 r6, the `F1/FamB3` pattern of `ProbInvB`): reached chains of valid
  adversaries are answer-free (a valid pick never adds an answer, since every
  draw is drawable and a filled answer of word size would not be an execution),
  so in every coupled thread register `2` is `0` and no message is held. The
  strengthened invariant `SessGenBInvD` pins every owed view and touch to the
  all-zero control; `sessGenPhase`/`SessGenBRel` describe the fifteen phases of
  the body cycle and the slack of the three silent steps against answers.
-/

/-- The phase of a generalised session thread control: owing nothing at an
    address `1 .. 5` (the address itself), or owing the head instruction,
    the take, the payload read, the loop send or the jump, unticked or ticked
    (phases `10 .. 19`). -/
def sessGenPhase (t : TCtl) : Nat :=
  match t.owed with
  | none => t.pc
  | some p =>
      match t.pc, p.ins, p.ticked with
      | 2, .ask 0, false => 10
      | 2, .ask 0, true => 11
      | 2, .send 0 2 0 0 false none, false => 10
      | 2, .send 0 2 0 0 false none, true => 11
      | 3, .take 1 0, false => 12
      | 3, .take 1 0, true => 13
      | 4, .msgPayload 2 1, false => 14
      | 4, .msgPayload 2 1, true => 15
      | 5, .send 0 2 0 0 false none, false => 16
      | 5, .send 0 2 0 0 false none, true => 17
      | 2, .jump 2, false => 18
      | 2, .jump 2, true => 19
      | _, _, _ => 20

/-- Two controls are phase-related when they stand in the same phase, or one
    stands owing nothing at `2`, `3` or `5` and the other has already taken
    the silent take, payload read or jump step: a silent step has no event,
    so a derivation may take it before or after an answer in its list. -/
def SessGenBRel (t t2 : TCtl) : Prop :=
  sessGenPhase t = sessGenPhase t2 ∨
  (sessGenPhase t = 2 ∧ sessGenPhase t2 = 12) ∨
  (sessGenPhase t = 12 ∧ sessGenPhase t2 = 2) ∨
  (sessGenPhase t = 3 ∧ sessGenPhase t2 = 14) ∨
  (sessGenPhase t = 14 ∧ sessGenPhase t2 = 3) ∨
  (sessGenPhase t = 5 ∧ sessGenPhase t2 = 18) ∨
  (sessGenPhase t = 18 ∧ sessGenPhase t2 = 5)

/-- The strengthened invariant of a coupled session thread: beyond
    `SessGenBInv`, register `2` is `0`, no message is held, and an owed
    instruction's view and touch are those of the all-zero control at its
    address, its timing cell that of domain `0`. -/
def SessGenBInvD (outFirst : Bool) (hw : Hw) (t : TCtl) : Prop :=
  SessGenBInv outFirst t ∧ t.reg 2 = 0 ∧ (∀ r, t.msg r = none) ∧
  ∀ p, t.owed = some p →
    p.cell = hw.timingCell 0 ∧
    (p.ins = .ask 0 → p.view = ⟨1, fun _ => 0, 0, [0]⟩ ∧
      p.touch = ⟨1, 2, 0, fun _ => 0, fun _ => 0, [0], 0⟩) ∧
    (p.ins = .take 1 0 → p.view = ⟨2, fun _ => 0, 0, [0]⟩ ∧
      p.touch = ⟨2, 3, 0, fun _ => 0, fun _ => 0, [0], 0⟩) ∧
    (p.ins = .msgPayload 2 1 → p.view = ⟨3, fun _ => 0, 0, []⟩ ∧
      p.touch = ⟨3, 4, 0, fun _ => 0, fun _ => 0, [], 0⟩) ∧
    (p.ins = .send 0 2 0 0 false none →
      (p.view = ⟨1, fun _ => 0, 0, []⟩ ∧ p.touch = ⟨1, 2, 0, fun _ => 0, fun _ => 0, [], 0⟩) ∨
      (p.view = ⟨4, fun _ => 0, 0, []⟩ ∧ p.touch = ⟨4, 5, 0, fun _ => 0, fun _ => 0, [], 0⟩)) ∧
    (p.ins = .jump 2 → p.view = ⟨5, fun _ => 0, 0, []⟩ ∧
      p.touch = ⟨5, 2, 0, fun _ => 0, fun _ => 0, [], 0⟩)

/-- Every register of a strengthened-invariant control is `0`. -/
theorem sessGenBInvD_reg_zero {outFirst : Bool} {hw : Hw} {t : TCtl}
    (ht : SessGenBInvD outFirst hw t) : ∀ r, t.reg r = 0 := by
  intro r
  by_cases hr : r = 2
  · subst hr
    exact ht.2.1
  · exact ht.1.1 r hr

/-- The fifteen phases of a strengthened-invariant control, with addresses
    and owed shapes. -/
theorem sessGenBInvD_phase {outFirst : Bool} {hw : Hw} {t : TCtl}
    (ht : SessGenBInvD outFirst hw t) :
    (sessGenPhase t = 1 ∧ t.pc = 1 ∧ t.owed = none) ∨
    (sessGenPhase t = 2 ∧ t.pc = 2 ∧ t.owed = none) ∨
    (sessGenPhase t = 3 ∧ t.pc = 3 ∧ t.owed = none) ∨
    (sessGenPhase t = 4 ∧ t.pc = 4 ∧ t.owed = none) ∨
    (sessGenPhase t = 5 ∧ t.pc = 5 ∧ t.owed = none) ∨
    (∃ p, t.owed = some p ∧
      p.ins = (if outFirst then .send 0 2 0 0 false none else .ask 0) ∧
      p.ticked = false ∧ t.pc = 2 ∧ sessGenPhase t = 10) ∨
    (∃ p, t.owed = some p ∧
      p.ins = (if outFirst then .send 0 2 0 0 false none else .ask 0) ∧
      p.ticked = true ∧ t.pc = 2 ∧ sessGenPhase t = 11) ∨
    (∃ p, t.owed = some p ∧ p.ins = .take 1 0 ∧ p.ticked = false ∧ t.pc = 3 ∧
      sessGenPhase t = 12) ∨
    (∃ p, t.owed = some p ∧ p.ins = .take 1 0 ∧ p.ticked = true ∧ t.pc = 3 ∧
      sessGenPhase t = 13) ∨
    (∃ p, t.owed = some p ∧ p.ins = .msgPayload 2 1 ∧ p.ticked = false ∧ t.pc = 4 ∧
      sessGenPhase t = 14) ∨
    (∃ p, t.owed = some p ∧ p.ins = .msgPayload 2 1 ∧ p.ticked = true ∧ t.pc = 4 ∧
      sessGenPhase t = 15) ∨
    (∃ p, t.owed = some p ∧ p.ins = .send 0 2 0 0 false none ∧ p.ticked = false ∧
      t.pc = 5 ∧ sessGenPhase t = 16) ∨
    (∃ p, t.owed = some p ∧ p.ins = .send 0 2 0 0 false none ∧ p.ticked = true ∧
      t.pc = 5 ∧ sessGenPhase t = 17) ∨
    (∃ p, t.owed = some p ∧ p.ins = .jump 2 ∧ p.ticked = false ∧ t.pc = 2 ∧
      sessGenPhase t = 18) ∨
    ∃ p, t.owed = some p ∧ p.ins = .jump 2 ∧ p.ticked = true ∧ t.pc = 2 ∧
      sessGenPhase t = 19 := by
  obtain ⟨h1, -, -, -, -, -, -, -, howed⟩ := ht.1
  rcases howed with ⟨h0, hpc⟩ | ⟨p, h0, hins, htk, hpc⟩ | ⟨p, h0, hins, htk, hpc⟩ |
    ⟨p, h0, hins, htk, hpc⟩ | ⟨p, h0, hins, htk, hpc⟩ | ⟨p, h0, hins, htk, hpc⟩ |
    ⟨p, h0, hins, htk, hpc⟩ | ⟨p, h0, hins, htk, hpc⟩ | ⟨p, h0, hins, htk, hpc⟩ |
    ⟨p, h0, hins, htk, hpc⟩ | ⟨p, h0, hins, htk, hpc⟩
  · rcases hpc with hpc | hpc | hpc | hpc | hpc
    · exact Or.inl ⟨by simp only [sessGenPhase, h0, hpc], hpc, h0⟩
    · exact Or.inr (Or.inl ⟨by simp only [sessGenPhase, h0, hpc], hpc, h0⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by simp only [sessGenPhase, h0, hpc], hpc, h0⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [sessGenPhase, h0, hpc], hpc, h0⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by simp only [sessGenPhase, h0, hpc], hpc, h0⟩))))
  · by_cases ho : outFirst = true
    · subst ho
      simp only [↓reduceIte] at hins
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, h0, by
        simp only [↓reduceIte]; exact hins, htk, hpc,
        by simp only [sessGenPhase, h0, hpc, hins, htk]⟩)))))
    · have hf : outFirst = false := by simp only [Bool.not_eq_true] at ho; exact ho
      subst hf
      simp only [↓reduceIte] at hins
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, h0, by
        simp only [↓reduceIte]; exact hins, htk, hpc,
        by simp only [sessGenPhase, h0, hpc, hins, htk]⟩)))))
  · by_cases ho : outFirst = true
    · subst ho
      simp only [↓reduceIte] at hins
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, h0, by
        simp only [↓reduceIte]; exact hins, htk, hpc,
        by simp only [sessGenPhase, h0, hpc, hins, htk]⟩))))))
    · have hf : outFirst = false := by simp only [Bool.not_eq_true] at ho; exact ho
      subst hf
      simp only [↓reduceIte] at hins
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, h0, by
        simp only [↓reduceIte]; exact hins, htk, hpc,
        by simp only [sessGenPhase, h0, hpc, hins, htk]⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, h0, hins,
      htk, hpc, by simp only [sessGenPhase, h0, hpc, hins, htk]⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨p, h0, hins, htk, hpc, by simp only [sessGenPhase, h0, hpc, hins, htk]⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨p, h0, hins, htk, hpc,
        by simp only [sessGenPhase, h0, hpc, hins, htk]⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨p, h0, hins, htk, hpc,
        by simp only [sessGenPhase, h0, hpc, hins, htk]⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨p, h0, hins, htk, hpc,
        by simp only [sessGenPhase, h0, hpc, hins, htk]⟩))))))))) )
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, h0, hins, htk, hpc,
        by simp only [sessGenPhase, h0, hpc, hins, htk]⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, h0, hins, htk, hpc,
        by simp only [sessGenPhase, h0, hpc, hins, htk]⟩))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, h0, hins, htk, hpc,
        by simp only [sessGenPhase, h0, hpc, hins, htk]⟩))))))))))))

/-- The phase of a control owing an unticked instruction is one of the five
    unticked owed phases, at the post-instruction address. -/
theorem sessGenPhase_tick_pre {outFirst : Bool} {hw : Hw} {t : TCtl} {p : Pending}
    (ht : SessGenBInvD outFirst hw t) (h0 : t.owed = some p) (htk : p.ticked = false) :
    (sessGenPhase t = 10 ∧ t.pc = 2) ∨ (sessGenPhase t = 12 ∧ t.pc = 3) ∨
    (sessGenPhase t = 14 ∧ t.pc = 4) ∨ (sessGenPhase t = 16 ∧ t.pc = 5) ∨
    (sessGenPhase t = 18 ∧ t.pc = 2) := by
  rcases sessGenBInvD_phase ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨-, -, hn⟩ := h
    rw [h0] at hn
    cases hn
  · obtain ⟨-, -, hn⟩ := h
    rw [h0] at hn
    cases hn
  · obtain ⟨-, -, hn⟩ := h
    rw [h0] at hn
    cases hn
  · obtain ⟨-, -, hn⟩ := h
    rw [h0] at hn
    cases hn
  · obtain ⟨-, -, hn⟩ := h
    rw [h0] at hn
    cases hn
  · obtain ⟨-, -, -, -, hpc, hph⟩ := h
    exact Or.inl ⟨hph, hpc⟩
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨-, -, -, -, hpc, hph⟩ := h
    exact Or.inr (Or.inl ⟨hph, hpc⟩)
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨-, -, -, -, hpc, hph⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨hph, hpc⟩))
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨-, -, -, -, hpc, hph⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hph, hpc⟩)))
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨-, -, -, -, hpc, hph⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hph, hpc⟩)))
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'

/-- The phase of a control owing a ticked instruction is one of the five
    ticked owed phases, at the post-instruction address. -/
theorem sessGenPhase_touch_pre {outFirst : Bool} {hw : Hw} {t : TCtl} {p : Pending}
    (ht : SessGenBInvD outFirst hw t) (h0 : t.owed = some p) (htk : p.ticked = true) :
    (sessGenPhase t = 11 ∧ t.pc = 2) ∨ (sessGenPhase t = 13 ∧ t.pc = 3) ∨
    (sessGenPhase t = 15 ∧ t.pc = 4) ∨ (sessGenPhase t = 17 ∧ t.pc = 5) ∨
    (sessGenPhase t = 19 ∧ t.pc = 2) := by
  rcases sessGenBInvD_phase ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨-, -, hn⟩ := h
    rw [h0] at hn
    cases hn
  · obtain ⟨-, -, hn⟩ := h
    rw [h0] at hn
    cases hn
  · obtain ⟨-, -, hn⟩ := h
    rw [h0] at hn
    cases hn
  · obtain ⟨-, -, hn⟩ := h
    rw [h0] at hn
    cases hn
  · obtain ⟨-, -, hn⟩ := h
    rw [h0] at hn
    cases hn
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨-, -, -, -, hpc, hph⟩ := h
    exact Or.inl ⟨hph, hpc⟩
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨-, -, -, -, hpc, hph⟩ := h
    exact Or.inr (Or.inl ⟨hph, hpc⟩)
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨-, -, -, -, hpc, hph⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨hph, hpc⟩))
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨-, -, -, -, hpc, hph⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hph, hpc⟩)))
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨-, -, -, -, hpc, hph⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hph, hpc⟩)))

/-- The phase of a control owing nothing is its address, one of `1 .. 5`. -/
theorem sessGenPhase_none_pre {outFirst : Bool} {hw : Hw} {t : TCtl}
    (ht : SessGenBInvD outFirst hw t) (h0 : t.owed = none) :
    (sessGenPhase t = 1 ∧ t.pc = 1) ∨ (sessGenPhase t = 2 ∧ t.pc = 2) ∨
    (sessGenPhase t = 3 ∧ t.pc = 3) ∨ (sessGenPhase t = 4 ∧ t.pc = 4) ∨
    (sessGenPhase t = 5 ∧ t.pc = 5) := by
  rcases sessGenBInvD_phase ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl ⟨h.1, h.2.1⟩
  · exact Or.inr (Or.inl ⟨h.1, h.2.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, h.2.1⟩)))
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'

/-- The starting control keeps the strengthened invariant: it owes nothing,
    every register is `0` and no message is held. -/
theorem sessGenBInvD_init {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) (hw : Hw) (c : Ctx) :
    SessGenBInvD outFirst hw (TCtl.init (M.code txt) c) := by
  refine ⟨sessGenBInv_init F c, rfl, fun r => rfl, ?_⟩
  intro p hp
  cases hp

/-- Closing branches that join at a point keeps the strengthened invariant. -/
theorem sessGenBInvD_atJoin {outFirst : Bool} {hw : Hw} {t : TCtl}
    (ht : SessGenBInvD outFirst hw t) (j : Nat → Option Nat) :
    SessGenBInvD outFirst hw (t.atJoin j) := by
  obtain ⟨hB, hr2, hmsg, hpin⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, howed⟩ := hB
  have hctl' : (t.atJoin j).ctl = [] := by
    simp only [TCtl.atJoin, h5, List.filter_nil]
  refine ⟨⟨h1, h2, h3, h4, hctl', h6, h7, howed⟩, hr2, hmsg, ?_⟩
  intro p hp
  exact hpin p hp

/-- Ticking an owed instruction keeps the strengthened invariant. -/
theorem sessGenBInvD_tick {outFirst : Bool} {hw : Hw} {t : TCtl} {p : Pending}
    (ht : SessGenBInvD outFirst hw t) (h0 : t.owed = some p) (htk : p.ticked = false) :
    SessGenBInvD outFirst hw { t with owed := some { p with ticked := true } } := by
  obtain ⟨hB, hr2, hmsg, hpin⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, howed⟩ := hB
  have hpinp := hpin p h0
  rcases howed with ⟨hn, -⟩ | ⟨p0, h0b, hins, -, hpc⟩ | ⟨p0, h0b, -, htkb, -⟩ |
    ⟨p0, h0b, hins, -, hpc⟩ | ⟨p0, h0b, -, htkb, -⟩ | ⟨p0, h0b, hins, -, hpc⟩ |
    ⟨p0, h0b, -, htkb, -⟩ | ⟨p0, h0b, hins, -, hpc⟩ | ⟨p0, h0b, -, htkb, -⟩ |
    ⟨p0, h0b, hins, -, hpc⟩ | ⟨p0, h0b, -, htkb, -⟩
  · rw [h0] at hn
    cases hn
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    subst hpp
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩, hr2, hmsg, ?_⟩
    · exact Or.inr (Or.inr (Or.inl ⟨{ p with ticked := true }, rfl, hins, rfl, hpc⟩))
    · intro p' hp'
      have hpe : p' = { p with ticked := true } := (Option.some.inj hp').symm
      subst hpe
      exact hpinp
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    subst hpp
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩, hr2, hmsg, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨{ p with ticked := true }, rfl,
        hins, rfl, hpc⟩))))
    · intro p' hp'
      have hpe : p' = { p with ticked := true } := (Option.some.inj hp').symm
      subst hpe
      exact hpinp
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    subst hpp
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩, hr2, hmsg, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨{ p with ticked := true }, rfl, hins, rfl, hpc⟩))))))
    · intro p' hp'
      have hpe : p' = { p with ticked := true } := (Option.some.inj hp').symm
      subst hpe
      exact hpinp
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    subst hpp
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩, hr2, hmsg, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨{ p with ticked := true }, rfl, hins, rfl, hpc⟩))))))))
    · intro p' hp'
      have hpe : p' = { p with ticked := true } := (Option.some.inj hp').symm
      subst hpe
      exact hpinp
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    subst hpp
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩, hr2, hmsg, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨{ p with ticked := true }, rfl, hins, rfl, hpc⟩))))))))))
    · intro p' hp'
      have hpe : p' = { p with ticked := true } := (Option.some.inj hp').symm
      subst hpe
      exact hpinp
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb

/-- Touching a ticked instruction keeps the strengthened invariant. -/
theorem sessGenBInvD_touch {outFirst : Bool} {hw : Hw} {t : TCtl} {p : Pending}
    (ht : SessGenBInvD outFirst hw t) (h0 : t.owed = some p) (htk : p.ticked = true) :
    SessGenBInvD outFirst hw { t with owed := none } := by
  obtain ⟨hB, hr2, hmsg, -⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, howed⟩ := hB
  rcases howed with ⟨hn, -⟩ | ⟨p0, h0b, -, htkb, -⟩ | ⟨p0, h0b, -, -, hpc⟩ |
    ⟨p0, h0b, -, htkb, -⟩ | ⟨p0, h0b, -, -, hpc⟩ | ⟨p0, h0b, -, htkb, -⟩ |
    ⟨p0, h0b, -, -, hpc⟩ | ⟨p0, h0b, -, htkb, -⟩ | ⟨p0, h0b, -, -, hpc⟩ |
    ⟨p0, h0b, -, htkb, -⟩ | ⟨p0, h0b, -, -, hpc⟩
  · rw [h0] at hn
    cases hn
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb
  · refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, Or.inl ⟨rfl, Or.inr (Or.inl hpc)⟩⟩, hr2, hmsg,
      fun p' hp' => by cases hp'⟩
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb
  · refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hpc))⟩⟩, hr2,
      hmsg, fun p' hp' => by cases hp'⟩
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb
  · refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl
      hpc)))⟩⟩, hr2, hmsg, fun p' hp' => by cases hp'⟩
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb
  · refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl hpc))))⟩⟩, hr2, hmsg, fun p' hp' => by cases hp'⟩
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb
  · refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, Or.inl ⟨rfl, Or.inr (Or.inl hpc)⟩⟩, hr2, hmsg,
      fun p' hp' => by cases hp'⟩

end Gabbro.Core.Goal.M1.Session4
