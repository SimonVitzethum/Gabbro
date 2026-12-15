module

public import Core.Trusted.Proofs.K3.M1.Conc.Session4.GenProbTickB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.Session2
open Gabbro.Core.Goal.M1.Session
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB3

/-!
  Preservation of the strengthened invariant by the steps of the generalised
  session body (assignment K3-W5 r6): emitting the head ask or send and the
  loop send, and the silent take (answer-free, so the take-none form), payload
  read and jump, from an invariant control at the matching address, leave the
  strengthened invariant with the pinned views and touches of `SessGenBInvD`
  (the `F1/FamB3` pattern of `bInvD_emit_send`/`bInvD_silent_jump`).
-/

/-- A body instruction touches address `0`. -/
theorem touchAddr_sessGen {t : TCtl} {ins : Instr}
    (h : ins = .ask 0 ∨ ins = .take 1 0 ∨ ins = .msgPayload 2 1 ∨
      ins = .send 0 2 0 0 false none ∨ ins = .jump 2) : t.touchAddr ins = 0 := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The ask and the take name register `0` as their only cell base. -/
theorem cellBases_sessGen_at {t : TCtl} (hreg0 : t.reg 0 = 0) {ins : Instr}
    (h : ins = .ask 0 ∨ ins = .take 1 0) : t.cellBases ins = [0] := by
  rcases h with rfl | rfl <;> simp only [TCtl.cellBases, hreg0]

/-- The payload read, the send and the jump name no cell base. -/
theorem cellBases_sessGen_other {t : TCtl} {ins : Instr}
    (h : ins = .msgPayload 2 1 ∨ ins = .send 0 2 0 0 false none ∨
      ins = .jump 2) : t.cellBases ins = [] := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- A body instruction other than the take takes no answer payload. -/
theorem takenPayload_sessGen {t : TCtl} {ins : Instr}
    (h : ins = .ask 0 ∨ ins = .msgPayload 2 1 ∨
      ins = .send 0 2 0 0 false none ∨ ins = .jump 2) : t.takenPayload ins = 0 := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- Two all-zero controls show the same cell bases of a body instruction. -/
theorem cellBases_eq_of_reg_zero_sessGen {t t2 : TCtl} {ins : Instr}
    (h1 : ∀ r, t.reg r = 0) (h2 : ∀ r, t2.reg r = 0)
    (hins : ins = .ask 0 ∨ ins = .take 1 0 ∨ ins = .msgPayload 2 1 ∨
      ins = .send 0 2 0 0 false none ∨ ins = .jump 2) :
    t.cellBases ins = t2.cellBases ins := by
  rcases hins with rfl | rfl | rfl | rfl | rfl
  · rw [cellBases_sessGen_at (h1 0) (Or.inl rfl), cellBases_sessGen_at (h2 0) (Or.inl rfl)]
  · rw [cellBases_sessGen_at (h1 0) (Or.inr rfl), cellBases_sessGen_at (h2 0) (Or.inr rfl)]
  · rw [cellBases_sessGen_other (Or.inl rfl), cellBases_sessGen_other (Or.inl rfl)]
  · rw [cellBases_sessGen_other (Or.inr (Or.inl rfl)),
      cellBases_sessGen_other (Or.inr (Or.inl rfl))]
  · rw [cellBases_sessGen_other (Or.inr (Or.inr rfl)),
      cellBases_sessGen_other (Or.inr (Or.inr rfl))]

/-- Two all-zero controls at one address show the same view of a body
    instruction. -/
theorem view_eq_of_reg_zero_sessGen {t t2 : TCtl} {ins : Instr} (hpc : t.pc = t2.pc)
    (h1 : ∀ r, t.reg r = 0) (h2 : ∀ r, t2.reg r = 0)
    (hins : ins = .ask 0 ∨ ins = .take 1 0 ∨ ins = .msgPayload 2 1 ∨
      ins = .send 0 2 0 0 false none ∨ ins = .jump 2) :
    t.view ins = t2.view ins := by
  have hf1 : t.reg = fun _ => 0 := funext h1
  have hf2 : t2.reg = fun _ => 0 := funext h2
  have ha1 : t.touchAddr ins = 0 := touchAddr_sessGen hins
  have ha2 : t2.touchAddr ins = 0 := touchAddr_sessGen hins
  have hc := cellBases_eq_of_reg_zero_sessGen h1 h2 hins
  simp only [TCtl.view, hpc, hf1, hf2, ha1, ha2, hc]

/-- Two all-zero control steps of a body instruction show the same touch. -/
theorem touchOf_eq_of_reg_zero_sessGen {t t2 t' t2' : TCtl} {ins : Instr}
    (hpc : t.pc = t2.pc) (hpc' : t'.pc = t2'.pc)
    (h1 : ∀ r, t.reg r = 0) (h2 : ∀ r, t2.reg r = 0)
    (h1' : ∀ r, t'.reg r = 0) (h2' : ∀ r, t2'.reg r = 0)
    (hins : ins = .ask 0 ∨ ins = .take 1 0 ∨ ins = .msgPayload 2 1 ∨
      ins = .send 0 2 0 0 false none ∨ ins = .jump 2)
    (htaken : t'.takenPayload ins = t2'.takenPayload ins) :
    t.touchOf t' ins = t2.touchOf t2' ins := by
  have hf1 : t.reg = fun _ => 0 := funext h1
  have hf2 : t2.reg = fun _ => 0 := funext h2
  have hf1' : t'.reg = fun _ => 0 := funext h1'
  have hf2' : t2'.reg = fun _ => 0 := funext h2'
  have ha1 : t.touchAddr ins = 0 := touchAddr_sessGen hins
  have ha2 : t2.touchAddr ins = 0 := touchAddr_sessGen hins
  have hc := cellBases_eq_of_reg_zero_sessGen h1 h2 hins
  simp only [TCtl.touchOf, hpc, hpc', hf1, hf2, hf1', hf2', ha1, ha2, hc, htaken]

/-- Emitting the ask from an invariant control at `1` leaves the strengthened
    invariant, with the ask's pinned view and touch. -/
theorem sessGenBInvD_emit_ask {outFirst : Bool} {hw : Hw} {t : TCtl}
    (ho : outFirst = false) (ht : SessGenBInvD outFirst hw t) (hpc : t.pc = 1)
    {dm w : Nat} (hdm : dm = 0) :
    SessGenBInvD outFirst hw { t.next with owed := some (⟨.ask 0, t.view (.ask 0),
      t.touchOf t.next (.ask 0), hw.timingCell dm, w, false⟩ : Pending) } := by
  subst ho
  have htreg : ∀ r, t.reg r = 0 := sessGenBInvD_reg_zero ht
  obtain ⟨hB, hr2, hmsg, -⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hB
  have hfreg : t.reg = fun _ => 0 := funext htreg
  have hpcnext : t.next.pc = 2 := by
    show t.pc + 1 = 2
    rw [hpc]
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩, hr2, hmsg, ?_⟩
  · exact Or.inr (Or.inl ⟨_, rfl, rfl, rfl, hpcnext⟩)
  · intro p' hp'
    have hpe : p' = ⟨.ask 0, t.view (.ask 0), t.touchOf t.next (.ask 0),
        hw.timingCell dm, w, false⟩ := (Option.some.inj hp').symm
    subst hpe
    refine ⟨congrArg hw.timingCell hdm, ?_, (fun hins => by cases hins),
      (fun hins => by cases hins), (fun hins => by cases hins), (fun hins => by cases hins)⟩
    intro _
    constructor
    · have htaddr : t.touchAddr (.ask 0) = 0 :=
        touchAddr_sessGen (Or.inl rfl)
      have hcell : t.cellBases (.ask 0) = [0] :=
        cellBases_sessGen_at (htreg 0) (Or.inl rfl)
      simp only [TCtl.view, hpc, hfreg, htaddr, hcell]
    · have hfregnext : t.next.reg = fun _ => 0 := funext htreg
      have htaddr : t.touchAddr (.ask 0) = 0 :=
        touchAddr_sessGen (Or.inl rfl)
      have hcell : t.cellBases (.ask 0) = [0] :=
        cellBases_sessGen_at (htreg 0) (Or.inl rfl)
      have htaken : t.next.takenPayload (.ask 0) = 0 :=
        takenPayload_sessGen (Or.inl rfl)
      simp only [TCtl.touchOf, hpc, hpcnext, hfreg, hfregnext, htaddr, hcell, htaken]

/-- Emitting the head send from an invariant control at `1` leaves the
    strengthened invariant, with the send's pinned view and touch. -/
theorem sessGenBInvD_emit_sendHead {outFirst : Bool} {hw : Hw} {t : TCtl}
    (ho : outFirst = true) (ht : SessGenBInvD outFirst hw t) (hpc : t.pc = 1)
    {dm w : Nat} (hdm : dm = 0) :
    SessGenBInvD outFirst hw { t.next with owed := some (⟨.send 0 2 0 0 false none, t.view (.send 0 2 0 0 false none),
      t.touchOf t.next (.send 0 2 0 0 false none), hw.timingCell dm, w, false⟩ :
      Pending) } := by
  subst ho
  have htreg : ∀ r, t.reg r = 0 := sessGenBInvD_reg_zero ht
  obtain ⟨hB, hr2, hmsg, -⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hB
  have hfreg : t.reg = fun _ => 0 := funext htreg
  have hpcnext : t.next.pc = 2 := by
    show t.pc + 1 = 2
    rw [hpc]
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩, hr2, hmsg, ?_⟩
  · exact Or.inr (Or.inl ⟨_, rfl, rfl, rfl, hpcnext⟩)
  · intro p' hp'
    have hpe : p' = ⟨.send 0 2 0 0 false none, t.view (.send 0 2 0 0 false none),
        t.touchOf t.next (.send 0 2 0 0 false none), hw.timingCell dm, w, false⟩ :=
      (Option.some.inj hp').symm
    subst hpe
    refine ⟨congrArg hw.timingCell hdm, (fun hins => by cases hins),
      (fun hins => by cases hins), (fun hins => by cases hins), ?_,
      (fun hins => by cases hins)⟩
    intro _
    refine Or.inl ⟨?_, ?_⟩
    · have htaddr : t.touchAddr (.send 0 2 0 0 false none) = 0 :=
        touchAddr_sessGen (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have hcell : t.cellBases (.send 0 2 0 0 false none) = [] :=
        cellBases_sessGen_other (Or.inr (Or.inl rfl))
      simp only [TCtl.view, hpc, hfreg, htaddr, hcell]
    · have hfregnext : t.next.reg = fun _ => 0 := funext htreg
      have htaddr : t.touchAddr (.send 0 2 0 0 false none) = 0 :=
        touchAddr_sessGen (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have hcell : t.cellBases (.send 0 2 0 0 false none) = [] :=
        cellBases_sessGen_other (Or.inr (Or.inl rfl))
      have htaken : t.next.takenPayload (.send 0 2 0 0 false none) = 0 :=
        takenPayload_sessGen (Or.inr (Or.inr (Or.inl rfl)))
      simp only [TCtl.touchOf, hpc, hpcnext, hfreg, hfregnext, htaddr, hcell, htaken]

/-- Emitting the loop send from an invariant control at `4` leaves the
    strengthened invariant, with the send's pinned view and touch. -/
theorem sessGenBInvD_emit_sendLoop {outFirst : Bool} {hw : Hw} {t : TCtl}
    (ht : SessGenBInvD outFirst hw t) (hpc : t.pc = 4) {dm w : Nat} (hdm : dm = 0) :
    SessGenBInvD outFirst hw { t.next with owed := some (⟨.send 0 2 0 0 false none, t.view (.send 0 2 0 0 false none),
      t.touchOf t.next (.send 0 2 0 0 false none), hw.timingCell dm, w, false⟩ :
      Pending) } := by
  have htreg : ∀ r, t.reg r = 0 := sessGenBInvD_reg_zero ht
  obtain ⟨hB, hr2, hmsg, -⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hB
  have hfreg : t.reg = fun _ => 0 := funext htreg
  have hpcnext : t.next.pc = 5 := by
    show t.pc + 1 = 5
    rw [hpc]
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩, hr2, hmsg, ?_⟩
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨_, rfl, rfl, rfl, hpcnext⟩
  · intro p' hp'
    have hpe : p' = ⟨.send 0 2 0 0 false none, t.view (.send 0 2 0 0 false none),
        t.touchOf t.next (.send 0 2 0 0 false none), hw.timingCell dm, w, false⟩ :=
      (Option.some.inj hp').symm
    subst hpe
    refine ⟨congrArg hw.timingCell hdm, (fun hins => by cases hins),
      (fun hins => by cases hins), (fun hins => by cases hins), ?_,
      (fun hins => by cases hins)⟩
    intro _
    refine Or.inr ⟨?_, ?_⟩
    · have htaddr : t.touchAddr (.send 0 2 0 0 false none) = 0 :=
        touchAddr_sessGen (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have hcell : t.cellBases (.send 0 2 0 0 false none) = [] :=
        cellBases_sessGen_other (Or.inr (Or.inl rfl))
      simp only [TCtl.view, hpc, hfreg, htaddr, hcell]
    · have hfregnext : t.next.reg = fun _ => 0 := funext htreg
      have htaddr : t.touchAddr (.send 0 2 0 0 false none) = 0 :=
        touchAddr_sessGen (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have hcell : t.cellBases (.send 0 2 0 0 false none) = [] :=
        cellBases_sessGen_other (Or.inr (Or.inl rfl))
      have htaken : t.next.takenPayload (.send 0 2 0 0 false none) = 0 :=
        takenPayload_sessGen (Or.inr (Or.inr (Or.inl rfl)))
      simp only [TCtl.touchOf, hpc, hpcnext, hfreg, hfregnext, htaddr, hcell, htaken]

/-- The silent take-none from an invariant control at `2` leaves the
    strengthened invariant, with the take's pinned view and touch. -/
theorem sessGenBInvD_silent_take {outFirst : Bool} {hw : Hw} {t : TCtl}
    (ht : SessGenBInvD outFirst hw t) (hpc : t.pc = 2) {dm w : Nat} (hdm : dm = 0) :
    SessGenBInvD outFirst hw
      { t with msg := fun r => if r = 1 then none else t.msg r,
          msgLab := fun r => if r = 1 then joinLabel (t.lab 0) t.ctlLab else t.msgLab r,
          pc := t.pc + 1,
          owed := some (⟨.take 1 0, t.view (.take 1 0),
          t.touchOf { t with msg := fun r => if r = 1 then none else t.msg r,
            msgLab := fun r => if r = 1 then joinLabel (t.lab 0) t.ctlLab else t.msgLab r,
            pc := t.pc + 1 } (.take 1 0), hw.timingCell dm, w, false⟩ : Pending) } := by
  have htreg : ∀ r, t.reg r = 0 := sessGenBInvD_reg_zero ht
  obtain ⟨hB, hr2, hmsg, -⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hB
  have hfreg : t.reg = fun _ => 0 := funext htreg
  have hctlLab : t.ctlLab = 0 := by
    simp only [TCtl.ctlLab, h5, List.foldl_nil]
  have hpc3 : t.pc + 1 = 3 := by rw [hpc]
  refine ⟨⟨h1, h2, h3, ?_, h5, ?_, ?_, ?_⟩, hr2, ?_, ?_⟩
  · intro r
    by_cases hr1 : r = 1
    · subst hr1
      show joinLabel (t.lab 0) t.ctlLab = 0
      rw [h3 0, hctlLab]
      exact joinLabel_zero_zero
    · simp only [hr1, ↓reduceIte]
      exact h4 r
  · intro r hr
    simp only [hr, ↓reduceIte]
    exact h6 r hr
  · intro p m hm
    change (none : Option (Nat × Message)) = some (p, m) at hm
    cases hm
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, hpc3⟩)))
  · intro r
    by_cases hr1 : r = 1
    · subst hr1
      simp only [↓reduceIte]
    · simp only [hr1, ↓reduceIte]
      exact hmsg r
  · intro p' hp'
    have hpe : p' = ⟨.take 1 0, t.view (.take 1 0),
        t.touchOf { t with msg := fun r => if r = 1 then none else t.msg r,
          msgLab := fun r => if r = 1 then joinLabel (t.lab 0) t.ctlLab else t.msgLab r,
          pc := t.pc + 1 } (.take 1 0), hw.timingCell dm, w, false⟩ :=
      (Option.some.inj hp').symm
    subst hpe
    refine ⟨congrArg hw.timingCell hdm, (fun hins => by cases hins), ?_,
      (fun hins => by cases hins), (fun hins => by cases hins),
      (fun hins => by cases hins)⟩
    intro _
    constructor
    · have htaddr : t.touchAddr (.take 1 0) = 0 :=
        touchAddr_sessGen (Or.inr (Or.inl rfl))
      have hcell : t.cellBases (.take 1 0) = [0] :=
        cellBases_sessGen_at (htreg 0) (Or.inr rfl)
      simp only [TCtl.view, hpc, hfreg, htaddr, hcell]
    · have hfregpost : ({ t with msg := fun r => if r = 1 then none else t.msg r,
          msgLab := fun r => if r = 1 then joinLabel (t.lab 0) t.ctlLab else t.msgLab r,
          pc := t.pc + 1 } : TCtl).reg = fun _ => 0 := funext htreg
      have htaddr : t.touchAddr (.take 1 0) = 0 :=
        touchAddr_sessGen (Or.inr (Or.inl rfl))
      have hcell : t.cellBases (.take 1 0) = [0] :=
        cellBases_sessGen_at (htreg 0) (Or.inr rfl)
      have htaken : ({ t with msg := fun r => if r = 1 then none else t.msg r,
          msgLab := fun r => if r = 1 then joinLabel (t.lab 0) t.ctlLab else t.msgLab r,
          pc := t.pc + 1 } : TCtl).takenPayload (.take 1 0) = 0 := by
        show ((({ t with msg := fun r => if r = 1 then none else t.msg r,
          msgLab := fun r => if r = 1 then joinLabel (t.lab 0) t.ctlLab else t.msgLab r,
          pc := t.pc + 1 } : TCtl).msg 1).map (fun p => p.2.payload)).getD 0 = 0
        simp only [↓reduceIte, Option.map_none, Option.getD_none]
      simp only [TCtl.touchOf, hpc, hpc3, hfreg, hfregpost, htaddr, hcell, htaken]

/-- The silent payload read from an invariant control at `3` leaves the
    strengthened invariant, with the payload read's pinned view and touch. -/
theorem sessGenBInvD_silent_msgPayload {outFirst : Bool} {hw : Hw} {t : TCtl}
    (ht : SessGenBInvD outFirst hw t) (hpc : t.pc = 3) {dm w : Nat} (hdm : dm = 0) :
    SessGenBInvD outFirst hw
      { (t.put 2 ((t.msg 1).elim 0 fun p => p.2.payload)
          (joinLabel (joinLabel ((t.msg 1).elim 0 fun p => p.2.label) (t.msgLab 1))
            t.ctlLab)).next with
        owed := some (⟨.msgPayload 2 1, t.view (.msgPayload 2 1),
          t.touchOf (t.put 2 ((t.msg 1).elim 0 fun p => p.2.payload)
            (joinLabel (joinLabel ((t.msg 1).elim 0 fun p => p.2.label) (t.msgLab 1))
              t.ctlLab)).next (.msgPayload 2 1), hw.timingCell dm, w, false⟩ :
          Pending) } := by
  have htreg : ∀ r, t.reg r = 0 := sessGenBInvD_reg_zero ht
  obtain ⟨hB, hr2, hmsg, -⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hB
  have hfreg : t.reg = fun _ => 0 := funext htreg
  have hmsg1 : t.msg 1 = none := hmsg 1
  have hctlLab : t.ctlLab = 0 := by
    simp only [TCtl.ctlLab, h5, List.foldl_nil]
  have hpc4 : t.pc + 1 = 4 := by rw [hpc]
  have hregpost : ∀ r, ((t.put 2 ((t.msg 1).elim 0 fun p => p.2.payload)
      (joinLabel (joinLabel ((t.msg 1).elim 0 fun p => p.2.label) (t.msgLab 1))
        t.ctlLab)).next).reg r = 0 := by
    intro r
    by_cases hr2' : r = 2
    · subst hr2'
      simp only [TCtl.next, TCtl.put, hmsg1, Option.elim_none, ↓reduceIte]
    · simp only [TCtl.next, TCtl.put, hr2', ↓reduceIte]
      exact htreg r
  refine ⟨⟨?_, ?_, ?_, h4, h5, h6, h7, ?_⟩, hregpost 2, hmsg, ?_⟩
  · intro r hr
    have hr2'' : r ≠ 2 := hr
    have hpost := hregpost r
    rw [hpost]
  · rw [hregpost 2]
    exact pow_pos (show (0 : Nat) < 2 by omega) 64
  · intro r
    by_cases hr2' : r = 2
    · subst hr2'
      simp only [TCtl.next, TCtl.put, hmsg1, Option.elim_none, h4 1, hctlLab,
        joinLabel_zero_zero]
    · simp only [TCtl.next, TCtl.put, hr2', ↓reduceIte]
      exact h3 r
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨_, rfl, rfl, rfl, hpc4⟩)))))
  · intro p' hp'
    have hpe : p' = ⟨.msgPayload 2 1, t.view (.msgPayload 2 1),
        t.touchOf (t.put 2 ((t.msg 1).elim 0 fun p => p.2.payload)
          (joinLabel (joinLabel ((t.msg 1).elim 0 fun p => p.2.label) (t.msgLab 1))
            t.ctlLab)).next (.msgPayload 2 1), hw.timingCell dm, w, false⟩ :=
      (Option.some.inj hp').symm
    subst hpe
    refine ⟨congrArg hw.timingCell hdm, (fun hins => by cases hins),
      (fun hins => by cases hins), ?_, (fun hins => by cases hins),
      (fun hins => by cases hins)⟩
    intro _
    constructor
    · have htaddr : t.touchAddr (.msgPayload 2 1) = 0 :=
        touchAddr_sessGen (Or.inr (Or.inr (Or.inl rfl)))
      have hcell : t.cellBases (.msgPayload 2 1) = [] :=
        cellBases_sessGen_other (Or.inl rfl)
      simp only [TCtl.view, hpc, hfreg, htaddr, hcell]
    · have hfregpost : ((t.put 2 ((t.msg 1).elim 0 fun p => p.2.payload)
          (joinLabel (joinLabel ((t.msg 1).elim 0 fun p => p.2.label) (t.msgLab 1))
            t.ctlLab)).next).reg = fun _ => 0 := funext hregpost
      have htaddr : t.touchAddr (.msgPayload 2 1) = 0 :=
        touchAddr_sessGen (Or.inr (Or.inr (Or.inl rfl)))
      have hcell : t.cellBases (.msgPayload 2 1) = [] :=
        cellBases_sessGen_other (Or.inl rfl)
      have htaken : ((t.put 2 ((t.msg 1).elim 0 fun p => p.2.payload)
          (joinLabel (joinLabel ((t.msg 1).elim 0 fun p => p.2.label) (t.msgLab 1))
            t.ctlLab)).next).takenPayload (.msgPayload 2 1) = 0 :=
        takenPayload_sessGen (Or.inr (Or.inl rfl))
      have hpcpost : ((t.put 2 ((t.msg 1).elim 0 fun p => p.2.payload)
          (joinLabel (joinLabel ((t.msg 1).elim 0 fun p => p.2.label) (t.msgLab 1))
            t.ctlLab)).next).pc = 4 := by
        show t.pc + 1 = 4
        rw [hpc]
      simp only [TCtl.touchOf, hpc, hpcpost, hfreg, hfregpost, htaddr, hcell, htaken]

/-- The silent jump from an invariant control at `5` leaves the strengthened
    invariant, with the jump's pinned view and touch. -/
theorem sessGenBInvD_silent_jump {outFirst : Bool} {hw : Hw} {t : TCtl}
    (ht : SessGenBInvD outFirst hw t) (hpc : t.pc = 5) {dm w : Nat} (hdm : dm = 0) :
    SessGenBInvD outFirst hw
      { t with pc := 2,
        owed := some (⟨.jump 2, t.view (.jump 2), t.touchOf { t with pc := 2 } (.jump 2),
          hw.timingCell dm, w, false⟩ : Pending) } := by
  have htreg : ∀ r, t.reg r = 0 := sessGenBInvD_reg_zero ht
  obtain ⟨hB, hr2, hmsg, -⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hB
  have hfreg : t.reg = fun _ => 0 := funext htreg
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩, hr2, hmsg, ?_⟩
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨_, rfl, rfl, rfl, rfl⟩
  · intro p' hp'
    have hpe : p' = ⟨.jump 2, t.view (.jump 2), t.touchOf { t with pc := 2 } (.jump 2),
        hw.timingCell dm, w, false⟩ := (Option.some.inj hp').symm
    subst hpe
    refine ⟨congrArg hw.timingCell hdm, (fun hins => by cases hins),
      (fun hins => by cases hins), (fun hins => by cases hins),
      (fun hins => by cases hins), ?_⟩
    intro _
    constructor
    · have htaddr : t.touchAddr (.jump 2) = 0 :=
        touchAddr_sessGen (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      have hcell : t.cellBases (.jump 2) = [] :=
        cellBases_sessGen_other (Or.inr (Or.inr rfl))
      simp only [TCtl.view, hpc, hfreg, htaddr, hcell]
    · have hfregpost : ({ t with pc := 2 } : TCtl).reg = fun _ => 0 := funext htreg
      have htaddr : t.touchAddr (.jump 2) = 0 :=
        touchAddr_sessGen (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      have hcell : t.cellBases (.jump 2) = [] :=
        cellBases_sessGen_other (Or.inr (Or.inr rfl))
      have htaken : ({ t with pc := 2 } : TCtl).takenPayload (.jump 2) = 0 :=
        takenPayload_sessGen (Or.inr (Or.inr (Or.inr rfl)))
      simp only [TCtl.touchOf, hpc, hfreg, hfregpost, htaddr, hcell, htaken]

end Gabbro.Core.Goal.M1.Session4
