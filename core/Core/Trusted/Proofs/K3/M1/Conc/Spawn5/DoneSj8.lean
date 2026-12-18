module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn5.DoneSj7

@[expose] public section

namespace Gabbro.Core.Goal.M1.Spawn5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.ProbB
open Gabbro.Core.Goal

/-!
  The finished-thread appendage at `p_spawnjoin` context `0` owing a tick or a
  touch (assignment K3-W6 r5): finish the owed instruction, then append from
  the next address by `sj_done_append_none_true`.
-/

/-- Appending to a finished thread of context `0` at `p_spawnjoin` that owes
    its tick, to the next send. -/
theorem sj_done_append_tick_true {C : Code} (hF : SjInstrTableF C) {hw : Hw}
    {L : List Ev} {dom0 : Ctx → Nat} (hdom0 : dom0 0 = 0)
    {dur : Option (Nat × Nat)} {qlab : Nat → Nat}
    (hL : ∀ e ∈ L, SjBEventForm qlab e) {t : TCtl} {p : Pending}
    (ht : SjBInv0 t) (hown : t.owed = some p) (htk : p.ticked = false)
    (hcombos : (p.ins = .const 0 1 ∧ t.pc = 5) ∨
      (p.ins = .send 0 0 0 0 false none ∧
        (t.pc = 6 ∨ t.pc = 8 ∨ t.pc = 10 ∨ t.pc = 13)) ∨
      (p.ins = .spawn 0 0 ∧ t.pc = 7) ∨ (p.ins = .join 0 ∧ t.pc = 9) ∨
      (p.ins = .jump 12 ∧ t.pc = 12)) :
    ∃ (tu : TCtl) (tail : List Ev),
      CtrlRel t tu ∧ (∀ e ∈ tail, SjTailForm e) ∧
      (∃ (k : Nat) (e : Ev), tail[k]? = some e ∧
        e = .send 0 ⟨1, 0, 1⟩ 0 false none) ∧ (∀ e ∈ tail, e ≠ .crash) ∧
      Thread (Execution.ofList (L ++ tail) dom0 dur) C hw 0 tu
        (idxList L.length tail) := by
  have ht' : SjBInv0 t := ht
  obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
  have htfin : SjBInv0 { t with owed := some { p with w := cellFold p.cell L } } :=
    ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
      Or.inr (Or.inl ⟨_, rfl, htk, hcombos⟩)⟩
  have ht1t : SjBInv0 { t with owed := some (Pending.mk p.ins p.view p.touch p.cell
      (cellFold p.cell L) true) } :=
    sjBInv0_pres_tick (t := { t with owed := some { p with w := cellFold p.cell L } })
      (p := { p with w := cellFold p.cell L }) rfl htk htfin
  have ht1 : SjBInv0 { t with owed := none } :=
    sjBInv0_pres_touch (t := { t with owed := some (Pending.mk p.ins p.view p.touch p.cell
        (cellFold p.cell L) true) })
      (p := Pending.mk p.ins p.view p.touch p.cell (cellFold p.cell L) true) rfl rfl ht1t
  obtain ⟨tickEv, touchEv, hthFin, htick, htouch, hrelFin⟩ :=
    thread_append_finish_tick (C := C) (L := L) (dom0 := dom0) (dur := dur) hown htk
  have hL' : ∀ e ∈ L ++ [tickEv, touchEv], SjBEventForm qlab e := by
    intro e he
    rcases List.mem_append.mp he with hh | hh
    · exact hL e hh
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · rw [htick]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
      · rw [htouch]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
  have hpcCases : { t with owed := none }.pc = 4 ∨ { t with owed := none }.pc = 5 ∨
      { t with owed := none }.pc = 6 ∨ { t with owed := none }.pc = 7 ∨
      { t with owed := none }.pc = 8 ∨ { t with owed := none }.pc = 9 ∨
      { t with owed := none }.pc = 10 ∨ { t with owed := none }.pc = 12 ∨
      { t with owed := none }.pc = 13 := by
    show t.pc = 4 ∨ t.pc = 5 ∨ t.pc = 6 ∨ t.pc = 7 ∨ t.pc = 8 ∨ t.pc = 9 ∨
      t.pc = 10 ∨ t.pc = 12 ∨ t.pc = 13
    rcases hcombos with ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ <;> omega
  obtain ⟨tailPc, hformsP, ⟨k, e, hk, he⟩, hnocP, hthP⟩ :=
    sj_done_append_none_true hF hdom0 hL' ht1 rfl hpcCases
  have hList : (L ++ [tickEv, touchEv]) ++ tailPc = L ++ ([tickEv, touchEv] ++ tailPc) :=
    List.append_assoc _ _ _
  have hLen : List.length (L ++ [tickEv, touchEv]) = L.length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hList, hLen] at hthP
  have huarch1 : (Execution.ofList (L ++ ([tickEv, touchEv] ++ tailPc)) dom0 dur).uarchAt
      (L.length + 1) p.cell = cellFold p.cell L := by
    have h1 := uarchAt_append_add_term (dom0 := dom0) (dur := dur) (L := L)
      (tail := [tickEv, touchEv] ++ tailPc) 1 p.cell
    rw [h1]
    exact cellFold_append_single_none (by rw [htick]; rfl)
  have hderTouch : Thread (Execution.ofList (L ++ ([tickEv, touchEv] ++ tailPc)) dom0 dur)
      C hw 0 { t with owed := some { { p with w := cellFold p.cell L } with ticked := true } }
      ((L.length + 1, .touch 0 p.cell (hw.touch
        ((Execution.ofList (L ++ ([tickEv, touchEv] ++ tailPc)) dom0 dur).uarchAt
          (L.length + 1) p.cell) p.ins p.touch)) :: idxList (L.length + 2) tailPc) := by
    refine Thread.touch (p := { { p with w := cellFold p.cell L } with ticked := true }) ?_ ?_ ?_
    · rfl
    · rfl
    · exact hthP
  have heqTouch : hw.touch ((Execution.ofList (L ++ ([tickEv, touchEv] ++ tailPc))
        dom0 dur).uarchAt (L.length + 1) p.cell) p.ins p.touch =
      hw.touch (cellFold p.cell L) p.ins p.touch := by
    rw [huarch1]
  rw [heqTouch] at hderTouch
  have hevEq : ((L.length + 1, .touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)) ::
        idxList (L.length + 2) tailPc) =
      idxList (L.length + 1) ([touchEv] ++ tailPc) := by
    show ((L.length + 1, .touch 0 p.cell (hw.touch (cellFold p.cell L) p.ins p.touch)) ::
        idxList (L.length + 2) tailPc) =
      ((L.length + 1, touchEv) :: idxList (L.length + 2) tailPc)
    rw [htouch]
  rw [hevEq] at hderTouch
  refine ⟨{ t with owed := some { p with w := cellFold p.cell L } },
    [tickEv, touchEv] ++ tailPc, hrelFin, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with hh | hh
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · rw [htick]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))
      · rw [htouch]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
    · exact hformsP e hh
  · refine ⟨k + 2, e, ?_, he⟩
    rw [List.getElem?_append_right (show ([tickEv, touchEv] : List Ev).length ≤ k + 2 by
      simp only [List.length_cons, List.length_nil]; omega)]
    simp only [List.length_cons, List.length_nil]
    rw [show k + 2 - 2 = k by omega]
    exact hk
  · intro e he hcr
    subst hcr
    rcases List.mem_append.mp he with hh | hh
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hh
      rw [htick, htouch] at hh
      simp only [reduceCtorEq, or_false] at hh
    · exact hnocP _ hh rfl
  · rw [htick, htouch] at hderTouch
    rw [htick, htouch]
    refine Thread.tick (p := { p with w := cellFold p.cell L }) ?_ htk ?_ ?_
    · rfl
    · exact uarchAt_append_take_term
    · exact hderTouch

/-- Appending to a finished thread of context `0` at `p_spawnjoin` that owes
    its touch, to the next send. -/
theorem sj_done_append_touch_true {C : Code} (hF : SjInstrTableF C) {hw : Hw}
    {L : List Ev} {dom0 : Ctx → Nat} (hdom0 : dom0 0 = 0)
    {dur : Option (Nat × Nat)} {qlab : Nat → Nat}
    (hL : ∀ e ∈ L, SjBEventForm qlab e) {t : TCtl} {p : Pending}
    (ht : SjBInv0 t) (hown : t.owed = some p) (htk : p.ticked = true)
    (hcombos : (p.ins = .const 0 1 ∧ t.pc = 5) ∨
      (p.ins = .send 0 0 0 0 false none ∧
        (t.pc = 6 ∨ t.pc = 8 ∨ t.pc = 10 ∨ t.pc = 13)) ∨
      (p.ins = .spawn 0 0 ∧ t.pc = 7) ∨ (p.ins = .join 0 ∧ t.pc = 9) ∨
      (p.ins = .jump 12 ∧ t.pc = 12)) :
    ∃ (tu : TCtl) (tail : List Ev),
      CtrlRel t tu ∧ (∀ e ∈ tail, SjTailForm e) ∧
      (∃ (k : Nat) (e : Ev), tail[k]? = some e ∧
        e = .send 0 ⟨1, 0, 1⟩ 0 false none) ∧ (∀ e ∈ tail, e ≠ .crash) ∧
      Thread (Execution.ofList (L ++ tail) dom0 dur) C hw 0 tu
        (idxList L.length tail) := by
  have ht1 : SjBInv0 { t with owed := none } :=
    sjBInv0_pres_touch hown htk ht
  obtain ⟨touchEv, hthFin, htouch⟩ :=
    thread_append_finish_touch (C := C) (L := L) (dom0 := dom0) (dur := dur) hown htk
  have hL' : ∀ e ∈ L ++ [touchEv], SjBEventForm qlab e := by
    intro e he
    rcases List.mem_append.mp he with hh | hh
    · exact hL e hh
    · simp only [List.mem_singleton] at hh
      subst hh
      rw [htouch]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
  have hpcCases : { t with owed := none }.pc = 4 ∨ { t with owed := none }.pc = 5 ∨
      { t with owed := none }.pc = 6 ∨ { t with owed := none }.pc = 7 ∨
      { t with owed := none }.pc = 8 ∨ { t with owed := none }.pc = 9 ∨
      { t with owed := none }.pc = 10 ∨ { t with owed := none }.pc = 12 ∨
      { t with owed := none }.pc = 13 := by
    show t.pc = 4 ∨ t.pc = 5 ∨ t.pc = 6 ∨ t.pc = 7 ∨ t.pc = 8 ∨ t.pc = 9 ∨
      t.pc = 10 ∨ t.pc = 12 ∨ t.pc = 13
    rcases hcombos with ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ <;> omega
  obtain ⟨tailPc, hformsP, ⟨k, e, hk, he⟩, hnocP, hthP⟩ :=
    sj_done_append_none_true hF hdom0 hL' ht1 rfl hpcCases
  have hList : (L ++ [touchEv]) ++ tailPc = L ++ ([touchEv] ++ tailPc) := by
    rw [List.append_assoc]
  have hLen : List.length (L ++ [touchEv]) = L.length + 1 := by
    simp only [List.length_append, List.length_singleton]
  rw [hList, hLen] at hthP
  have huarch : (Execution.ofList (L ++ ([touchEv] ++ tailPc)) dom0 dur).uarchAt
      L.length p.cell = cellFold p.cell L := by
    have h0 := uarchAt_append_add_term (dom0 := dom0) (dur := dur) (L := L)
      (tail := [touchEv] ++ tailPc) 0 p.cell
    simpa only [List.take_zero, List.append_nil, Nat.add_zero] using h0
  have hder : Thread (Execution.ofList (L ++ ([touchEv] ++ tailPc)) dom0 dur) C hw 0 t
      ((L.length, .touch 0 p.cell (hw.touch
        ((Execution.ofList (L ++ ([touchEv] ++ tailPc)) dom0 dur).uarchAt L.length p.cell)
        p.ins p.touch)) :: idxList (L.length + 1) tailPc) :=
    Thread.touch hown htk hthP
  have hevEq : ((L.length, .touch 0 p.cell (hw.touch
        ((Execution.ofList (L ++ ([touchEv] ++ tailPc)) dom0 dur).uarchAt L.length p.cell)
        p.ins p.touch)) :: idxList (L.length + 1) tailPc) =
      idxList L.length ([touchEv] ++ tailPc) := by
    show ((L.length, .touch 0 p.cell (hw.touch
        ((Execution.ofList (L ++ ([touchEv] ++ tailPc)) dom0 dur).uarchAt L.length p.cell)
        p.ins p.touch)) :: idxList (L.length + 1) tailPc) =
      ((L.length, touchEv) :: idxList (L.length + 1) tailPc)
    rw [huarch, htouch]
  rw [hevEq] at hder
  refine ⟨t, [touchEv] ++ tailPc, Or.inl rfl, ?_, ?_, ?_, hder⟩
  · intro e he
    rcases List.mem_append.mp he with hh | hh
    · simp only [List.mem_singleton] at hh
      subst hh
      rw [htouch]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
    · exact hformsP e hh
  · refine ⟨k + 1, e, ?_, he⟩
    rw [List.getElem?_append_right (show ([touchEv] : List Ev).length ≤ k + 1 by
      simp only [List.length_singleton]; omega)]
    simp only [List.length_singleton]
    rw [show k + 1 - 1 = k by omega]
    exact hk
  · intro e he hcr
    subst hcr
    rcases List.mem_append.mp he with hh | hh
    · simp only [List.mem_singleton] at hh
      rw [htouch] at hh
      simp only [reduceCtorEq] at hh
    · exact hnocP _ hh rfl

end Gabbro.Core.Goal.M1.Spawn5
