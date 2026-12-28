module

public import Core.Trusted.Proofs.Satisfied.Raise.Order

/-
  The run of the text: a program of every model that elaborates it to its instructions reaches it on hardware that
  keeps the rows it selects, and goes on fairly, where the hardware delivers the lines of the interrupt controller
  the text declares (`tick_program`).
-/

public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- The devices of the text; the raises of the timer keep the order of its writes, for the text selects row 45. -/
theorem tick_devices : devicesOfText tickText = [(.timer, 1, { (paramsOf []).normalize with ordered := true }),
    (.interruptController, 2, { (paramsOf []).normalize with ordered := true })] := by
  have hord : messageOrderedText tickText = true := by
    rw [messageOrderedText, tick_lines]
    rfl
  rw [devicesOfText, hord, tick_lines]
  rfl

/-- The declarations and the placed code of the text have what the run needs, in every model that elaborates it to these
    instructions. -/
theorem tick_ticks (M : CodeModel) (hM : M.elaborate tickText = ⟨fun pc => tickInstrs[pc]?, fun _ => 0⟩) :
    Ticks (M.code tickText) (M.decl tickText) := by
  have hbase : deviceBaseOfText tickText = 2 ^ 40 := by
    rw [deviceBaseOfText, tick_lines]
    rfl
  obtain ⟨dev, hdev⟩ : ∃ dev : List Instr, M.code tickText = LibAB.link (LibAB.link
      ⟨fun pc => tickInstrs[pc]?, fun _ => 0⟩ (LibAB.Code.ofList (LibAB.timerProgram 0 true) fun _ => 0) (2 ^ 40)
        fun c => c == 1) (LibAB.Code.ofList dev fun _ => 0)
      (2 ^ 40 + (LibAB.timerProgram 0 true).length) fun c => c == 2 := by
    rw [CodeModel.code, hM, tick_devices, hbase, LibAB.withDevices, LibAB.withDevices, LibAB.withDevices]
    exact ⟨_, rfl⟩
  have hl : (LibAB.timerProgram 0 true).length = 18 := rfl
  rw [hl] at hdev
  refine ⟨fun i hi => ?_, fun i hi => ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hdev]
    exact (if_pos (Nat.lt_trans hi (by omega))).trans (if_pos (Nat.lt_trans hi (by omega)))
  · rw [hdev]
    refine (if_pos (Nat.add_lt_add_left hi _)).trans ((if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _))).trans ?_)
    rw [Nat.add_sub_cancel_left]
    rfl
  · rw [hdev]
    rfl
  · rw [hdev]
    exact Nat.zero_add _
  all_goals
    simp only [CodeModel.decl, Decl.ofText, tick_lines]
    rfl

/-- **The program that waits for its timer.** In every model that elaborates the text to its instructions, on hardware
    that keeps every row the text selects, among them 45, 54 and 56, the
    program reaches a run in which a raise and a look
    at the line order what the timer did before what the driver does, and the run goes on fairly for ever; the text
    declares an interrupt controller, so that the promise of row 54 is about one. -/
theorem tick_program (M : CodeModel) (hM : M.elaborate tickText = ⟨fun pc => tickInstrs[pc]?, fun _ => 0⟩)
    (hP : M.pool tickText = none) : ∃ h es u, M.rowsHold tickText h ∧ h.messageOrdered = true ∧ h.lineDelivered = true ∧
      (M.decl tickText).delivers 2 = true ∧ ReachesBy (M.step tickText h) (M.init tickText) es u ∧
      (∃ s₀ s₁ s₂ s₃ n e₀ e₁ e₂ e₃, emitted CEv.emit es = tickRun s₀ s₁ s₂ s₃ n e₀ e₁ e₂ e₃ ∧
        TickEvents e₀ e₁ e₂ e₃) ∧ deviceSync (emitted CEv.emit es) 58 61 ∧
      ∃ state label, IsInfRun (M.code tickText) (M.decl tickText) h (M.init tickText) state label ∧
        FairRun (M.code tickText) (M.decl tickText) h state label ∧ state es.length = u := by
  obtain ⟨h, hc⟩ := Hw.CryptoOk_erfuellbar
  have hk : ∀ i ∈ rowsOfText tickText, Kept i := by
    have hr : rowsOfText tickText = [7, 9, 13, 18, 19, 21, 22, 24, 25, 26, 27, 28, 31, 32, 45, 54, 56, 29, 30] := by
      rw [rowsOfText, tick_lines]
      rfl
    rw [hr]
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> exact ⟨nofun, nofun, nofun⟩
  have hd : durableOfText tickText = none := by
    rw [durableOfText, tick_lines]
    rfl
  have h0 : M.initDom tickText 0 = 0 := by
    simp only [CodeModel.initDom, domainsOfText, headOfText, familiesOfText, tick_lines]
    rfl
  obtain ⟨es, u, hr, s₀, s₁, s₂, s₃, n, e₀, e₁, e₂, e₃, hs, E⟩ := tick_run (tick_ticks M hM)
    { h with pool := M.pool tickText } hP
    (((S.osCatalogue (osOfText tickText)).map fun c => c.io.blind).getD false) (M.decl tickText).level
    (M.decl tickText).reveal (M.initDom tickText) h0
  have hr' : ReachesBy (M.step tickText (goodHw { h with pool := M.pool tickText }
      (((S.osCatalogue (osOfText tickText)).map fun c => c.io.blind).getD false) (M.decl tickText).level
      (M.decl tickText).reveal)) (M.init tickText) es u := by
    rw [CodeModel.init, hd]
    exact hr
  obtain ⟨state, label, i1, i2, i3, -⟩ := fairRun_after hr' fun _ c shp _ hm => by
    have hm' : Step.preempt (busSide c) c shp ∈ emitted CEv.emit es := List.mem_flatMap.mpr ⟨_, hm, List.mem_cons_self⟩
    have hall : ((tickRun s₀ s₁ s₂ s₃ n e₀ e₁ e₂ e₃).all fun s => match s with
      | .preempt .. => false
      | _ => true) = true := rfl
    rw [hs] at hm'
    exact Bool.false_ne_true (List.all_eq_true.mp hall _ hm')
  refine ⟨_, es, u, rowsHold_good hc M _ hk, rfl, rfl, ?_, hr', ⟨_, _, _, _, _, _, _, _, _, hs, E⟩, ?_, state, label,
    i1, i2, i3⟩
  · simp only [CodeModel.decl, Decl.ofText, tick_lines]
    rfl
  · rw [hs]
    exact tick_ordered E

end Gabbro.Core.Goal
