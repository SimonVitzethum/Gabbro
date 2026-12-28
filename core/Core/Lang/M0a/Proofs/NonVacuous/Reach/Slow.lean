module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Store
public import Core.Trusted.Proofs.Satisfied.Hardware

/-
  Two choices of the hardware that differ in time alone, and an accepted text that runs on both (`open_slow`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- The hardware on which every instruction takes two units. -/
def slowHw (h : Hw) : Hw := { h with dur := fun _ _ _ => 2 }

/-- A row that bounds no duration holds on it as well. -/
theorem slow_row {h : Hw} (hc : h.CryptoOk) (blind : Bool) (lvl rev : Nat → Nat) {i : Nat} (hi : Core.Kept i)
    (h4 : i % 32 ≠ 4) (h6 : i % 32 ≠ 6) : (catalogue i).holds (slowHw (goodHw h blind lvl rev)) := by
  have hlt : i % 32 < 32 := Nat.mod_lt _ (by omega)
  have hg := goodHw_row hc blind lvl rev hi
  unfold catalogue at hg ⊢
  generalize i % 32 = k at hlt h4 h6 hg
  match k, hlt with
  | 4, _ => exact absurd rfl h4
  | 6, _ => exact absurd rfl h6
  | 5, _ =>
    show Row.holds (if i / 32 = 1 then _ else _) _
    by_cases ha : i / 32 = 1
    · rw [if_pos ha]
      exact rfl
    · rw [if_neg ha]
      exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  | 13, _ | 22, _ | 24, _ =>
    show Row.holds (if _ = 1 then _ else _) _
    split <;> exact rfl
  | 14, _ => exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | 15, _ => exact ⟨⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  | 0, _ | 1, _ | 2, _ | 3, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _
  | 21, _ | 23, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => exact hg
  | k + 32, h => exact absurd h (by omega)

theorem asker_begins : ∃ a n, (elaborateText Prog.asker.text).instr ((elaborateText Prog.asker.text).entry 0) =
    some (.const a n) := by
  have h := Prog.Ok.holdingAt (p := Prog.asker) Prog.asker.zero_context
  rw [Prog.codeOf_zero] at h
  exact ⟨_, _, h.1⟩

/-- An accepted text runs on hardware of one unit for every instruction, and on the slower one. -/
theorem accepted_slow {p : String} (ha : accepts p = true) :
    ∃ h, stage.rowsHold p h ∧ stage.rowsHold p (slowHw h) ∧ h.dur = fun _ _ _ => 1 := by
  obtain ⟨h₀, hc₀⟩ := Hw.CryptoOk_erfuellbar
  have hk := accepted_kept ha
  have hr := rowsHold_good hc₀ stage p hk
  exact ⟨_, hr, ⟨fun i hi => slow_row (h := { h₀ with pool := none }) hc₀ _ _ _ (hk i hi)
    (fun h => accepted_other ha rfl ⟨i, hi, h⟩) (fun h => accepted_other ha rfl ⟨i, hi, h⟩),
    ⟨hr.2.1.1, fun _ _ _ => Nat.succ_pos 1⟩, hr.2.2⟩, rfl⟩

/-- **Two choices of the hardware an accepted text runs on differ in time alone.** -/
theorem open_slow : ∃ p h h', stage.accepts p ∧ stage.rowsHold p h ∧ stage.rowsHold p h' ∧ h ≠ h' ∧
    h.confined = h'.confined ∧ h.hash = h'.hash ∧ h.mac = h'.mac ∧ h.keyOf = h'.keyOf ∧
    h.faults = h'.faults ∧ h.cpuFaults = h'.cpuFaults ∧ h.crashes = h'.crashes ∧ h.pageWords = h'.pageWords ∧
    (h'.mca = true → h.mca = true) ∧ Axiomatic.Code.ClockFree (stage.code p) ∧
    (∃ pc ins w v s t e c, (stage.code p).instr pc = some ins ∧ (s.ctl c).pc = pc ∧
      w = s.uarch (h.timingCell (s.ref.dom c)) ∧ v = ctlView s.ref (s.ctl c) ins ∧
      h.dur ins w v ≠ h'.dur ins w v ∧ Reaches (stage.step p h) (stage.init p) s ∧
      stage.step p h s (some e) t ∧ Step.tick c (h.dur ins w v) ins.readsArrival ∈ CEv.emit e) := by
  have hp := Prog.asker_ok
  have ha := hp.accepts
  obtain ⟨h, hr, hs, hd⟩ := accepted_slow ha
  obtain ⟨p, -, -, -, hc, -⟩ := starts_init stage (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) ha hr
  obtain ⟨a, n, hi⟩ := asker_begins
  have hd' : ∀ i w v, h.dur i w v ≠ (slowHw h).dur i w v := fun _ _ _ => by
    rw [hd]; exact Nat.ne_of_lt (Nat.lt_succ_self 1)
  have hx := CStep.act (code := elaborateText Prog.asker.text) (decl := Decl.ofText Prog.asker.text) (hw := h)
    (u := codeInit (elaborateText Prog.asker.text) (domainsOfText Prog.asker.text) (durableOfText Prog.asker.text))
    (c := 0) (fun hf => by have := hf 0 rfl hp.home_inside; cases this) hp.home_inside rfl rfl hi (.const ..)
  refine ⟨_, h, slowHw h, ha, hr, hs, fun h' => hd' (.const a n) 0 ⟨0, fun _ => 0, 0, []⟩ (by rw [← h']), rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, id,
    fun pc r hi => (form_plain (model_instr stage (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) ha hi)).2 r rfl, ?_⟩
  unfold CodeModel.init CodeModel.step
  rw [hc]
  exact ⟨_, _, _, _, _, _, _, 0, hi, rfl, rfl, rfl, hd' _ _ _, .refl _, hx, .head _⟩

end Gabbro.Core.Lang.M0a
