module

public import Core.Lang.M0a.Proofs.NonVacuous.Single.Twin.Astray
public import Core.Lang.M0a.Proofs.A.Model
public import Core.Trusted.Proofs.Platform.Start

/-!
  A refused text that keeps every guarantee of A from the start of the program and loses one from a free start
  (`open_freeA`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Twin

/-- Hardware for both texts on which nothing happens but what the code does and what the outside may do. -/
theorem twin_hw : ∃ h, stage.rowsHold twinP h ∧ stage.rowsHold Prog.twin.text h ∧ Twin.Calm h ∧ h.faults = false ∧
    h.dmaCoherent = true := by
  obtain ⟨h₀, hc⟩ := Hw.CryptoOk_erfuellbar
  have h1 := rowsHold_good (h := { h₀ with specWindow := 0 }) hc stage Prog.twin.text
    (accepted_kept Prog.twin_ok.accepts)
  refine ⟨_, ?_, h1, ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩, rfl, rfl⟩
  obtain ⟨-, -, -, h2, h3, -⟩ := twin_start
  unfold CodeModel.rowsHold CodeModel.rowsOf at h1 ⊢
  rw [h2, h3, twin_decl]
  exact h1

theorem twin_healthy : (stage.decl Prog.twin.text).faults = none := by
  rw [← twin_decl]
  show (declLines twinP).foldl _ none = none
  rw [twin_lines.declLines]
  rfl

theorem twin_inside : (stage.decl twinP).outside 0 = false := by
  show (declLines twinP).any _ = false
  rw [twin_lines.declLines]
  rfl

theorem twin_devices (c : Ctx) : deviceCtx twinP c = deviceCtx Prog.twin.text c := by
  unfold deviceCtx devicesOfText messageOrderedText
  rw [twin_same]

/-- **From the start of the program the refused text keeps what the accepted one keeps.** -/
theorem twin_guarantees {h : Hw} (hr : stage.rowsHold Prog.twin.text h) (H : Twin.Calm h)
    {es : List (Option CEv)} {u : CSys}
    (hs : ReachesBy (stage.step twinP h) (stage.init twinP) es u) : stage.AGuarantees twinP h es := by
  obtain ⟨F, LP⟩ := lines_of twin_idlesP
  obtain ⟨G, LQ⟩ := lines_of twin_idlesQ
  obtain ⟨h1, h2, h3, -⟩ := twin_start
  have hi : Alike F G 25 (stage.init twinP) (stage.init Prog.twin.text) := by
    unfold CodeModel.init
    rw [h2, h3]
    exact init_alike LP LQ
  obtain ⟨v, h4⟩ := run_alike H LP LQ LP.l7 hs hi
  rw [twin_decl] at h4
  have h5 := aGuarantees stage (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) _ h Prog.twin_ok.accepts hr H.cpu h4
    fun k pt h => by rw [twin_healthy] at h; cases h
  unfold CodeModel.AGuarantees at h5 ⊢
  rw [h1, h3, twin_decl, show deviceCtx twinP = deviceCtx Prog.twin.text from funext twin_devices]
  exact h5

/-- A free start whose register `0` holds one. -/
def twinCtl (code : Code) (c : Ctx) : Ctl :=
  { pc := code.entry c, reg := fun r => if r = 0 then 1 else 0, cap := fun _ => noCap, msg := fun _ => none,
    lab := fun _ => 1 <<< 64, capLab := fun _ => 1 <<< 64, rel := fun _ => false }

theorem twinCtl_ok (code : Code) : AdmissibleCtl code (twinCtl code) := fun c =>
  ⟨rfl, fun r => ⟨rfl, rfl, rfl, rfl, rfl, rfl, by
    show (if r = 0 then 1 else 0) < 2 ^ 64
    split
    · exact Nat.one_lt_two_pow (Nat.succ_ne_zero 63)
    · exact Nat.two_pow_pos 64, Nat.two_pow_pos 64⟩, rfl⟩

theorem free_fails {code : Code} {decl : Decl} {h : Hw} (H : Twin.Calm h) (hi : decl.outside 0 = false)
    (hc : ∀ {pc i}, refInstr 25 unsetText pc = some i → code.instr pc = some i) (he : code.entry 0 = 25)
    (dom : Ctx → Domain) (dur : Option (Nat × Nat)) :
    Fails code decl h ⟨State.empty dom dur, twinCtl code, fun _ => 0, []⟩ :=
  fails_step (j := 0) H.plain hi hc (Nat.zero_le 5) rfl rfl ⟨rfl, rfl⟩ he

theorem twin_fails {h : Hw} (H : Twin.Calm h) : Fails (stage.code twinP) (stage.decl twinP) h
    ⟨stage.start twinP, twinCtl (stage.code twinP), fun _ => 0, []⟩ :=
  free_fails H twin_inside twin_line (twin_idlesP.entry 0) _ _

/-- **Guarantees from the start of the program are not those from every start, on A.** -/
theorem open_freeA : ∃ p h s ctl, ¬ stage.accepts p ∧ WellFormedText p ∧ stage.rowsHold p h ∧ h.faults = false ∧
    h.cpuFaults = false ∧ h.crashes = false ∧
    AdmissibleStart s ∧ s.dom = stage.initDom p ∧ s.durRegion = durableOfText p ∧
    AdmissibleCtl (stage.code p) ctl ∧
    (∀ {es u}, ReachesBy (stage.step p h) (stage.init p) es u → stage.AGuarantees p h es) ∧
    ∃ es u, ReachesBy (stage.step p h) ⟨s, ctl, fun _ => 0, []⟩ es u ∧
      ¬ stage.AGuaranteesFrom p h s es := by
  obtain ⟨h, h1, h2, H, h3, -⟩ := twin_hw
  obtain ⟨es, u, h4, -, -, h5⟩ := twin_fails H
  refine ⟨twinP, h, stage.start twinP, twinCtl (stage.code twinP), twin_pin.no, twin_pin.well, h1, h3, H.cpu, H.crashes,
    admissibleStart_empty _ _, rfl, rfl, twinCtl_ok _, twin_guarantees h2 H, es, u, h4, fun h6 => ?_⟩
  obtain ⟨k, h7⟩ := List.mem_iff_getElem?.mp h5
  exact Bool.noConfusion (h6.1.clausesHold k _ h7)

end Gabbro.Core.Lang.M0a
