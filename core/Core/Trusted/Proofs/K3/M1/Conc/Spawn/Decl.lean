module

public import Core.Trusted.Goal.Legs2
public import Core.Trusted.Proofs.K3.M1.ProgramsB
public import Core.Trusted.Proofs.K3.M1.DeclOf

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Declaration facts of `p_spawnjoin` and `p_preempt` (assignment K3-W6): every declaration field
  read off the single entry header line stands at its empty default.
-/

/-- The declaration fields of `p_spawnjoin` that the A/B classifications read: the header declares
    only the entry of context `1`, so every other field stands at its empty default. -/
theorem pSpawnJoin_declAt : (∀ c, (Decl.ofText p_spawnjoin).outside c = false) ∧
    (∀ q, (Decl.ofText p_spawnjoin).qlabel q = 0) ∧
    (∀ ch, (Decl.ofText p_spawnjoin).protocol ch = none) ∧
    (∀ c, (Decl.ofText p_spawnjoin).reach c = none) ∧
    (∀ d, (Decl.ofText p_spawnjoin).budget d = none) ∧
    (∀ d, (Decl.ofText p_spawnjoin).memLimit d = none) ∧
    (∀ d, (Decl.ofText p_spawnjoin).holdLimit d = none) ∧
    (∀ w, (Decl.ofText p_spawnjoin).recover w = true) ∧
    (Decl.ofText p_spawnjoin).constDuration = none ∧
    (Decl.ofText p_spawnjoin).deterministic = false ∧
    (Decl.ofText p_spawnjoin).faults = none ∧
    (∀ q, (Decl.ofText p_spawnjoin).random q = []) ∧
    (Decl.ofText p_spawnjoin).ends = [] ∧
    (∀ c, (Decl.ofText p_spawnjoin).terminates c = false) ∧
    (∀ c, (Decl.ofText p_spawnjoin).expected c = none) ∧
    (∀ q, (Decl.ofText p_spawnjoin).privacy q = none) ∧
    (∀ q, (Decl.ofText p_spawnjoin).guess q = none) ∧
    (∀ ch, (Decl.ofText p_spawnjoin).session ch = none) ∧
    (∀ d, (Decl.ofText p_spawnjoin).share d = none) ∧
    (∀ d, (Decl.ofText p_spawnjoin).level d = 0) ∧
    (∀ c, (Decl.ofText p_spawnjoin).clearance c = 0) ∧
    (∀ c ch, (Decl.ofText p_spawnjoin).release c ch = false) ∧
    (∀ d e, (Decl.ofText p_spawnjoin).switches d e = decide (d = e)) ∧
    (∀ c, domainsOfText p_spawnjoin c = 0) ∧ durableOfText p_spawnjoin = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro c
    simp only [p_spawnjoin, decl_outside_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · intro q
    simp only [p_spawnjoin, decl_qlabel_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · intro ch
    simp only [p_spawnjoin, decl_protocol_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · intro c
    simp only [p_spawnjoin, decl_reach_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · intro d
    simp only [p_spawnjoin, decl_budget_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · intro d
    simp only [p_spawnjoin, decl_memLimit_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · intro d
    simp only [p_spawnjoin, decl_holdLimit_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · intro w
    simp only [p_spawnjoin, decl_recover_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · simp only [p_spawnjoin, decl_constDuration_printTextOf pSpawnJoin_declPrintable
      pSpawnJoin_textOk pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · simp only [p_spawnjoin, decl_deterministic_printTextOf pSpawnJoin_declPrintable
      pSpawnJoin_textOk pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · simp only [p_spawnjoin, decl_faults_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · intro q
    simp only [p_spawnjoin, decl_random_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · simp only [p_spawnjoin, decl_ends_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · intro c
    simp only [p_spawnjoin, decl_terminates_printTextOf pSpawnJoin_declPrintable
      pSpawnJoin_textOk pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · intro c
    simp only [p_spawnjoin, decl_expected_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · intro q
    simp only [p_spawnjoin, decl_privacy_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · intro q
    simp only [p_spawnjoin, decl_guess_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · intro ch
    simp only [p_spawnjoin, decl_session_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · intro d
    simp only [p_spawnjoin, decl_share_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · intro d
    simp only [p_spawnjoin, decl_level_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · intro c
    simp only [p_spawnjoin, decl_clearance_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · intro c ch
    simp only [p_spawnjoin, decl_release_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · intro d e
    simp only [p_spawnjoin, decl_switches_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne]
    show (decide (d = e) || false) = decide (d = e)
    simp only [Bool.or_false]
  · intro c
    simp only [p_spawnjoin, domainsOfText_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
      pSpawnJoin_ne]
    simp only [pSpawnJoinD]
    rfl
  · exact pSpawnJoin_text.2.2.2.2

/-- The declaration fields of `p_preempt`: only the entry of context `2` is declared. -/
theorem pPreempt_declAt : (∀ c, (Decl.ofText p_preempt).outside c = false) ∧
    (∀ q, (Decl.ofText p_preempt).qlabel q = 0) ∧
    (∀ ch, (Decl.ofText p_preempt).protocol ch = none) ∧
    (∀ c, (Decl.ofText p_preempt).reach c = none) ∧
    (∀ d, (Decl.ofText p_preempt).budget d = none) ∧
    (∀ d, (Decl.ofText p_preempt).memLimit d = none) ∧
    (∀ d, (Decl.ofText p_preempt).holdLimit d = none) ∧
    (∀ w, (Decl.ofText p_preempt).recover w = true) ∧
    (Decl.ofText p_preempt).constDuration = none ∧
    (Decl.ofText p_preempt).deterministic = false ∧
    (Decl.ofText p_preempt).faults = none ∧
    (∀ q, (Decl.ofText p_preempt).random q = []) ∧
    (Decl.ofText p_preempt).ends = [] ∧
    (∀ c, (Decl.ofText p_preempt).terminates c = false) ∧
    (∀ c, (Decl.ofText p_preempt).expected c = none) ∧
    (∀ q, (Decl.ofText p_preempt).privacy q = none) ∧
    (∀ q, (Decl.ofText p_preempt).guess q = none) ∧
    (∀ ch, (Decl.ofText p_preempt).session ch = none) ∧
    (∀ d, (Decl.ofText p_preempt).share d = none) ∧
    (∀ d, (Decl.ofText p_preempt).level d = 0) ∧
    (∀ c, (Decl.ofText p_preempt).clearance c = 0) ∧
    (∀ c ch, (Decl.ofText p_preempt).release c ch = false) ∧
    (∀ d e, (Decl.ofText p_preempt).switches d e = decide (d = e)) ∧
    (∀ c, domainsOfText p_preempt c = 0) ∧ durableOfText p_preempt = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro c
    simp only [p_preempt, decl_outside_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · intro q
    simp only [p_preempt, decl_qlabel_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · intro ch
    simp only [p_preempt, decl_protocol_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · intro c
    simp only [p_preempt, decl_reach_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · intro d
    simp only [p_preempt, decl_budget_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · intro d
    simp only [p_preempt, decl_memLimit_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · intro d
    simp only [p_preempt, decl_holdLimit_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · intro w
    simp only [p_preempt, decl_recover_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · simp only [p_preempt, decl_constDuration_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · simp only [p_preempt, decl_deterministic_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · simp only [p_preempt, decl_faults_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · intro q
    simp only [p_preempt, decl_random_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · simp only [p_preempt, decl_ends_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · intro c
    simp only [p_preempt, decl_terminates_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · intro c
    simp only [p_preempt, decl_expected_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · intro q
    simp only [p_preempt, decl_privacy_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · intro q
    simp only [p_preempt, decl_guess_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · intro ch
    simp only [p_preempt, decl_session_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · intro d
    simp only [p_preempt, decl_share_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · intro d
    simp only [p_preempt, decl_level_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · intro c
    simp only [p_preempt, decl_clearance_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · intro c ch
    simp only [p_preempt, decl_release_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · intro d e
    simp only [p_preempt, decl_switches_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    show (decide (d = e) || false) = decide (d = e)
    simp only [Bool.or_false]
  · intro c
    simp only [p_preempt, domainsOfText_printTextOf pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne]
    simp only [pPreemptD]
    rfl
  · exact pPreempt_text.2.2.2.2

/-- Neither spawn program declares a device. -/
theorem pSpawnJoin_devices : devicesOfText p_spawnjoin = [] := by
  simp only [p_spawnjoin, devicesOfText_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
    pSpawnJoin_ne]
  simp only [pSpawnJoinD]
  rfl

/-- Neither spawn program declares a device. -/
theorem pPreempt_devices : devicesOfText p_preempt = [] := by
  simp only [p_preempt, devicesOfText_printTextOf pPreempt_declPrintable pPreempt_textOk
    pPreempt_ne]
  simp only [pPreemptD]
  rfl

/-- The device base of `p_spawnjoin` is the default. -/
theorem pSpawnJoin_deviceBase : deviceBaseOfText p_spawnjoin = 2 ^ 40 := by
  simp only [p_spawnjoin, deviceBaseOfText_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
    pSpawnJoin_ne]
  simp only [pSpawnJoinD]
  rfl

/-- The device base of `p_preempt` is the default. -/
theorem pPreempt_deviceBase : deviceBaseOfText p_preempt = 2 ^ 40 := by
  simp only [p_preempt, deviceBaseOfText_printTextOf pPreempt_declPrintable pPreempt_textOk
    pPreempt_ne]
  simp only [pPreemptD]
  rfl

end Gabbro.Core.Goal.M1
