module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn4.SjLabels

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  Labels of machine A at `p_preempt` in the ideal construction (assignment
  K3-W6b): context `0`'s two sends (register `0` holding `2` at address `2`,
  `0` at address `6`), its spawn and preempt of context `2`, its stop, and
  context `2`'s sending loop. The silent label of context `0` is the family
  one, `FamB.f1JumpLabel`; context `2`'s jump has its own.
-/

/-- The label of context `0`'s first send at `p_preempt` (register `0` holds `2`). -/
def pmSendALabel : CEv × Bool :=
  (.act 0 (some (.send 0 ⟨2, 0, 2⟩ 0 false none)) true 0 0 0 false, false)

/-- The label of context `0`'s second send at `p_preempt` (register `0` holds `0`). -/
def pmSendBLabel : CEv × Bool :=
  (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true 0 0 0 false, false)

/-- The label of context `2`'s send at `p_preempt`. -/
def pmSendCLabel : CEv × Bool :=
  (.act 2 (some (.send 2 ⟨0, 0, 0⟩ 0 false none)) true 0 0 0 false, false)

/-- The label of context `0`'s spawn of context `2` at `p_preempt`. -/
def pmSpawnLabel : CEv × Bool :=
  (.act 0 (some (.spawn 0 2 0)) true 0 0 0 false, false)

/-- The label of context `0`'s preempt of context `2` at `p_preempt`. -/
def pmPreemptLabel : CEv × Bool :=
  (.act 0 (some (.preempt 0 2 shp)) true 0 0 0 false, false)

/-- The label of context `0`'s stop at `p_preempt`. -/
def pmEnd0Label : CEv × Bool :=
  (.act 0 (some (.endCtx 0 shp)) true 0 0 0 false, false)

/-- The label of context `2`'s jump at `p_preempt`. -/
def pmJump2Label : CEv × Bool := (.act 2 none false 0 0 0 false, false)

/-- The labels a step of machine A at `p_preempt` can carry in the ideal
    construction, from a `PmInv` state. -/
def PmLabelForm (l : Option (CEv × Bool)) : Prop :=
  l = some FamB.f1JumpLabel ∨ l = some pmSendALabel ∨ l = some pmSendBLabel ∨
  l = some pmSpawnLabel ∨ l = some pmPreemptLabel ∨ l = some pmEnd0Label ∨
  l = some pmSendCLabel ∨ l = some pmJump2Label ∨
  (∃ c m, l = some (.env (.recv c m), false) ∧ (c = 0 ∨ c = 2)) ∨
  l = some (.env .crash, false) ∨ (∃ x, l = some (.env (.writeBack x), false)) ∨
  (∃ c pc n sc ds, l = some (.spec c pc n 0 0 sc ds, false) ∧
    ((c = 0 ∧ (pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 ∨ pc = 9 ∨ pc = 10)) ∨
      (c = 2 ∧ (pc = 11 ∨ pc = 12)))) ∨
  (∃ cell w, l = some (FamB.f1NoiseLabel cell w)) ∨ ∃ x, l = some (.env (.drainDev x), false)

theorem pm_actor_sendA {M : CodeModel} {p : String} {h : Hw} {u : CSys} :
    (impl M p h).actor u (some pmSendALabel) = some 0 := rfl

theorem pm_actor_sendB {M : CodeModel} {p : String} {h : Hw} {u : CSys} :
    (impl M p h).actor u (some pmSendBLabel) = some 0 := rfl

theorem pm_actor_sendC {M : CodeModel} {p : String} {h : Hw} {u : CSys} :
    (impl M p h).actor u (some pmSendCLabel) = some 2 := rfl

theorem pm_actor_spawn {M : CodeModel} {p : String} {h : Hw} {u : CSys} :
    (impl M p h).actor u (some pmSpawnLabel) = some 0 := rfl

theorem pm_actor_preempt {M : CodeModel} {p : String} {h : Hw} {u : CSys} :
    (impl M p h).actor u (some pmPreemptLabel) = some 0 := rfl

theorem pm_actor_end0 {M : CodeModel} {p : String} {h : Hw} {u : CSys} :
    (impl M p h).actor u (some pmEnd0Label) = some 0 := rfl

theorem pm_actor_jump2 {M : CodeModel} {p : String} {h : Hw} {u : CSys} :
    (impl M p h).actor u (some pmJump2Label) = some 2 := rfl

theorem pm_actor_recv {M : CodeModel} {p : String} {h : Hw} {u : CSys} {c : Nat} {m : Msg} :
    (impl M p h).actor u (some (.env (.recv c m), false)) = none := rfl

theorem pm_actor_crash {M : CodeModel} {p : String} {h : Hw} {u : CSys} :
    (impl M p h).actor u (some (.env .crash, false)) = none := rfl

theorem pm_actor_writeBack {M : CodeModel} {p : String} {h : Hw} {u : CSys} {x : Nat} :
    (impl M p h).actor u (some (.env (.writeBack x), false)) = none := rfl

theorem pm_actor_drain {M : CodeModel} {p : String} {h : Hw} {u : CSys} {x : Nat} :
    (impl M p h).actor u (some (.env (.drainDev x), false)) = none := rfl

theorem pm_actor_spec {M : CodeModel} {p : String} {h : Hw} {u : CSys} {c pc n : Nat}
    {sc : List TChoice} {ds : Nat} :
    (impl M p h).actor u (some (.spec c pc n 0 0 sc ds, false)) = none := rfl

theorem pm_visible_sendA {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).visible (some pmSendALabel) = true := rfl

theorem pm_visible_sendB {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).visible (some pmSendBLabel) = true := rfl

theorem pm_visible_sendC {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).visible (some pmSendCLabel) = true := rfl

theorem pm_visible_spawn {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).visible (some pmSpawnLabel) = true := rfl

theorem pm_visible_preempt {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).visible (some pmPreemptLabel) = true := rfl

theorem pm_visible_end0 {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).visible (some pmEnd0Label) = true := rfl

theorem pm_visible_jump2 {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).visible (some pmJump2Label) = false := rfl

theorem pm_visible_recv {M : CodeModel} {p : String} {h : Hw} {c : Nat} {m : Msg} :
    (impl M p h).visible (some (.env (.recv c m), false)) = true := rfl

theorem pm_visible_crash {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).visible (some (.env .crash, false)) = true := rfl

theorem pm_visible_writeBack {M : CodeModel} {p : String} {h : Hw} {x : Nat} :
    (impl M p h).visible (some (.env (.writeBack x), false)) = true := rfl

theorem pm_visible_spec {M : CodeModel} {p : String} {h : Hw} {c pc n : Nat}
    {sc : List TChoice} {ds : Nat} :
    (impl M p h).visible (some (.spec c pc n 0 0 sc ds, false)) = false := rfl

theorem pm_error_sendA {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).error (some pmSendALabel) = false := rfl

theorem pm_error_sendB {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).error (some pmSendBLabel) = false := rfl

theorem pm_error_sendC {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).error (some pmSendCLabel) = false := rfl

theorem pm_error_spawn {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).error (some pmSpawnLabel) = false := rfl

theorem pm_error_preempt {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).error (some pmPreemptLabel) = false := rfl

theorem pm_error_end0 {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).error (some pmEnd0Label) = false := rfl

theorem pm_error_jump2 {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).error (some pmJump2Label) = false := rfl

theorem pm_error_recv {M : CodeModel} {p : String} {h : Hw} {c : Nat} {m : Msg} :
    (impl M p h).error (some (.env (.recv c m), false)) = false := rfl

theorem pm_error_crash {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).error (some (.env .crash, false)) = false := rfl

theorem pm_error_writeBack {M : CodeModel} {p : String} {h : Hw} {x : Nat} :
    (impl M p h).error (some (.env (.writeBack x), false)) = false := rfl

theorem pm_error_spec {M : CodeModel} {p : String} {h : Hw} {c pc n : Nat}
    {sc : List TChoice} {ds : Nat} :
    (impl M p h).error (some (.spec c pc n 0 0 sc ds, false)) = false := rfl

theorem pm_probe_spec {M : CodeModel} {p : String} {h : Hw} {c pc n : Nat}
    {sc : List TChoice} {ds : Nat} :
    (impl M p h).probe (some (.spec c pc n 0 0 sc ds, false)) = some c := rfl

theorem pm_shown_sendA {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).shown (some pmSendALabel) = true := rfl

theorem pm_shown_sendB {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).shown (some pmSendBLabel) = true := rfl

theorem pm_shown_sendC {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).shown (some pmSendCLabel) = true := rfl

theorem pm_shown_spawn {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).shown (some pmSpawnLabel) = true := rfl

theorem pm_shown_preempt {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).shown (some pmPreemptLabel) = true := rfl

theorem pm_shown_end0 {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).shown (some pmEnd0Label) = true := rfl

theorem pm_shown_jump2 {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).shown (some pmJump2Label) = false := rfl

theorem pm_shown_recv {M : CodeModel} {p : String} {h : Hw} {c : Nat} {m : Msg} :
    (impl M p h).shown (some (.env (.recv c m), false)) = true := rfl

theorem pm_shown_crash {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).shown (some (.env .crash, false)) = true := rfl

theorem pm_shown_writeBack {M : CodeModel} {p : String} {h : Hw} {x : Nat} :
    (impl M p h).shown (some (.env (.writeBack x), false)) = true := rfl

theorem pm_shown_spec {M : CodeModel} {p : String} {h : Hw} {c pc n : Nat}
    {sc : List TChoice} {ds : Nat} :
    (impl M p h).shown (some (.spec c pc n 0 0 sc ds, false)) = true := rfl

theorem pm_shown_noise {M : CodeModel} {p : String} {h : Hw} {cell w : Nat} :
    (impl M p h).shown (some (FamB.f1NoiseLabel cell w)) = true := rfl

theorem pm_shown_drain {M : CodeModel} {p : String} {h : Hw} {x : Nat} :
    (impl M p h).shown (some (.env (.drainDev x), false)) = true := rfl

/-- The jump of context `2` touches no word: the footprint premise of
    `IRun.split` for its completing segment is vacuous. -/
theorem pm_touches_jump2 {M : CodeModel} {p : String} {h : Hw} {a : Nat} :
    (impl M p h).touches (some pmJump2Label) a = false := rfl

theorem pm_touches_jump0 {M : CodeModel} {p : String} {h : Hw} {a : Nat} :
    (impl M p h).touches (some FamB.f1JumpLabel) a = false := rfl

theorem pm_touches_sendC {M : CodeModel} {p : String} {h : Hw} {a : Nat} :
    (impl M p h).touches (some pmSendCLabel) a = false := rfl

theorem pm_forces_preempt {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).forces (some pmPreemptLabel) = some 2 := rfl

theorem pm_forces_sendA {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).forces (some pmSendALabel) = none := rfl

theorem pm_forces_sendB {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).forces (some pmSendBLabel) = none := rfl

theorem pm_forces_sendC {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).forces (some pmSendCLabel) = none := rfl

theorem pm_forces_spawn {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).forces (some pmSpawnLabel) = none := rfl

theorem pm_forces_end0 {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).forces (some pmEnd0Label) = none := rfl

theorem pm_forces_jump2 {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).forces (some pmJump2Label) = none := rfl

theorem pm_forces_jump0 {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).forces (some FamB.f1JumpLabel) = none := rfl

theorem pm_forces_recv {M : CodeModel} {p : String} {h : Hw} {c : Nat} {m : Msg} :
    (impl M p h).forces (some (.env (.recv c m), false)) = none := rfl

theorem pm_forces_writeBack {M : CodeModel} {p : String} {h : Hw} {x : Nat} :
    (impl M p h).forces (some (.env (.writeBack x), false)) = none := rfl

theorem pm_forces_spec {M : CodeModel} {p : String} {h : Hw} {c pc n : Nat}
    {sc : List TChoice} {ds : Nat} :
    (impl M p h).forces (some (.spec c pc n 0 0 sc ds, false)) = none := rfl

theorem pm_forces_noise {M : CodeModel} {p : String} {h : Hw} {cell w : Nat} :
    (impl M p h).forces (some (FamB.f1NoiseLabel cell w)) = none := rfl

theorem pm_endsAll_crash {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).endsAll (some (.env .crash, false)) = true := rfl

theorem pm_endsAll_sendA {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).endsAll (some pmSendALabel) = false := rfl

theorem pm_endsAll_sendB {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).endsAll (some pmSendBLabel) = false := rfl

theorem pm_endsAll_sendC {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).endsAll (some pmSendCLabel) = false := rfl

theorem pm_endsAll_spawn {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).endsAll (some pmSpawnLabel) = false := rfl

theorem pm_endsAll_preempt {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).endsAll (some pmPreemptLabel) = false := rfl

theorem pm_endsAll_end0 {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).endsAll (some pmEnd0Label) = false := rfl

theorem pm_endsAll_jump2 {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).endsAll (some pmJump2Label) = false := rfl

theorem pm_endsAll_jump0 {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).endsAll (some FamB.f1JumpLabel) = false := rfl

theorem pm_endsAll_recv {M : CodeModel} {p : String} {h : Hw} {c : Nat} {m : Msg} :
    (impl M p h).endsAll (some (.env (.recv c m), false)) = false := rfl

theorem pm_endsAll_writeBack {M : CodeModel} {p : String} {h : Hw} {x : Nat} :
    (impl M p h).endsAll (some (.env (.writeBack x), false)) = false := rfl

theorem pm_endsAll_spec {M : CodeModel} {p : String} {h : Hw} {c pc n : Nat}
    {sc : List TChoice} {ds : Nat} :
    (impl M p h).endsAll (some (.spec c pc n 0 0 sc ds, false)) = false := rfl

theorem pm_endsAll_noise {M : CodeModel} {p : String} {h : Hw} {cell w : Nat} :
    (impl M p h).endsAll (some (FamB.f1NoiseLabel cell w)) = false := rfl

/-- No classified label except the crash releases context `0`. -/
theorem pm_releases0_of_label {M : CodeModel} {p : String} {h : Hw}
    {l : Option (CEv × Bool)} (hl : PmLabelForm l)
    (hne : l ≠ some (.env .crash, false)) :
    Releases (impl M p h) 0 [l] = false := by
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨c, m, rfl, -⟩ | hcr |
    ⟨x, rfl⟩ | ⟨c, pc, n, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨x, rfl⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (hne hcr).elim
  · rfl
  · rfl
  · rfl
  · rfl

/-- No classified label except the crash and the preempt releases context `2`. -/
theorem pm_releases2_of_label {M : CodeModel} {p : String} {h : Hw}
    {l : Option (CEv × Bool)} (hl : PmLabelForm l)
    (hne : l ≠ some (.env .crash, false)) (hne2 : l ≠ some pmPreemptLabel) :
    Releases (impl M p h) 2 [l] = false := by
  rcases hl with rfl | rfl | rfl | rfl | hpr | rfl | rfl | rfl | ⟨c, m, rfl, -⟩ | hcr |
    ⟨x, rfl⟩ | ⟨c, pc, n, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨x, rfl⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (hne2 hpr).elim
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (hne hcr).elim
  · rfl
  · rfl
  · rfl
  · rfl

/-- The preempt label releases context `2`. -/
theorem pm_releases2_preempt {M : CodeModel} {p : String} {h : Hw} :
    Releases (impl M p h) 2 [some pmPreemptLabel] = true := rfl

/-- The crash label releases every context. -/
theorem pm_releases_crash {M : CodeModel} {p : String} {h : Hw} {d : Nat} :
    Releases (impl M p h) d [some (.env .crash, false)] = true := rfl

/-- The program-counter behaviour of a classified step at `p_preempt`. -/
def PmPcFact (u v : CSys) (l : Option (CEv × Bool)) : Prop :=
  (l = some FamB.f1JumpLabel ∧ (((u.ctl 0).pc = 4 ∧ (v.ctl 0).pc = 5) ∨
    ((u.ctl 0).pc = 8 ∧ (v.ctl 0).pc = 9)) ∧ u.ref.started 0 = true ∧
    u.ref.ended 0 = false ∧ (v.ctl 2).pc = (u.ctl 2).pc) ∨
  (l = some pmSendALabel ∧ (u.ctl 0).pc = 5 ∧ (v.ctl 0).pc = 6 ∧
    (v.ctl 2).pc = (u.ctl 2).pc) ∨
  (l = some pmSendBLabel ∧ (u.ctl 0).pc = 9 ∧ (v.ctl 0).pc = 10 ∧
    (v.ctl 2).pc = (u.ctl 2).pc) ∨
  (l = some pmSpawnLabel ∧ (u.ctl 0).pc = 6 ∧ (v.ctl 0).pc = 7 ∧
    (v.ctl 2).pc = (u.ctl 2).pc) ∨
  (l = some pmPreemptLabel ∧ (u.ctl 0).pc = 7 ∧ (v.ctl 0).pc = 8 ∧
    u.ref.started 2 = true ∧ u.ref.ended 2 = false ∧ (v.ctl 2).pc = (u.ctl 2).pc) ∨
  (l = some pmEnd0Label ∧ (u.ctl 0).pc = 10 ∧ (v.ctl 0).pc = 10 ∧
    u.ref.started 0 = true ∧ u.ref.ended 0 = false ∧ (v.ctl 2).pc = (u.ctl 2).pc) ∨
  (l = some pmSendCLabel ∧ (u.ctl 2).pc = 11 ∧ (v.ctl 2).pc = 12 ∧
    u.ref.started 2 = true ∧ u.ref.ended 2 = false ∧ (v.ctl 0).pc = (u.ctl 0).pc) ∨
  (l = some pmJump2Label ∧ (u.ctl 2).pc = 12 ∧ (v.ctl 2).pc = 11 ∧
    u.ref.started 2 = true ∧ u.ref.ended 2 = false ∧ (v.ctl 0).pc = (u.ctl 0).pc) ∨
  (∃ c m, l = some (.env (.recv c m), false) ∧ ∀ c', (v.ctl c').pc = (u.ctl c').pc) ∨
  (l = some (.env .crash, false) ∧ (v.ctl 0).pc = 4 ∧ (v.ctl 2).pc = 11) ∨
  (∃ x, l = some (.env (.writeBack x), false) ∧ ∀ c', (v.ctl c').pc = (u.ctl c').pc) ∨
  (∃ c pc n sc ds, l = some (.spec c pc n 0 0 sc ds, false) ∧
    ∀ c', (v.ctl c').pc = (u.ctl c').pc) ∨
  (∃ cell w, l = some (FamB.f1NoiseLabel cell w) ∧ ∀ c', (v.ctl c').pc = (u.ctl c').pc) ∨
  ∃ x, l = some (.env (.drainDev x), false) ∧ ∀ c', (v.ctl c').pc = (u.ctl c').pc


end Gabbro.Core.Goal.M1
