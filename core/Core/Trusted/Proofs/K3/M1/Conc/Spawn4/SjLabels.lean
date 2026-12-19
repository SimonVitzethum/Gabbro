module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn4.CommonA
public import Core.Trusted.Proofs.K3.M1.F1.FamB.RefinesA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  Labels of machine A at `p_spawnjoin` in the ideal construction (assignment
  K3-W6b): the untimed events with their `readsOthers` bit, the classification
  form they take, and the field facts (`actor`, `visible`, `error`, `probe`,
  `shown`, `touches`, `forces`, `endsAll`) by computation. The silent
  instruction label (context `0`'s `const` and `jump`s) and the noise label are
  the family ones, `FamB.f1JumpLabel` and `FamB.f1NoiseLabel`.
-/

/-- The label of context `0`'s sends at `p_spawnjoin` (register `0` holds `1`). -/
def sjSendLabel : CEv × Bool :=
  (.act 0 (some (.send 0 ⟨1, 0, 1⟩ 0 false none)) true 0 0 0 false, false)

/-- The label of context `0`'s spawn of context `1` at `p_spawnjoin`. -/
def sjSpawnLabel : CEv × Bool :=
  (.act 0 (some (.spawn 0 1 0)) true 0 0 0 false, false)

/-- The label of context `0`'s join of context `1` at `p_spawnjoin`. -/
def sjJoinLabel : CEv × Bool :=
  (.act 0 (some (.join 0 1)) true 0 0 0 false, false)

/-- The label of context `1`'s stop at `p_spawnjoin`. -/
def sjEndLabel : CEv × Bool :=
  (.act 1 (some (.endCtx 1 shp)) true 0 0 0 false, false)

/-- The labels a step of machine A at `p_spawnjoin` can carry in the ideal
    construction, from an `SjInv` state. -/
def SjLabelForm (l : Option (CEv × Bool)) : Prop :=
  l = some sjSendLabel ∨ l = some sjSpawnLabel ∨ l = some sjJoinLabel ∨
  l = some FamB.f1JumpLabel ∨ l = some sjEndLabel ∨
  (∃ c m, l = some (.env (.recv c m), false) ∧ (c = 0 ∨ c = 1)) ∨
  l = some (.env .crash, false) ∨ (∃ x, l = some (.env (.writeBack x), false)) ∨
  (∃ c pc n sc ds, l = some (.spec c pc n 0 0 sc ds, false) ∧
    ((c = 0 ∧ (pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 ∨ pc = 9 ∨ pc = 10 ∨
      pc = 12 ∨ pc = 13)) ∨ (c = 1 ∧ pc = 11))) ∨
  ∃ cell w, l = some (FamB.f1NoiseLabel cell w)

theorem sj_actor_send {M : CodeModel} {p : String} {h : Hw} {u : CSys} :
    (impl M p h).actor u (some sjSendLabel) = some 0 := rfl

theorem sj_actor_spawn {M : CodeModel} {p : String} {h : Hw} {u : CSys} :
    (impl M p h).actor u (some sjSpawnLabel) = some 0 := rfl

theorem sj_actor_join {M : CodeModel} {p : String} {h : Hw} {u : CSys} :
    (impl M p h).actor u (some sjJoinLabel) = some 0 := rfl

theorem sj_actor_end {M : CodeModel} {p : String} {h : Hw} {u : CSys} :
    (impl M p h).actor u (some sjEndLabel) = some 1 := rfl

theorem sj_actor_recv {M : CodeModel} {p : String} {h : Hw} {u : CSys} {c : Nat} {m : Msg} :
    (impl M p h).actor u (some (.env (.recv c m), false)) = none := rfl

theorem sj_actor_crash {M : CodeModel} {p : String} {h : Hw} {u : CSys} :
    (impl M p h).actor u (some (.env .crash, false)) = none := rfl

theorem sj_actor_writeBack {M : CodeModel} {p : String} {h : Hw} {u : CSys} {x : Nat} :
    (impl M p h).actor u (some (.env (.writeBack x), false)) = none := rfl

theorem sj_actor_spec {M : CodeModel} {p : String} {h : Hw} {u : CSys} {c pc n : Nat}
    {sc : List TChoice} {ds : Nat} :
    (impl M p h).actor u (some (.spec c pc n 0 0 sc ds, false)) = none := rfl

theorem sj_visible_send {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).visible (some sjSendLabel) = true := rfl

theorem sj_visible_spawn {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).visible (some sjSpawnLabel) = true := rfl

theorem sj_visible_join {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).visible (some sjJoinLabel) = true := rfl

theorem sj_visible_end {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).visible (some sjEndLabel) = true := rfl

theorem sj_visible_recv {M : CodeModel} {p : String} {h : Hw} {c : Nat} {m : Msg} :
    (impl M p h).visible (some (.env (.recv c m), false)) = true := rfl

theorem sj_visible_crash {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).visible (some (.env .crash, false)) = true := rfl

theorem sj_visible_writeBack {M : CodeModel} {p : String} {h : Hw} {x : Nat} :
    (impl M p h).visible (some (.env (.writeBack x), false)) = true := rfl

theorem sj_visible_spec {M : CodeModel} {p : String} {h : Hw} {c pc n : Nat}
    {sc : List TChoice} {ds : Nat} :
    (impl M p h).visible (some (.spec c pc n 0 0 sc ds, false)) = false := rfl

theorem sj_error_send {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).error (some sjSendLabel) = false := rfl

theorem sj_error_spawn {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).error (some sjSpawnLabel) = false := rfl

theorem sj_error_join {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).error (some sjJoinLabel) = false := rfl

theorem sj_error_end {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).error (some sjEndLabel) = false := rfl

theorem sj_error_recv {M : CodeModel} {p : String} {h : Hw} {c : Nat} {m : Msg} :
    (impl M p h).error (some (.env (.recv c m), false)) = false := rfl

theorem sj_error_crash {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).error (some (.env .crash, false)) = false := rfl

theorem sj_error_writeBack {M : CodeModel} {p : String} {h : Hw} {x : Nat} :
    (impl M p h).error (some (.env (.writeBack x), false)) = false := rfl

theorem sj_error_spec {M : CodeModel} {p : String} {h : Hw} {c pc n : Nat}
    {sc : List TChoice} {ds : Nat} :
    (impl M p h).error (some (.spec c pc n 0 0 sc ds, false)) = false := rfl

theorem sj_probe_send {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).probe (some sjSendLabel) = none := rfl

theorem sj_probe_end {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).probe (some sjEndLabel) = none := rfl

theorem sj_probe_spec {M : CodeModel} {p : String} {h : Hw} {c pc n : Nat}
    {sc : List TChoice} {ds : Nat} :
    (impl M p h).probe (some (.spec c pc n 0 0 sc ds, false)) = some c := rfl

theorem sj_shown_send {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).shown (some sjSendLabel) = true := rfl

theorem sj_shown_spawn {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).shown (some sjSpawnLabel) = true := rfl

theorem sj_shown_join {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).shown (some sjJoinLabel) = true := rfl

theorem sj_shown_end {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).shown (some sjEndLabel) = true := rfl

theorem sj_shown_recv {M : CodeModel} {p : String} {h : Hw} {c : Nat} {m : Msg} :
    (impl M p h).shown (some (.env (.recv c m), false)) = true := rfl

theorem sj_shown_crash {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).shown (some (.env .crash, false)) = true := rfl

theorem sj_shown_writeBack {M : CodeModel} {p : String} {h : Hw} {x : Nat} :
    (impl M p h).shown (some (.env (.writeBack x), false)) = true := rfl

theorem sj_shown_spec {M : CodeModel} {p : String} {h : Hw} {c pc n : Nat}
    {sc : List TChoice} {ds : Nat} :
    (impl M p h).shown (some (.spec c pc n 0 0 sc ds, false)) = true := rfl

theorem sj_shown_noise {M : CodeModel} {p : String} {h : Hw} {cell w : Nat} :
    (impl M p h).shown (some (FamB.f1NoiseLabel cell w)) = true := rfl

/-- The silent label touches no word: the footprint premise of `IRun.split`
    for a completing silent segment is vacuous. -/
theorem sj_touches_jump {M : CodeModel} {p : String} {h : Hw} {a : Nat} :
    (impl M p h).touches (some FamB.f1JumpLabel) a = false := rfl

theorem sj_touches_send {M : CodeModel} {p : String} {h : Hw} {a : Nat} :
    (impl M p h).touches (some sjSendLabel) a = false := rfl

theorem sj_forces_send {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).forces (some sjSendLabel) = none := rfl

theorem sj_forces_spawn {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).forces (some sjSpawnLabel) = none := rfl

theorem sj_forces_join {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).forces (some sjJoinLabel) = none := rfl

theorem sj_forces_end {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).forces (some sjEndLabel) = none := rfl

theorem sj_forces_jump {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).forces (some FamB.f1JumpLabel) = none := rfl

theorem sj_forces_recv {M : CodeModel} {p : String} {h : Hw} {c : Nat} {m : Msg} :
    (impl M p h).forces (some (.env (.recv c m), false)) = none := rfl

theorem sj_forces_writeBack {M : CodeModel} {p : String} {h : Hw} {x : Nat} :
    (impl M p h).forces (some (.env (.writeBack x), false)) = none := rfl

theorem sj_forces_spec {M : CodeModel} {p : String} {h : Hw} {c pc n : Nat}
    {sc : List TChoice} {ds : Nat} :
    (impl M p h).forces (some (.spec c pc n 0 0 sc ds, false)) = none := rfl

theorem sj_forces_noise {M : CodeModel} {p : String} {h : Hw} {cell w : Nat} :
    (impl M p h).forces (some (FamB.f1NoiseLabel cell w)) = none := rfl

theorem sj_endsAll_send {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).endsAll (some sjSendLabel) = false := rfl

theorem sj_endsAll_spawn {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).endsAll (some sjSpawnLabel) = false := rfl

theorem sj_endsAll_join {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).endsAll (some sjJoinLabel) = false := rfl

theorem sj_endsAll_end {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).endsAll (some sjEndLabel) = false := rfl

theorem sj_endsAll_jump {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).endsAll (some FamB.f1JumpLabel) = false := rfl

theorem sj_endsAll_recv {M : CodeModel} {p : String} {h : Hw} {c : Nat} {m : Msg} :
    (impl M p h).endsAll (some (.env (.recv c m), false)) = false := rfl

theorem sj_endsAll_crash {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).endsAll (some (.env .crash, false)) = true := rfl

theorem sj_endsAll_writeBack {M : CodeModel} {p : String} {h : Hw} {x : Nat} :
    (impl M p h).endsAll (some (.env (.writeBack x), false)) = false := rfl

theorem sj_endsAll_spec {M : CodeModel} {p : String} {h : Hw} {c pc n : Nat}
    {sc : List TChoice} {ds : Nat} :
    (impl M p h).endsAll (some (.spec c pc n 0 0 sc ds, false)) = false := rfl

theorem sj_endsAll_noise {M : CodeModel} {p : String} {h : Hw} {cell w : Nat} :
    (impl M p h).endsAll (some (FamB.f1NoiseLabel cell w)) = false := rfl

/-- No classified label except the crash releases a context: every shown
    classified label has no `forces` and does not end all. -/
theorem sj_releases_of_label {M : CodeModel} {p : String} {h : Hw}
    {l : Option (CEv × Bool)} (hl : SjLabelForm l) (hne : l ≠ some (.env .crash, false))
    (d : Nat) : Releases (impl M p h) d [l] = false := by
  rcases hl with rfl | rfl | rfl | rfl | rfl | ⟨c, m, rfl, -⟩ | hcr | ⟨x, rfl⟩ |
    ⟨c, pc, n, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩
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

end Gabbro.Core.Goal.M1
