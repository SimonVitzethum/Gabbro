module

public import Core.Lang.M0a.Proofs.Decls.Single
public import Core.Lang.M0a.Proofs.Decls.Static
public import Core.Lang.M0a.Proofs.Run.World
public import Core.Trusted.Proofs.Platform.Hardware

/-
  Hardware on which the rows of a program hold is calm, and there is such hardware for every program.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- The rows the text selects hold, the platform is one, and it has no pool of sizes. -/
def Selected (text : String) (hw : Hw) : Prop :=
  (∀ i ∈ rowsOfText text, (catalogue i).holds hw) ∧ hw.PlatformOk ∧ hw.pool = none

/-- The rows of the model hold, and the text declares no pool. -/
theorem selected {M : CodeModel} (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none) {t : String} {h : Hw}
    (hr : M.rowsHold t h) : Selected t h := ⟨hr.1, hr.2.1, hr.2.2.2.2.2.2.trans (he t).2⟩

theorem confined_row {c : Nat} {hw : Hw} (h : (catalogue (32 * c)).holds hw) : hw.confined c = true := by
  rw [catalogue, Nat.mul_mod_right] at h
  have h := h.1
  rwa [Nat.mul_div_cancel_left c (Nat.succ_pos 31)] at h

theorem row_named {i : Nat} (h : i = 3 ∨ i = 7 ∨ i = 9 ∨ i = 13 ∨ i = 18 ∨ i = 19 ∨ i = 21 ∨ i = 22 ∨ i = 24 ∨ i = 25 ∨
    i = 26 ∨ i = 27 ∨ i = 31 ∨ i = 56) : i ∈ rowsNamed := by
  simp only [rowsNamed, List.mem_cons, List.not_mem_nil, or_false]
  exact h

variable {p : Prog} {hw : Hw}

theorem Prog.Ok.confined (hp : p.Ok) (h : Selected p.text hw) {c : Nat}
    (hc : (Decl.ofText p.text).outside c = true) : hw.confined c = true :=
  confined_row (h.1 _ (hp.confinedRows hc).2)

theorem Prog.Ok.calm (hp : p.Ok) (h : Selected p.text hw) : Calm (Decl.ofText p.text) hw := by
  have named : ∀ i, i ∈ rowsNamed ∨ i = 29 ∨ i = 30 → (catalogue i).holds hw := fun i hi =>
    h.1 i (hp.rows hi)
  have row := fun i hi => named i (.inl (row_named hi))
  exact {
    faults := row 3 (.inl rfl)
    cpuFaults := row 7 (.inr (.inl rfl))
    stable := named 29 (.inr (.inl rfl))
    image := row 18 (.inr (.inr (.inr (.inr (.inl rfl)))))
    coherent := row 13 (.inr (.inr (.inr (.inl rfl))))
    iommu := row 21 (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
    signals := row 22 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
    undeclared := row 24 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
    quiet := row 56 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))
    resident := row 25 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
    physical := row 26 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
    restore := row 27 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
    reset := named 30 (.inr (.inr rfl))
    zeroes := row 31 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))
    confined := fun c hc => hp.confined h hc
    pages := by
      obtain ⟨⟨k, _, hk⟩, _⟩ := h.2.1
      rw [hk]
      exact Nat.ne_of_gt (Nat.two_pow_pos k)
    main := by
      cases hm : (Decl.ofText p.text).outside 0 with
      | false => rfl
      | true => exact absurd (hp.headed.outside hm).1 (Nat.not_succ_le_zero 0)
    random := hp.headed.random
    device := hp.headed.device
    delivers := funext hp.headed.delivers
    pool := h.2.2 }

/-- For every program there is hardware on which its rows hold. -/
theorem Selected_erfuellbar (hp : p.Ok) : ∃ hw, Selected p.text hw := by
  obtain ⟨h, h1⟩ := Hw.PlatformOk_erfuellbar
  refine ⟨{ h with
    faults := false, cpuFaults := false, mca := true, dmaCoherent := true, imageIntact := true, fair := true,
    fairBound := 1, iommuFlushOnRevoke := true, noSignals := true, noUndeclaredAccess := true, residentPrivate := true,
    deviceReadsQuiet := true,
    noPhysicalObservation := true, noRestore := true, zeroesFresh := true, stableHw := true, noPartialReset := true,
    confined := fun _ => true, pool := none }, fun i hi => ?_, h1, rfl⟩
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨d, hd, hi⟩ := List.mem_flatMap.mp hi
    have hs := hp.headed d hd
    cases d with
    | row j =>
      cases List.mem_singleton.mp hi
      rcases hs with hs | ⟨c, _, _, rfl⟩
      · simp only [rowsNamed, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact rfl | exact ⟨rfl, Nat.one_pos⟩
      · rw [catalogue, Nat.mul_mod_right]
        obtain ⟨⟨k, _, hk⟩, _⟩ := h1
        exact ⟨rfl, rfl, by show h.pageWords ≠ 0; rw [hk]; exact Nat.ne_of_gt (Nat.two_pow_pos k)⟩
    | constTime | isolated => exact hs.elim
    | _ => cases hi
  · rcases List.mem_cons.mp hi with rfl | hi
    · exact rfl
    · cases List.mem_singleton.mp hi
      exact rfl

/-- The premises about the outside hold together for every program. -/
theorem Calm_erfuellbar (hp : p.Ok) : ∃ hw, Calm (Decl.ofText p.text) hw :=
  let ⟨hw, h⟩ := Selected_erfuellbar hp
  ⟨hw, hp.calm h⟩

end Gabbro.Core.Lang.M0a
