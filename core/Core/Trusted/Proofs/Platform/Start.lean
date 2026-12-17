module

public import Core.Trusted.Platform.Start

@[expose] public section

namespace Gabbro.Core.Ref

/-- A start is catalogue-conformant exactly when it is the empty start at its declared domains
    and durable region. -/
theorem admissibleStart_iff (s : State) :
    AdmissibleStart s ↔ s = State.empty s.dom s.durRegion := by
  constructor
  · intro h
    obtain ⟨hcells, hword, hheld, hended, hevents, helapsed, hnonces, hkeysUsed,
      hkeysOnce, hlocks, hasked, hmarked, hdurable, hdirty, hreceived, hprompted, haskedBy,
      hlockRank, hsecret, hwritten, hstarted, hacquiredAt, hacquiredDom, hshared, hstartDom,
      hnextTicket, hserving, hticket, hbypass, hsince, hrevoked, hcreator, hspawner,
      hforced, hshapeLab, harchElapsed⟩ := h
    cases s
    simp only [State.empty, State.mk.injEq]
    exact ⟨hcells, hword, hheld, trivial, hended, hevents, helapsed, hnonces, hkeysUsed,
      hkeysOnce, hlocks, hasked, hmarked, hdurable, hdirty, hreceived, hprompted, haskedBy,
      hlockRank, hsecret, hwritten, hstarted, hacquiredAt, hacquiredDom, hshared, hstartDom,
      hnextTicket, hserving, hticket, hbypass, hsince, hrevoked, hcreator, hspawner, hforced,
      trivial, hshapeLab, harchElapsed⟩
  · intro h
    rw [h]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl,             rfl,       rfl,       rfl,       rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩

/-- Every declared empty start is catalogue-conformant. -/
theorem admissibleStart_empty (dom : Ctx → Domain) (dur : Option (Nat × Nat)) :
    AdmissibleStart (State.empty dom dur) :=
  (admissibleStart_iff _).mpr rfl

/-- A catalogue-conformant start exists (for every declaration of domains and durable region). -/
theorem admissibleStart_satisfiable (dom : Ctx → Domain) (dur : Option (Nat × Nat)) :
    ∃ s : State, AdmissibleStart s :=
  ⟨State.empty dom dur, admissibleStart_empty dom dur⟩

/-- Every declared start is delivered by a loader that drops nothing, as an admissible start. -/
theorem LoaderOk.delivers {load : (Ctx → Domain) → Option (Nat × Nat) → Option State}
    (h : LoaderOk load) (dom : Ctx → Domain) (dur : Option (Nat × Nat)) :
    ∃ s, load dom dur = some s ∧ AdmissibleStart s :=
  ⟨State.empty dom dur, h dom dur, admissibleStart_empty dom dur⟩

/-- The loader row holds: the canonical loader drops no declared start. -/
theorem canonicalLoader_ok : LoaderOk canonicalLoader :=
  fun dom dur => rfl

end Gabbro.Core.Ref
