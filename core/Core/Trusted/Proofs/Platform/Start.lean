module

public import Core.Trusted.Platform.Start

@[expose] public section

namespace Gabbro.Core.Ref

/-- A start is catalogue-conformant exactly when it is the start at its declared domains and
    durable region with its own durable contents: free contents in the region, zero outside. -/
theorem admissibleStart_iff (s : State) :
    AdmissibleStart s ↔ s = State.at s.dom s.durRegion s.durable := by
  constructor
  · intro h
    obtain ⟨hcells, hword, hheld, hended, hevents, helapsed, hnonces, hkeysUsed,
      hkeysOnce, hlocks, hasked, hmarked, hdurable, hdirty, hreceived, hprompted, haskedBy,
      hlockRank, hsecret, hwritten, hstarted, hacquiredAt, hacquiredDom, hshared, hstartDom,
      hnextTicket, hserving, hticket, hbypass, hsince, hrevoked, hcreator, hspawner,
      hforced, hshapeLab, harchElapsed, hdevCache, hdevPending⟩ := h
    cases s
    simp only [State.at, State.empty, State.mk.injEq]
    exact ⟨hcells, hword, hheld, trivial, hended, hevents, helapsed, hnonces, hkeysUsed,
      hkeysOnce, hlocks, hasked, hmarked, hdurable, hdirty, hreceived, hprompted, haskedBy,
      hlockRank, hsecret, hwritten, hstarted, hacquiredAt, hacquiredDom, hshared, hstartDom,
      hnextTicket, hserving, hticket, hbypass, hsince, hrevoked, hcreator, hspawner, hforced,
      trivial, hshapeLab, harchElapsed, hdevCache, hdevPending⟩
  · intro h
    rw [h]
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · funext l
      cases hb : (State.empty s.dom s.durRegion).inDurable l <;> simp [State.at, State.inDurable, hb]
    · funext l
      cases hb : (State.empty s.dom s.durRegion).inDurable l <;> simp [State.at, State.inDurable, hb]

/-- Every declared empty start is catalogue-conformant. -/
theorem admissibleStart_empty (dom : Ctx → Domain) (dur : Option (Nat × Nat)) :
    AdmissibleStart (State.empty dom dur) :=
  (admissibleStart_iff _).mpr (State.at_zero dom dur).symm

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

/-- The free loader row holds: the canonical free loader drops no declared start. -/
theorem canonicalLoaderFree_ok : LoaderOkFree canonicalLoaderFree :=
  fun dom dur img => rfl

/-- The free loader delivers the empty start at zero contents. -/
theorem State.at_zero (dom : Ctx → Domain) (dur : Option (Nat × Nat)) :
    State.at dom dur (fun _ => 0) = State.empty dom dur := by
  have h0 : ∀ l, (if (State.empty dom dur).inDurable l then (fun _ => 0) l else 0) = 0 := by
    intro l
    cases hb : (State.empty dom dur).inDurable l <;> simp [hb]
  simp only [State.at, State.empty, State.mk.injEq]
  exact ⟨rfl, funext h0, rfl, trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, funext h0, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, trivial, rfl, rfl, rfl, rfl⟩

end Gabbro.Core.Ref
