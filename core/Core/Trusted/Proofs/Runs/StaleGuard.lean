module

public import Core.Trusted.Runs.CodeOutside

/- What the hardware rows keep an outside party from doing: with row 21 a confined party whose held handles all name
   live cells reaches memory through a usable handle only, never through a stale translation; with row 13 no device
   write is queued or drained; with row 30 no warm restart occurs. So a program can meet memory safety against such a
   party by revoking its handles before it ends a cell. -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- With row 21 a stale translation names no cell of which the party holds a handle of a live cell. -/
theorem not_staleAllowed_of_live {hw : Hw} {s : State} {c : Ctx} {cap : Cap} (hrow : hw.iommuFlushOnRevoke = true)
    (hlive : ∀ x ∈ s.held c, ∃ cell, s.cells x.loc = some cell ∧ cell.state = .live ∧ x.gen = cell.gen) :
    ¬ StaleAllowed hw s c cap := by
  rintro (hio | ⟨-, ⟨x, hx, hloc, hgen⟩, hnl⟩)
  · rw [hrow] at hio
    cases hio
  · obtain ⟨cell, hcell, hst, hg⟩ := hlive x hx
    rw [hloc] at hcell
    exact hnl cell hcell (hg.symm.trans hgen) hst

/-- With row 21 a confined outside access goes through a usable handle. -/
theorem outside_access_usable {decl : Decl} {hw : Hw} {conf : Ctx → Bool} {faults crashes : Bool} {s : State}
    {c : Ctx} {cap : Cap} {ev : Event} {a : Option Msg} {dur : Nat} (hrow : hw.iommuFlushOnRevoke = true)
    (hconf : conf c = true)
    (hlive : ∀ x ∈ s.held c, ∃ cell, s.cells x.loc = some cell ∧ cell.state = .live ∧ x.gen = cell.gen)
    (hout : OutsideStep decl hw conf faults crashes s (.access c cap ev a dur)) : Usable s c cap := by
  obtain ⟨-, -, hgate, -⟩ := hout
  rcases hgate hconf with ⟨hheld, -, -⟩ | ⟨-, hstale, -⟩
  · exact ⟨hheld, hlive cap hheld⟩
  · exact (not_staleAllowed_of_live hrow hlive hstale).elim

/-- With row 21 a confined queued device write goes through a usable handle. -/
theorem outside_devWrite_usable {decl : Decl} {hw : Hw} {conf : Ctx → Bool} {faults crashes : Bool} {s : State}
    {c : Ctx} {cap : Cap} {ev : Event} (hrow : hw.iommuFlushOnRevoke = true) (hconf : conf c = true)
    (hlive : ∀ x ∈ s.held c, ∃ cell, s.cells x.loc = some cell ∧ cell.state = .live ∧ x.gen = cell.gen)
    (hout : OutsideStep decl hw conf faults crashes s (.devWrite c cap ev)) : Usable s c cap := by
  obtain ⟨-, -, -, hgate, -⟩ := hout
  rcases hgate hconf with ⟨hheld, -, -⟩ | ⟨-, hstale, -⟩
  · exact ⟨hheld, hlive cap hheld⟩
  · exact (not_staleAllowed_of_live hrow hlive hstale).elim

/-- With row 13 the outside queues no device write and drains none. -/
theorem no_device_queue {decl : Decl} {hw : Hw} {conf : Ctx → Bool} {faults crashes : Bool} {s : State}
    (hrow : hw.dmaCoherent = true) :
    (∀ c cap ev, ¬ OutsideStep decl hw conf faults crashes s (.devWrite c cap ev)) ∧
    (∀ l, ¬ OutsideStep decl hw conf faults crashes s (.drainDev l)) ∧
    ∀ c cap ev v, ¬ OutsideStep decl hw conf faults crashes s (.drainDevTo c cap ev v) := by
  refine ⟨fun c cap ev h => ?_, fun l h => ?_, fun c cap ev v h => ?_⟩
  · have h1 := h.2.1
    rw [hrow] at h1
    cases h1
  · have h1 := h.1
    rw [hrow] at h1
    cases h1
  · have h1 := h.1
    rw [hrow] at h1
    cases h1

/-- Without row 13 an unconfined outside party queues a device write in every state, and both drains of it are
    possible right after. -/
theorem device_queue_occurs {decl : Decl} {hw : Hw} {conf : Ctx → Bool} {faults crashes : Bool} {s : State}
    {c : Ctx} (hrow : hw.dmaCoherent = false) (hout : decl.outside c = true) (hconf : conf c = false)
    (cap : Cap) (l : Loc) (v : Nat) (hv : v < 2 ^ 64) :
    ∃ ev : Event, ev.loc = l ∧ ev.value = v ∧
      OutsideStep decl hw conf faults crashes s (.devWrite c cap ev) ∧
      OutsideStep decl hw conf faults crashes ((Step.devWrite c cap ev).apply s) (.drainDev l) ∧
      OutsideStep decl hw conf faults crashes ((Step.devWrite c cap ev).apply s) (.drainDevTo c cap ev v) := by
  refine ⟨{ ctx := c, kind := .write, loc := l, order := .rlx, value := v, rf := none, width := 1, ty := 0 },
    rfl, rfl, ?_, ?_, ?_⟩
  · exact ⟨hout, hrow, rfl, (fun h => (Bool.false_ne_true (hconf.symm.trans h)).elim), rfl, rfl, rfl, rfl, hv, rfl,
        rfl, rfl⟩
  · exact ⟨hrow, c, cap, _, List.mem_cons_self, rfl⟩
  · exact ⟨hrow, List.mem_cons_self, rfl, hv, hv, fun _ => rfl, fun _ _ => ⟨v, Or.inr rfl, rfl⟩⟩

/-- With row 30 no warm restart occurs. -/
theorem no_crashWarm {decl : Decl} {hw : Hw} {conf : Ctx → Bool} {faults crashes : Bool} {s : State}
    (hrow : hw.noPartialReset = true) : ¬ OutsideStep decl hw conf faults crashes s .crashWarm := by
  intro h
  have h1 := h.2
  rw [hrow] at h1
  cases h1

end Gabbro.Core.Ref
