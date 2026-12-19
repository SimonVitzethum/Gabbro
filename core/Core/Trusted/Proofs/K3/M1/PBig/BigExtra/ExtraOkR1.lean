module

public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.ExtraDefs
public import Core.Trusted.Proofs.K3.M1.PBig.Big3.SegC4
public import Core.Trusted.Proofs.K3.M1.PBig.Big3.SegC2

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  The residual extra facts at `p_big` over reachable states, entry segments
  (body offsets `0` to `46`: branch, crypto/wrap, the two allocation-free
  segments, the always-failing allocation, access and swap): the layout
  tail of allocations, the access reads-from clauses from the definition
  of `readsFrom`, the write right at stores from the live-cell invariant
  clauses at their program counters, and since-start coverage for every
  handle a classified step uses.
-/

/-- `readsFrom` naming a write index names the last write index. -/
theorem readsFrom_lastWriteAt {s : State} {l i : Nat} (h : readsFrom s l = some i) :
    lastWriteAt s.events l = some i := by
  unfold readsFrom at h
  cases hl : lastWriteAt s.events l with
  | none =>
    rw [hl] at h
    cases h
  | some j =>
    rw [hl] at h
    simp only [] at h
    split at h
    · injection h with h
      rw [← h]
      exact hl
    · cases h

/-- The extra facts of an access step from its parts. -/
theorem pBigExtraR_access {h : Hw} {s : State} {c : Ctx} {via : Cap} {ev : Event}
    {a : Option Msg} {d : Nat}
    (hw : ev.kind.writes = true → via.write = true)
    (hbound : ∀ cell, s.cells via.loc = some cell → via.loc + cell.size ≤ 2 ^ 64)
    (hctx : ev.ctx = c)
    (hrf : (∀ i, ev.rf = some i → ∃ w, s.events[i]? = some w ∧ w.kind.writes = true ∧
        w.loc = ev.loc ∧ (ev.kind ≠ .write → w.value = s.word ev.loc) ∧
        (ev.kind = .read → ev.value = w.value) ∧
        (∀ j w', i < j → s.events[j]? = some w' → w'.kind.writes = true →
          w'.loc ≠ ev.loc)) ∧
      (ev.rf = none → ev.kind = .read → ev.value = s.word ev.loc)) :
    PBigExtraR h s (.access c via ev a d) :=
  ⟨hw, hbound, hctx, hrf.1, hrf.2⟩

/-- The since-start fact of an access step from usability. -/
theorem pBigExtraCap_access {s : State} {c : Ctx} {via : Cap} {ev : Event}
    {a : Option Msg} {d : Nat} (hUs : Usable s c via)
    (hcov : ∀ b cell, s.cells b = some cell → cell.state ≠ .freed →
      b ∈ s.sinceStart) :
    PBigExtraCap s (.access c via ev a d) := by
  intro cap hc _
  have hc2 : (Step.access c via ev a d).capUsed = some via := rfl
  rw [hc2] at hc
  injection hc with hc
  subst hc
  obtain ⟨-, cell, hcell, hlive, hgen⟩ := hUs
  refine ⟨hcov _ cell hcell ?_, cell, hcell, hgen⟩
  intro hfr
  rw [hfr] at hlive
  cases hlive

/-- The since-start fact of a step using a usable handle. -/
theorem pBigExtraCap_usable_cap {s : State} {c : Ctx} {cap : Cap} {r : Step}
    (hcap : r.capUsed = some cap) (hUs : Usable s c cap)
    (hcov : ∀ b cell, s.cells b = some cell → cell.state ≠ .freed →
      b ∈ s.sinceStart) :
    PBigExtraCap s r := by
  intro cap' hc _
  rw [hcap] at hc
  injection hc with hc
  subst hc
  obtain ⟨-, cell, hcell, hlive, hgen⟩ := hUs
  refine ⟨hcov _ cell hcell ?_, cell, hcell, hgen⟩
  intro hfr
  rw [hfr] at hlive
  cases hlive

/-- The since-start fact of a step using no handle. -/
theorem pBigExtraCap_none {s : State} {r : Step} (hcap : r.capUsed = none) :
    PBigExtraCap s r := by
  intro cap hc _
  rw [hcap] at hc
  cases hc

end Gabbro.Core.Goal.M1
