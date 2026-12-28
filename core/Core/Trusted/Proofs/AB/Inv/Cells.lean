module

public import Core.Trusted.Proofs.AB.Runtime.Lock

/-
  Every cell A records was created by an earlier allocation event of the reading with the same base,
  generation, extent and label: freeing, quarantining and revoking change only the state of a cell. So the
  label A reads from a cell through a handle of its generation is the label B finds at the cell's creation.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- The handle of an allowed erasure names a cell with its generation: it may be used, or it is a revoked one
    that may be given back. -/
theorem erasable_cell {s : State} {c : Ctx} {via : Cap} (h : Usable s c via ∨ Reclaims s via) :
    ∃ cell, s.cells via.loc = some cell ∧ via.gen = cell.gen := by
  rcases h with ⟨_, cell, h1, _, h2⟩ | ⟨_, _, cell, h1, _, h2⟩ <;> exact ⟨cell, h1, h2⟩

/-- Every recorded cell was created by an earlier allocation of the reading with its base, generation,
    extent, label, kind and purpose. -/
theorem cells_created_kind (dom : Ctx → Domain) (run : Run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ n, n ≤ run.length → ∀ base cell, ((State.empty dom dR).after (run.take n)).cells base = some cell →
      ∃ a c' du shp, a < n ∧
        ((readRun (State.empty dom dR) [] run)[a]? = some (.alloc c' base cell.size cell.gen cell.owner cell.label
          (toCellKind cell.kind cell.exec) cell.purpose du cell.layout shp) ∨
        ∃ content, (readRun (State.empty dom dR) [] run)[a]? =
          some (.allocFresh c' base cell.size cell.gen cell.owner cell.label
            (toCellKind cell.kind cell.exec) cell.purpose du cell.layout shp content)) := by
  intro n
  induction n with
  | zero =>
    intro _ base cell h
    cases h
  | succ n ih =>
    intro hn base cell h
    have hnl : n < run.length := by omega
    rw [after_succ _ run hnl] at h
    have hold : ∀ cell', ((State.empty dom dR).after (run.take n)).cells base = some cell' → cell'.size = cell.size →
        cell'.gen = cell.gen → cell'.label = cell.label → cell'.layout = cell.layout → cell'.kind = cell.kind →
        cell'.purpose = cell.purpose → cell'.exec = cell.exec → cell'.owner = cell.owner →
        ∃ a c' du shp, a < n + 1 ∧
          ((readRun (State.empty dom dR) [] run)[a]? = some (.alloc c' base cell.size cell.gen cell.owner cell.label
            (toCellKind cell.kind cell.exec) cell.purpose du cell.layout shp) ∨
          ∃ content, (readRun (State.empty dom dR) [] run)[a]? =
            some (.allocFresh c' base cell.size cell.gen cell.owner cell.label
              (toCellKind cell.kind cell.exec) cell.purpose du cell.layout shp content)) := by
      intro cell' hc hs hg hl hly hk hp hx ho
      obtain ⟨a, c', du, shp, ha, he⟩ := ih (by omega) base cell' hc
      rw [hs, hg, hl, hly, hk, hp, hx, ho] at he
      exact ⟨a, c', du, shp, by omega, he⟩
    cases ht : touchesCells run[n] with
    | false =>
      rw [apply_cells_other _ _ ht] at h
      exact hold cell h rfl rfl rfl rfl rfl rfl rfl rfl
    | true =>
      cases hr : run[n] with
      | alloc c b size label kind purpose dur layout exec shp =>
        rw [hr, apply_alloc_cells] at h
        split at h
        · next hb =>
          subst hb
          cases h
          refine ⟨n, c, dur, shp, by omega, Or.inl ?_⟩
          rw [readRun_get _ run n hnl, hr]
          rfl
        · exact hold cell h rfl rfl rfl rfl rfl rfl rfl rfl
      | allocFresh c b size label kind purpose dur layout exec shp content =>
        rw [hr, apply_allocFresh_cells] at h
        split at h
        · next hb =>
          subst hb
          cases h
          refine ⟨n, c, dur, shp, by omega, Or.inr ⟨content, ?_⟩⟩
          rw [readRun_get _ run n hnl, hr]
          rfl
        · exact hold cell h rfl rfl rfl rfl rfl rfl rfl rfl
      | free c via dur shp =>
        rw [hr, apply_free_cells] at h
        split at h
        · next hb =>
          cases hc : ((State.empty dom dR).after (run.take n)).cells via.loc with
          | none =>
            rw [hc] at h
            cases h
          | some cell' =>
            rw [hc] at h
            cases h
            exact hold cell' (by rw [hb]; exact hc) rfl rfl rfl rfl rfl rfl rfl rfl
        · exact hold cell h rfl rfl rfl rfl rfl rfl rfl rfl
      | quarantine c via =>
        rw [hr, apply_quarantine_cells] at h
        split at h
        · next hb =>
          cases hc : ((State.empty dom dR).after (run.take n)).cells via.loc with
          | none =>
            rw [hc] at h
            cases h
          | some cell' =>
            rw [hc] at h
            cases h
            exact hold cell' (by rw [hb]; exact hc) rfl rfl rfl rfl rfl rfl rfl rfl
        · exact hold cell h rfl rfl rfl rfl rfl rfl rfl rfl
      | revoke c via =>
        rw [hr, apply_revoke_cells] at h
        split at h
        · next hb =>
          cases hc : ((State.empty dom dR).after (run.take n)).cells via.loc with
          | none =>
            rw [hc] at h
            cases h
          | some cell' =>
            rw [hc] at h
            cases h
            exact hold cell' (by rw [hb]; exact hc) rfl rfl rfl rfl rfl rfl rfl rfl
        · exact hold cell h rfl rfl rfl rfl rfl rfl rfl rfl
      | crash =>
        rw [hr, apply_crash_cells] at h
        cases hc : ((State.empty dom dR).after (run.take n)).cells base with
        | none =>
          rw [hc] at h
          cases h
        | some cell' =>
          rw [hc] at h
          cases h
          exact hold cell' hc rfl rfl rfl rfl rfl rfl rfl rfl
      | crashWarm =>
        rw [hr, apply_crashWarm_cells] at h
        cases hc : ((State.empty dom dR).after (run.take n)).cells base with
        | none =>
          rw [hc] at h
          cases h
        | some cell' =>
          rw [hc] at h
          cases h
          exact hold cell' hc rfl rfl rfl rfl rfl rfl rfl rfl
      | restore snap => exact absurd (hr ▸ List.getElem_mem hnl) (hres snap)
      | _ => rw [hr] at ht; cases ht

/-- Every recorded cell was created by an earlier allocation of the reading with its base, generation,
    extent and label. -/
theorem cells_created (dom : Ctx → Domain) (run : Run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ n, n ≤ run.length → ∀ base cell, ((State.empty dom dR).after (run.take n)).cells base = some cell →
      ∃ a c' o k p du shp, a < n ∧
        ((readRun (State.empty dom dR) [] run)[a]? = some (.alloc c' base cell.size cell.gen o cell.label k p du cell.layout shp) ∨
        ∃ content, (readRun (State.empty dom dR) [] run)[a]? =
          some (.allocFresh c' base cell.size cell.gen o cell.label k p du cell.layout shp content)) := by
  intro n hn base cell h
  obtain ⟨a, c', du, shp, ha, he⟩ := cells_created_kind dom run hres n hn base cell h
  exact ⟨a, c', cell.owner, _, _, du, shp, ha, he⟩

/-- A step that touches no cell table reads to an event that records no cell change. -/
theorem cellsStep_readStep_other {s : State} {pre : List Ev} {r : Step} (hr : touchesCells r = false)
    (cells : Nat → Option (Nat × Nat × CellState)) (b : Nat) :
    Execution.cellsStep (some (readStep s pre r)) cells b = cells b := by
  cases r <;> first | rfl | cases hr

/-- The recorded cells of the reading before event `n` are exactly the cell table A holds there,
    projected to size, generation and life state. -/
theorem cellsAt_after (dom : Ctx → Domain) (domB : Ctx → Nat) (run : Run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ n, n ≤ run.length → ∀ b,
      (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)).cellsAt n b =
        (((State.empty dom dR).after (run.take n)).cells b).map fun c => (c.size, c.gen, c.state) := by
  intro n
  induction n with
  | zero => intro _ b; rfl
  | succ n ih =>
    intro hn b
    have hnl : n < run.length := by omega
    have ihb : ∀ b', (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)).cellsAt n b' =
        (((State.empty dom dR).after (run.take n)).cells b').map fun c => (c.size, c.gen, c.state) :=
      fun b' => ih (by omega) b'
    have hev : (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)).event n =
        some (readStep ((State.empty dom dR).after (run.take n))
          (readRun (State.empty dom dR) [] (run.take n)) run[n]) := by
      show (readRun (State.empty dom dR) [] run)[n]? = _
      rw [readRun_get _ run n hnl]
    rw [after_succ _ run hnl]
    by_cases ht : touchesCells run[n] = true
    · cases hr : run[n] with
      | alloc c b0 size label kind purpose dur layout exec shp =>
        rw [apply_alloc_cells]
        by_cases hb : b = b0
        · subst hb
          simp only [Execution.cellsAt, Execution.cellsStep, hev, hr, readStep, ite_true, ite_false, Option.map_some, Option.map_none, Option.map_map]
        · simp only [Execution.cellsAt, Execution.cellsStep, hev, hr, readStep, toHandle, hb, ihb, ite_true, ite_false, Option.map_some, Option.map_none, Option.map_map]
      | allocFresh c b0 size label kind purpose dur layout exec shp content =>
        rw [apply_allocFresh_cells]
        by_cases hb : b = b0
        · subst hb
          simp only [Execution.cellsAt, Execution.cellsStep, hev, hr, readStep, ite_true, ite_false, Option.map_some, Option.map_none, Option.map_map]
        · simp only [Execution.cellsAt, Execution.cellsStep, hev, hr, readStep, toHandle, hb, ihb, ite_true, ite_false, Option.map_some, Option.map_none, Option.map_map]
      | free c via dur shp =>
        rw [apply_free_cells]
        by_cases hb : b = via.loc
        · subst hb
          cases hc : ((State.empty dom dR).after (run.take n)).cells via.loc <;>
            simp only [Execution.cellsAt, Execution.cellsStep, hev, hr, readStep, toHandle, ihb, hc, ite_true, ite_false, Option.map_some, Option.map_none, Option.map_map]
        · simp only [Execution.cellsAt, Execution.cellsStep, hev, hr, readStep, toHandle, hb, ihb, ite_true, ite_false, Option.map_some, Option.map_none, Option.map_map]
      | quarantine c via =>
        rw [apply_quarantine_cells]
        by_cases hb : b = via.loc
        · subst hb
          cases hc : ((State.empty dom dR).after (run.take n)).cells via.loc <;>
            simp only [Execution.cellsAt, Execution.cellsStep, hev, hr, readStep, toHandle, ihb, hc, ite_true, ite_false, Option.map_some, Option.map_none, Option.map_map]
        · simp only [Execution.cellsAt, Execution.cellsStep, hev, hr, readStep, toHandle, hb, ihb, ite_true, ite_false, Option.map_some, Option.map_none, Option.map_map]
      | revoke c via =>
        rw [apply_revoke_cells]
        by_cases hb : b = via.loc
        · subst hb
          cases hc : ((State.empty dom dR).after (run.take n)).cells via.loc <;>
            simp only [Execution.cellsAt, Execution.cellsStep, hev, hr, readStep, toHandle, ihb, hc, ite_true, ite_false, Option.map_some, Option.map_none, Option.map_map]
        · simp only [Execution.cellsAt, Execution.cellsStep, hev, hr, readStep, toHandle, hb, ihb, ite_true, ite_false, Option.map_some, Option.map_none, Option.map_map]
      | crash =>
        rw [apply_crash_cells]
        cases hc : ((State.empty dom dR).after (run.take n)).cells b <;>
          simp only [Execution.cellsAt, Execution.cellsStep, hev, hr, readStep, toHandle, ihb, hc, ite_true, ite_false, Option.map_some, Option.map_none, Option.map_map]
      | crashWarm =>
        rw [apply_crashWarm_cells]
        cases hc : ((State.empty dom dR).after (run.take n)).cells b <;>
          simp only [Execution.cellsAt, Execution.cellsStep, hev, hr, readStep, toHandle, ihb, hc, ite_true, ite_false, Option.map_some, Option.map_none, Option.map_map]
      | restore snap => exact absurd (hr ▸ List.getElem_mem hnl) (hres snap)
      | _ => rw [hr] at ht; cases ht
    · have htf : touchesCells run[n] = false := by
        cases htc : touchesCells run[n] with
        | false => rfl
        | true => exact absurd htc ht
      rw [apply_cells_other _ _ htf]
      show Execution.cellsStep _ _ b = _
      rw [hev, cellsStep_readStep_other htf]
      exact ihb b

/-- The label A reads through a handle of a recorded cell's generation is the label B gives the handle. -/
theorem cellLabel_agrees {dom : Ctx → Domain} {run : Run} {n : Nat} (hn : n ≤ run.length)
    (hres : ∀ snap : Snap, .restore snap ∉ run) (domB : Ctx → Nat)
    {cap : Cap} {cell : Cell} (hc : ((State.empty dom dR).after (run.take n)).cells cap.loc = some cell)
    (hg : cap.gen = cell.gen) (hst : cell.state ≠ CellState.freed) :
    (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)).CellLabel n (toHandle cap)
      (cellLabel ((State.empty dom dR).after (run.take n)) cap) := by
  obtain ⟨a, c', o, k, p, du, shp, ha, he⟩ := cells_created dom run hres n hn cap.loc cell hc
  have hl : cellLabel ((State.empty dom dR).after (run.take n)) cap = cell.label := by
    simp only [cellLabel, hc, if_pos (And.intro hg.symm hst)]
  rw [hl]
  rcases he with h | ⟨content, h⟩
  · refine Or.inl ⟨a, cell.size, o, k, p, cell.state, ha,
      Or.inl ⟨c', du, cell.layout, shp, ?_⟩, ?_, hst⟩
    · show (readRun (State.empty dom dR) [] run)[a]? = _
      rw [h, ← hg]
      simp only [toHandle]
    · show (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)).cellsAt n cap.loc =
        some (cell.size, cap.gen, cell.state)
      rw [cellsAt_after dom domB run hres n hn cap.loc, hc]
      simp only [Option.map_some, hg]
  · refine Or.inl ⟨a, cell.size, o, k, p, cell.state, ha,
      Or.inr ⟨c', du, cell.layout, shp, content, ?_⟩, ?_, hst⟩
    · show (readRun (State.empty dom dR) [] run)[a]? = _
      rw [h, ← hg]
      simp only [toHandle]
    · show (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)).cellsAt n cap.loc =
        some (cell.size, cap.gen, cell.state)
      rw [cellsAt_after dom domB run hres n hn cap.loc, hc]
      simp only [Option.map_some, hg]

end Gabbro.Core.AB
