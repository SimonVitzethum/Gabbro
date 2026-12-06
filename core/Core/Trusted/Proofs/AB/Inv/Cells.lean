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

variable {dR : Option (Nat × Nat)}

/-- Every recorded cell was created by an earlier allocation of the reading with its base, generation,
    extent, label, kind and purpose. -/
theorem cells_created_kind (dom : Ctx → Domain) (run : Run) :
    ∀ n, n ≤ run.length → ∀ base cell, ((State.empty dom dR).after (run.take n)).cells base = some cell →
      ∃ a c' du, a < n ∧
        (readRun (State.empty dom dR) [] run)[a]? = some (.alloc c' base cell.size cell.gen cell.owner cell.label
          (toCellKind cell.kind cell.exec) cell.purpose du cell.layout) := by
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
        ∃ a c' du, a < n + 1 ∧
          (readRun (State.empty dom dR) [] run)[a]? = some (.alloc c' base cell.size cell.gen cell.owner cell.label
            (toCellKind cell.kind cell.exec) cell.purpose du cell.layout) := by
      intro cell' hc hs hg hl hly hk hp hx ho
      obtain ⟨a, c', du, ha, he⟩ := ih (by omega) base cell' hc
      rw [hs, hg, hl, hly, hk, hp, hx, ho] at he
      exact ⟨a, c', du, by omega, he⟩
    cases ht : touchesCells run[n] with
    | false =>
      rw [apply_cells_other _ _ ht] at h
      exact hold cell h rfl rfl rfl rfl rfl rfl rfl rfl
    | true =>
      cases hr : run[n] with
      | alloc c b size label kind purpose dur layout exec =>
        rw [hr, apply_alloc_cells] at h
        split at h
        · next hb =>
          subst hb
          cases h
          refine ⟨n, c, dur, by omega, ?_⟩
          rw [readRun_get _ run n hnl, hr]
          rfl
        · exact hold cell h rfl rfl rfl rfl rfl rfl rfl rfl
      | free c via dur =>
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
      | _ => rw [hr] at ht; cases ht

/-- Every recorded cell was created by an earlier allocation of the reading with its base, generation,
    extent and label. -/
theorem cells_created (dom : Ctx → Domain) (run : Run) :
    ∀ n, n ≤ run.length → ∀ base cell, ((State.empty dom dR).after (run.take n)).cells base = some cell →
      ∃ a c' o k p du, a < n ∧
        (readRun (State.empty dom dR) [] run)[a]? = some (.alloc c' base cell.size cell.gen o cell.label k p du cell.layout) := by
  intro n hn base cell h
  obtain ⟨a, c', du, ha, he⟩ := cells_created_kind dom run n hn base cell h
  exact ⟨a, c', cell.owner, _, _, du, ha, he⟩

/-- The label A reads through a handle of a recorded cell's generation is the label B gives the handle. -/
theorem cellLabel_agrees {dom : Ctx → Domain} {run : Run} {n : Nat} (hn : n ≤ run.length) (domB : Ctx → Nat)
    {cap : Cap} {cell : Cell} (hc : ((State.empty dom dR).after (run.take n)).cells cap.loc = some cell)
    (hg : cap.gen = cell.gen) :
    (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR).CellLabel (toHandle cap)
      (cellLabel ((State.empty dom dR).after (run.take n)) cap) := by
  obtain ⟨a, c', o, k, p, du, _, he⟩ := cells_created dom run n hn cap.loc cell hc
  have hl : cellLabel ((State.empty dom dR).after (run.take n)) cap = cell.label := by
    unfold cellLabel
    rw [hc]
    rfl
  rw [hl]
  refine Or.inl ⟨a, cell.size, o, k, p, c', du, cell.layout, ?_⟩
  show (readRun (State.empty dom dR) [] run)[a]? = _
  rw [he]
  show some (Ev.alloc c' cap.loc cell.size cell.gen o cell.label k p du cell.layout) =
    some (Ev.alloc c' cap.loc cell.size cap.gen o cell.label k p du cell.layout)
  rw [hg]

end Gabbro.Core.AB
