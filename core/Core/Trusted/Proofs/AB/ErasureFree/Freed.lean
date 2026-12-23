module

public import Core.Trusted.Proofs.AB.ErasureFree.Labels

/-!
  A freed cell outside the durable region holds no secret on A, although its domain may switch away over it: what
  ended the cell was a free, which found its words erased, or a crash, which lost them.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- A cell that is not freed at `m` and freed at `m + d` was freed in between, by a crash or by a free of it. -/
theorem freed_between {dom : Ctx → Domain} {run : Run} {base m d : Nat}
    (hres : ∀ snap : Snap, .restore snap ∉ run) (hd : m + d ≤ run.length)
    (h0 : ∃ cell, ((State.empty dom dR).after (run.take m)).cells base = some cell ∧ cell.state ≠ .freed)
    (h1 : ∃ cell, ((State.empty dom dR).after (run.take (m + d))).cells base = some cell ∧ cell.state = .freed) :
    ∃ k, m ≤ k ∧ k < m + d ∧ (run[k]? = some .crash ∨ run[k]? = some .crashWarm ∨
      ∃ c via dur shp, run[k]? = some (.free c via dur shp) ∧ via.loc = base) := by
  obtain ⟨k, hk1, hk2, ⟨cell, hc, hl⟩, hout⟩ := lost_between
    (P := fun s => ∃ cell, s.cells base = some cell ∧ cell.state ≠ .freed) (init := State.empty dom dR) (run := run)
    (m := m) d h0 (by
      rintro ⟨c2, hc2, hl2⟩
      obtain ⟨c1, hc1, hf1⟩ := h1
      rw [hc1] at hc2
      exact hl2 (Option.some.inj hc2 ▸ hf1))
  have hkl : k < run.length := by omega
  have hget : run[k]? = some run[k] := List.getElem?_eq_getElem hkl
  refine ⟨k, hk1, hk2, ?_⟩
  rw [after_succ _ run hkl] at hout
  revert hget hout
  generalize run[k] = st
  intro hout hget
  cases ht : touchesCells st with
  | false => exact absurd ⟨cell, by rw [apply_cells_other _ _ ht]; exact hc, hl⟩ hout
  | true =>
    cases st with
    | alloc c b size lb kd p du ly ex shp =>
      refine absurd ?_ hout
      rw [apply_alloc_cells]
      by_cases hb : base = b
      · rw [if_pos hb]
        exact ⟨_, rfl, fun h => by cases h⟩
      · rw [if_neg hb]
        exact ⟨cell, hc, hl⟩
    | allocFresh c b size lb kd p du ly ex shp content =>
      refine absurd ?_ hout
      rw [apply_allocFresh_cells]
      by_cases hb : base = b
      · rw [if_pos hb]
        exact ⟨_, rfl, fun h => by cases h⟩
      · rw [if_neg hb]
        exact ⟨cell, hc, hl⟩
    | free c via dur shp =>
      by_cases hb : base = via.loc
      · exact Or.inr (Or.inr ⟨c, via, dur, shp, hget, hb.symm⟩)
      · refine absurd ?_ hout
        rw [apply_free_cells, if_neg hb]
        exact ⟨cell, hc, hl⟩
    | quarantine c via =>
      refine absurd ?_ hout
      rw [apply_quarantine_cells]
      by_cases hb : base = via.loc
      · rw [if_pos hb, ← hb, hc]
        exact ⟨_, rfl, fun h => by cases h⟩
      · rw [if_neg hb]
        exact ⟨cell, hc, hl⟩
    | revoke c via =>
      refine absurd ?_ hout
      rw [apply_revoke_cells]
      by_cases hb : base = via.loc
      · rw [if_pos hb, ← hb, hc]
        exact ⟨_, rfl, fun h => by cases h⟩
      · rw [if_neg hb]
        exact ⟨cell, hc, hl⟩
    | crash => exact Or.inl hget
    | crashWarm => exact Or.inr (Or.inl hget)
    | restore snap => exact absurd (List.mem_of_getElem? hget) (hres snap)
    | _ => cases ht

/-- Between a time its secret cell is not freed and one at which it is, with no creation at its base in between, a
    crash came, or a program context's record of a word of the cell was gone: the free demanded it. -/
theorem freed_erased {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {base l m i : Nat} {cw : Ctx} {cell0 : Cell} (hil : i ≤ run.length) (hmi : m ≤ i)
    (hc0 : ((State.empty dom dR).after (run.take m)).cells base = some cell0) (hl0 : cell0.state ≠ .freed)
    (hlo : base ≤ l) (hcov : l < base + cell0.size) (hlab : 0 < cell0.label) (hout : decl.outside cw = false)
    (hno : ∀ k, m ≤ k → k < i → ∀ c size lb kd p du ly ex shp,
      ¬ (run[k]? = some (.alloc c base size lb kd p du ly ex shp) ∨
        ∃ content, run[k]? = some (.allocFresh c base size lb kd p du ly ex shp content)))
    (h1 : ∃ cell, ((State.empty dom dR).after (run.take i)).cells base = some cell ∧ cell.state = .freed) :
    ∃ k, m ≤ k ∧ k < i ∧ ((run[k]? = some .crash ∨ run[k]? = some .crashWarm) ∨
      (cw, l) ∉ ((State.empty dom dR).after (run.take k)).written) := by
  have hres := not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic
  obtain ⟨d, rfl⟩ : ∃ d, i = m + d := ⟨i - m, by omega⟩
  obtain ⟨k, hk1, hk2, hk⟩ := freed_between hres hil ⟨cell0, hc0, hl0⟩ h1
  refine ⟨k, hk1, hk2, ?_⟩
  rcases hk with hk | hk | ⟨c, via, dur, shp, hk, hb⟩
  · exact Or.inl (Or.inl hk)
  · exact Or.inl (Or.inr hk)
  · refine Or.inr fun hin => ?_
    have hkl : k < run.length := by omega
    have her := allSteps_at hR.guar.erasure hkl
    have hms := allSteps_at hR.guar.memorySafe hkl
    have hst : run[k] = .free c via dur shp := Option.some.inj ((List.getElem?_eq_getElem hkl).symm.trans hk)
    rw [hst] at her hms
    obtain ⟨cellk, hck, hgk⟩ : ∃ cell, ((State.empty dom dR).after (run.take k)).cells via.loc = some cell ∧
        via.gen = cell.gen := by
      rcases hms with ⟨⟨_, cellk, hck, _, hgk⟩, _⟩ | ⟨_, _, cellk, hck, _, hgk⟩ <;> exact ⟨cellk, hck, hgk⟩
    obtain ⟨c1, hc1, -, hflow, hcov1⟩ := cell_fields_keeps (dom := dom) (dR := dR) (m := m) hres hlo hcov (k - m)
      (by omega) hc0 (fun k' h1' h2' c' size' lb' kd' p' du' ly' ex' shp' hk' =>
        (hno k' h1' (by omega) c' size' lb' kd' p' du' ly' ex' shp' hk').elim)
    rw [show m + (k - m) = k by omega, ← hb] at hc1
    have hpos : 0 < cellk.label := by
      rw [Option.some.inj (hck.symm.trans hc1)]
      refine Nat.pos_of_ne_zero fun hz => ?_
      rw [hz] at hflow
      unfold Flows at hflow
      simp only [Nat.and_zero] at hflow
      exact absurd hflow (Nat.ne_of_lt hlab)
    have := her.1 cellk hck hgk.symm hpos cw l hin (by rw [hb]; exact hlo)
      (by rw [hb, Option.some.inj (hck.symm.trans hc1)]; exact hcov1)
    rw [this] at hout
    cases hout

end Gabbro.Core.AB
