module

public import Core.Trusted.Properties

/-
  Facts about happens-before on the steps of a run: it goes forward, a run with at most one step that uses a
  cell has no race, and a run of two unsynchronised accesses of different contexts has one.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Happens-before on steps goes forward. -/
theorem stepHb_lt {run : Run} {i j : Nat} (h : StepHb run i j) : i < j := by
  induction h with
  | po hlt _ _ _ _ _ => exact hlt
  | sync hs => exact hs.1
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

/-- The step uses or ends a cell, ends a context or switches its domain. A drain touches the cell
    its word lies in (it is the visibility point of a queued device write there). -/
def Step.touchesCell (r : Step) : Bool :=
  r.capUsed.isSome || match r with
    | .endCtx _ shp => true
    | .switchDomain .. => true
    | .ctEq .. => true
    | .preempt .. => true
    | .drainDev _ => true
    | .drainDevTo .. => true
    | _ => false

theorem touch_touches {r : Step} {l : Loc} (h : r.ReadsMem l ∨ r.WritesMem l) : r.touchesCell = true := by
  cases r <;> first | rfl | (rcases h with h | h <;> cases h)

theorem capEnded_touches {r : Step} {e : Cap} (h : r.capEnded = some e) : r.touchesCell = true := by
  cases r <;> first | rfl | cases h

/-- Two different steps with a property make two entries of the run filtered by it. -/
theorem two_steps {p : Step → Bool} {run : Run} {i j : Nat} {a b : Step} (hij : i ≠ j) (ha : run[i]? = some a)
    (hb : run[j]? = some b) (hA : p a = true) (hB : p b = true) :
    2 ≤ (run.filter p).length := by
  induction run generalizing i j with
  | nil => cases ha
  | cons x xs ih =>
    have hone : ∀ (k : Nat) (s : Step), xs[k]? = some s → p s = true → 1 ≤ (xs.filter p).length :=
      fun k s hk hs => List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_of_getElem? hk, hs⟩)
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j =>
        have hx : x = a := Option.some.inj ha
        subst hx
        have h1 := hone j b hb hB
        rw [List.filter_cons, if_pos hA, List.length_cons]
        omega
    | succ i =>
      cases j with
      | zero =>
        have hx : x = b := Option.some.inj hb
        subst hx
        have h1 := hone i a ha hA
        rw [List.filter_cons, if_pos hB, List.length_cons]
        omega
      | succ j =>
        have h2 := ih (fun h => hij (by rw [h])) ha hb
        rw [List.filter_cons]
        split
        · rw [List.length_cons]
          omega
        · exact h2

/-- A run with at most one step that uses a cell or ends a context has no race. -/
theorem raceFree_of_cells {init : State} {run : Run} (h : (run.filter Step.touchesCell).length ≤ 1) :
    RaceFree init run := by
  refine ⟨?_, fun i f c cap e _shp hi _ he _ _ hfi => ?_, fun i c d' z cz e _shp hi hz hzi _ => ?_,
    fun w z c v ev a d cz e hw _ _ _ hz hwz _ _ _ => ?_,
    fun i f c d' cap e _shp hi _ he _ _ hfi => ?_,
    fun i f via cz e hi hf hfi _ => ?_⟩
  rotate_left 3
  · exfalso
    have := two_steps (p := Step.touchesCell) (Nat.ne_of_lt hwz) hw hz rfl rfl
    omega
  · exfalso
    cases hrf : run[f]? with
    | none => rw [hrf] at he; cases he
    | some rf =>
      rw [hrf] at he
      have := two_steps (p := Step.touchesCell) (Nat.ne_of_lt hfi) hrf hi (capEnded_touches he) rfl
      omega
  · exfalso
    cases hri : run[i]? with
    | none => rw [hri] at hi; cases hi
    | some ri =>
      rw [hri] at hi
      have := two_steps (p := Step.touchesCell) (Nat.ne_of_lt hfi) hf hri rfl (capEnded_touches hi)
      omega
  rotate_left
  · exfalso
    cases hrf : run[f]? with
    | none => rw [hrf] at he; cases he
    | some rf =>
      rw [hrf] at he
      have := two_steps (p := Step.touchesCell) (Nat.ne_of_lt hfi) hrf hi (capEnded_touches he) rfl
      omega
  · exfalso
    have := two_steps (p := Step.touchesCell) (Nat.ne_of_lt hzi) hz hi rfl rfl
    omega
  rintro i j (⟨c1, v1, e1, a1, d1, c2, v2, e2, a2, d2, ha, hb, ⟨_, hctx, _⟩, _, _, _⟩ | ⟨u, e, hu, he, _, _, hij, _⟩ |
    ⟨cw, key, dest, e, hw, he, _, hij, _⟩ | ⟨ca, va, eva, aa, da, ce, ee, hacc, here, _, _, _, _⟩ |
    ⟨ri, l, c2, v2, e2, a2, d2, hri, htouch, hj5, _, _, _, _⟩ | ⟨ri, rj, l, hri, hrj, hw6, ht6, hne6, _, _⟩ |
    ⟨c7, a7, b7, d7, t7, e, hi7, he, _, hij, _⟩ | ⟨c8, key8, n8, p8, al8, d8, e, hi8, he, _, hij, _⟩ |
    ⟨ri9, l9, c9, e9, hri9, ht9, hj9, _, _, _⟩ |
    ⟨c10, v10, ev10, a10, d10, l10, cw10, vw10, ew10, ha10, hb10, _, _, _, _, _, _⟩ |
    ⟨l11, cw11, vw11, ew11, c11, v11, ev11, a11, d11, ha11, hb11, _, _, _, _, _, _⟩ |
    ⟨c12, v12, ev12, c12', e12, ha12, hb12, _, _, _, _⟩ |
    ⟨l13, cw13, vw13, ew13, c13, e13, ha13, hb13, _, _, _, _, _, _⟩ |
    ⟨c14, v14, ev14, a14, d14, cw14, vw14, ew14, val14, ha14, hb14, _, _, _, _⟩ |
    ⟨cw15, vw15, ew15, val15, c15, v15, ev15, a15, d15, ha15, hb15, _, _, _, _⟩ |
    ⟨cw16, vw16, ew16, val16, c16, e16, ha16, hb16, _, _, _, _, _⟩ | ⟨_, _, _, _, _, ha17, hb17, _, _, hij, _⟩)
  · by_cases hij : i = j
    · subst hij
      rw [ha] at hb
      cases hb
      exact hctx rfl
    · have := two_steps (p := Step.touchesCell) hij ha hb rfl rfl
      omega
  · cases hri : run[i]? with
    | none => rw [hri] at hu; cases hu
    | some ri =>
      cases hrj : run[j]? with
      | none => rw [hrj] at he; cases he
      | some rj =>
        rw [hri] at hu
        rw [hrj] at he
        have hti : ri.touchesCell = true := by
          show (ri.capUsed.isSome || _) = true
          rw [show ri.capUsed = some u from hu]
          rfl
        have := two_steps (p := Step.touchesCell) (Nat.ne_of_lt hij) hri hrj hti (capEnded_touches he)
        omega
  · cases hrj : run[j]? with
    | none => rw [hrj] at he; cases he
    | some rj =>
      rw [hrj] at he
      have := two_steps (p := Step.touchesCell) (Nat.ne_of_lt hij) hw hrj rfl (capEnded_touches he)
      omega
  · by_cases hij : i = j
    · subst hij
      rw [hacc] at here
      cases here
    · have := two_steps (p := Step.touchesCell) hij hacc here rfl rfl
      omega
  · by_cases hij : i = j
    · subst hij
      rw [hri] at hj5
      cases hj5
      rcases htouch with ht | ht <;> cases ht
    · have := two_steps (p := Step.touchesCell) hij hri hj5 (touch_touches htouch) rfl
      omega
  · have := two_steps (p := Step.touchesCell) hne6 hri hrj (touch_touches (Or.inr hw6)) (touch_touches ht6)
    omega
  · cases hrj : run[j]? with
    | none => rw [hrj] at he; cases he
    | some rj =>
      rw [hrj] at he
      have := two_steps (p := Step.touchesCell) (Nat.ne_of_lt hij) hi7 hrj rfl (capEnded_touches he)
      omega
  · cases hrj : run[j]? with
    | none => rw [hrj] at he; cases he
    | some rj =>
      rw [hrj] at he
      have := two_steps (p := Step.touchesCell) (Nat.ne_of_lt hij) hi8 hrj rfl (capEnded_touches he)
      omega
  · by_cases hij : i = j
    · subst hij
      rw [hri9] at hj9
      cases hj9
      rcases ht9 with ht | ht <;> cases ht
    · have := two_steps (p := Step.touchesCell) hij hri9 hj9 (touch_touches ht9) rfl
      omega
  · by_cases hij : i = j
    · subst hij
      rw [ha10] at hb10
      cases hb10
    · have := two_steps (p := Step.touchesCell) hij ha10 hb10 rfl rfl
      omega
  · by_cases hij : i = j
    · subst hij
      rw [ha11] at hb11
      cases hb11
    · have := two_steps (p := Step.touchesCell) hij ha11 hb11 rfl rfl
      omega
  · by_cases hij : i = j
    · subst hij
      rw [ha12] at hb12
      cases hb12
    · have := two_steps (p := Step.touchesCell) hij ha12 hb12 rfl rfl
      omega
  · by_cases hij : i = j
    · subst hij
      rw [ha13] at hb13
      cases hb13
    · have := two_steps (p := Step.touchesCell) hij ha13 hb13 rfl rfl
      omega
  · by_cases hij : i = j
    · subst hij
      rw [ha14] at hb14
      cases hb14
    · have := two_steps (p := Step.touchesCell) hij ha14 hb14 rfl rfl
      omega
  · by_cases hij : i = j
    · subst hij
      rw [ha15] at hb15
      cases hb15
    · have := two_steps (p := Step.touchesCell) hij ha15 hb15 rfl rfl
      omega
  · by_cases hij : i = j
    · subst hij
      rw [ha16] at hb16
      cases hb16
    · have := two_steps (p := Step.touchesCell) hij ha16 hb16 rfl rfl
      omega
  · have := two_steps (p := Step.touchesCell) (Nat.ne_of_lt hij) ha17 hb17 rfl rfl
    omega

end Gabbro.Core.Ref
