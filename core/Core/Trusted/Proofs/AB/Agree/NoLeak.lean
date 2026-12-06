module

public import Core.Trusted.Proofs.AB.Agree.Held

/-
  A and B agree on leak freedom. A handle B finds a context holding at its end is in A's list of the
  context's handles; its cell was created, and after its creation it is either still live in A's state or
  some step ended it. At the end of the context A forbids a live cell among its handles, so a step ended
  the cell before, and A orders that end before the end of the context, in happens-before.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- After its allocation a cell of A stays live in its place, or a later step ends it. -/
theorem alloc_fate {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom run)
    {a : Nat} {c : Ctx} {base size lb : Nat} {kd : Kind} {p du : Nat} {ly : Nat → Option (Nat × Nat)} {ex : Bool}
    (ha : run[a]? = some (.alloc c base size lb kd p du ly ex)) :
    ∀ d, a + 1 + d ≤ run.length →
      (∃ cell, ((State.empty dom).after (run.take (a + 1 + d))).cells base = some cell ∧
        cell.gen = (((State.empty dom).after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1) ∧
        cell.state = .live) ∨
      ∃ f e, a < f ∧ f < a + 1 + d ∧ (run[f]?).bind Step.capEnded = some e ∧ e.loc = base ∧
        e.gen = (((State.empty dom).after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1) := by
  have hal : a < run.length := (List.getElem?_eq_some_iff.mp ha).1
  intro d
  induction d with
  | zero =>
    intro _
    left
    refine ⟨⟨size, ((State.empty dom).after (run.take a)).dom c,
      (((State.empty dom).after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1), lb, kd, p, .live, ly, ex⟩,
      ?_, rfl, rfl⟩
    rw [show a + 1 + 0 = a + 1 from rfl, after_succ _ run hal]
    rw [List.getElem?_eq_getElem hal] at ha
    rw [Option.some.inj ha, apply_alloc_cells, if_pos rfl]
  | succ d ih =>
    intro hd
    have hk : a + 1 + d < run.length := by omega
    rcases ih (by omega) with ⟨cell, hcell, hgen, hlive⟩ | ⟨f, e, h1, h2, h3, h4, h5⟩
    · rw [show a + 1 + (d + 1) = a + 1 + d + 1 from rfl, after_succ _ run hk]
      have hms := allSteps_at hR.guar.memorySafe hk
      have hget : run[a + 1 + d]? = some run[a + 1 + d] := List.getElem?_eq_getElem hk
      cases hr : run[a + 1 + d] with
      | alloc c' b' s' l' k' p' d' y' x' =>
        rw [apply_alloc_cells]
        split
        · next hb =>
          rw [hr] at hms
          have := hms.2.1 cell (by rw [← hb]; exact hcell)
          rw [hlive] at this
          cases this
        · exact Or.inl ⟨cell, hcell, hgen, hlive⟩
      | free c' via d' =>
        rw [apply_free_cells]
        split
        · next hb =>
          rw [hr] at hms
          obtain ⟨_, cell', hcell', _, hg'⟩ := hms.1
          rw [← hb, hcell] at hcell'
          cases hcell'
          exact Or.inr ⟨a + 1 + d, via, by omega, by omega, by rw [hget, hr]; rfl, hb.symm, hg'.trans hgen⟩
        · exact Or.inl ⟨cell, hcell, hgen, hlive⟩
      | quarantine c' via =>
        rw [apply_quarantine_cells]
        split
        · next hb =>
          rw [hr] at hms
          obtain ⟨_, cell', hcell', _, hg'⟩ := hms
          rw [← hb, hcell] at hcell'
          cases hcell'
          exact Or.inr ⟨a + 1 + d, via, by omega, by omega, by rw [hget, hr]; rfl, hb.symm, hg'.trans hgen⟩
        · exact Or.inl ⟨cell, hcell, hgen, hlive⟩
      | revoke c' via =>
        rw [apply_revoke_cells]
        split
        · next hb =>
          rw [hr] at hms
          obtain ⟨_, cell', hcell', _, hg'⟩ := hms
          rw [← hb, hcell] at hcell'
          cases hcell'
          exact Or.inr ⟨a + 1 + d, via, by omega, by omega, by rw [hget, hr]; rfl, hb.symm, hg'.trans hgen⟩
        · exact Or.inl ⟨cell, hcell, hgen, hlive⟩
      | _ =>
        rw [apply_cells_other _ _ rfl]
        exact Or.inl ⟨cell, hcell, hgen, hlive⟩
    · exact Or.inr ⟨f, e, h1, by omega, h3, h4, h5⟩

/-- The cell of a handle B finds held at `i` was created before `i`. -/
theorem created_of_holds {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom run)
    {c : Ctx} {h : Handle} {i : Nat} (hh : (readX dom run).Holds c h i) :
    ∃ a size o lb kd p, (readX dom run).Created a h.base size h.gen o lb kd p ∧ a < i := by
  obtain ⟨s, hsi, hg, _⟩ := hh
  have hsi' := hR.hb _ _ hsi
  rcases hg with ⟨size, o, lb, kd, p, du, ly, hes, _⟩ | ⟨d, a, hes⟩ | ⟨d, hes⟩ | ⟨h0, hes, hb0, hg0, _⟩
  · exact ⟨s, size, o, lb, kd, p, ⟨c, du, ly, hes⟩, hsi'⟩
  · obtain ⟨cap, a', hrs, hcap⟩ := run_grant_of hes
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (s + 1) s (Nat.lt_succ_self s) _ cap hrs rfl
    rw [show cap.loc = h.base from congrArg Handle.base hcap, show cap.gen = h.gen from congrArg Handle.gen hcap] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, by have := hR.hb _ _ hb; omega⟩
  · obtain ⟨cap, hrs, hcap⟩ := run_share_of hes
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (s + 1) s (Nat.lt_succ_self s) _ cap hrs rfl
    rw [show cap.loc = h.base from congrArg Handle.base hcap, show cap.gen = h.gen from congrArg Handle.gen hcap] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, by have := hR.hb _ _ hb; omega⟩
  · obtain ⟨via, hrs, hvia⟩ := run_protect_of hes
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (s + 1) s (Nat.lt_succ_self s) _ via hrs rfl
    rw [show via.loc = h.base from (congrArg Handle.base hvia).trans hb0,
      show via.gen = h.gen from (congrArg Handle.gen hvia).trans hg0] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, by have := hR.hb _ _ hb; omega⟩

/-- When a context of the reading of a run of A ends, every cell whose handle it holds has ended before. -/
theorem agree_noLeak {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom run) :
    NoLeak (readX dom run) := by
  intro i c h he hh
  have hri : run[i]? = some (.endCtx c) := by
    obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom) [] run)[i]? = _)
    rw [List.getElem?_eq_getElem hk]
    revert hs
    generalize run[i] = st
    intro hs
    cases st <;> cases hs
    rfl
  have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
  obtain ⟨cap, hcap, hch⟩ := holds_to_held hR he rfl rfl hh
  obtain ⟨a, size, o, lb, kd, p, ⟨c', du, ly, hea⟩, hai⟩ := created_of_holds hR hh
  obtain ⟨kd', ex, hra, hgen, _⟩ := run_alloc_of hea
  have hloc : cap.loc = h.base := congrArg Handle.base hch
  have hgn : cap.gen = h.gen := congrArg Handle.gen hch
  rcases alloc_fate hR hra (i - (a + 1)) (by omega) with ⟨cell, hcell, hcg, hlive⟩ | ⟨f, e, h1, h2, h3, h4, h5⟩
  · exfalso
    rw [show a + 1 + (i - (a + 1)) = i by omega] at hcell
    have hlk := allSteps_at hR.guar.leakFree hil
    rw [List.getElem?_eq_getElem hil] at hri
    rw [Option.some.inj hri] at hlk
    exact hlk cap hcap cell (by rw [hloc]; exact hcell) (by rw [hgn, hcg, hgen]) hlive
  · rw [show a + 1 + (i - (a + 1)) = i by omega] at h2
    rw [← hgen] at h5
    have hsh := hR.guar.raceFree.2.1 i f c cap e hri hcap h3 (h4.trans hloc.symm) (h5.trans hgn.symm) h2
    refine ⟨f, ?_, stepHb_read hR hsh⟩
    have hfl : f < run.length := by omega
    have hget : run[f]? = some run[f] := List.getElem?_eq_getElem hfl
    rw [hget] at h3
    revert hget h3
    generalize run[f] = st
    intro h3 hget
    cases st with
    | free c'' via d =>
      have h3' : via = e := Option.some.inj (h3 : some via = some e)
      subst h3'
      exact Or.inl ⟨c'', toHandle via, d, ev_of_run hget, h4, h5⟩
    | quarantine c'' via =>
      have h3' : via = e := Option.some.inj (h3 : some via = some e)
      subst h3'
      exact Or.inr (Or.inl ⟨c'', toHandle via, ev_of_run hget, h4, h5⟩)
    | revoke c'' via =>
      have h3' : via = e := Option.some.inj (h3 : some via = some e)
      subst h3'
      exact Or.inr (Or.inr ⟨c'', toHandle via, ev_of_run hget, h4, h5⟩)
    | _ => exact absurd (h3 : none = some e) (by intro h; cases h)

end Gabbro.Core.AB
