module

public import Core.Trusted.Proofs.AB.Agree.Temporal
import Mathlib.Data.List.Nodup

/-
  A and B agree on memory limits. A cell B counts at an event `i` is alive there and created since the last
  start: in A it stays in its place, live and with its size and owner, from its allocation to `i`, since
  nothing reuses its place or ends it before `i`. So the cells B counts are distinct live cells of A's
  state at `i`, all since the last start, and A's limit bounds their sizes.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- The target of a happens-before is an event. -/
theorem hb_target {dom : Ctx → Domain} {run : Run} {i j : Nat} (h : Hb (readX dom dR ua run) i j) :
    ((readX dom dR ua run).event j).isSome = true := by
  induction h with
  | po hp =>
    obtain ⟨_, _, b, _, hb, _⟩ := hp
    exact Option.isSome_iff_exists.mpr ⟨_, hb⟩
  | sw hs =>
    rcases hs with ⟨_, _, _, _, _, _, _, _, _, hj, _⟩ | ⟨_, hh⟩ | ⟨_, _, _, _, _, _, hj, _⟩ | ⟨_, _, _, _, hj, _⟩ |
      ⟨_, ⟨_, _, _, _, _, hj, _⟩ | ⟨_, _, _, _, _, _, hj⟩⟩ | ⟨_, _, _, _, _, _, _, _, hj, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, hj, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hj, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hj, _, _, _, _, _⟩ | ⟨_, _, _, hp, hj⟩ | ⟨_, _, _, _, hj, _, _⟩ |
      ⟨_, _, _, _, _, _, _, hj, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, hj, _, _, _, _, _, _, _, ⟨rfl, _⟩ | ⟨_, hj'⟩⟩
    · exact Option.isSome_iff_exists.mpr ⟨_, hj⟩
    · rcases hh with ⟨_, _, _, _, _, hj, _⟩ | ⟨_, _, _, _, _, _, _, hj, _⟩ | ⟨_, hj⟩ |
        ⟨_, _, _, _, _, _, hj, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hj, _⟩ |
        ⟨_, _, _, _, hj, _⟩ | ⟨_, _, hj⟩ | ⟨_, _, _, _, hj⟩
      all_goals
        first
          | exact Option.isSome_iff_exists.mpr ⟨_, hj⟩
          | (rcases hj with hj | hj <;> exact Option.isSome_iff_exists.mpr ⟨_, hj⟩)
          | (rcases hj with hj | ⟨cv, hj⟩ <;> exact Option.isSome_iff_exists.mpr ⟨_, hj⟩)
    · exact Option.isSome_iff_exists.mpr ⟨_, hj⟩
    · exact Option.isSome_iff_exists.mpr ⟨_, hj⟩
    · exact Option.isSome_iff_exists.mpr ⟨_, hj⟩
    · exact Option.isSome_iff_exists.mpr ⟨_, hj⟩
    · exact Option.isSome_iff_exists.mpr ⟨_, hj⟩
    · exact Option.isSome_iff_exists.mpr ⟨_, hj⟩
    · exact Option.isSome_iff_exists.mpr ⟨_, hj⟩
    · exact Option.isSome_iff_exists.mpr ⟨_, hj⟩
    · exact Option.isSome_iff_exists.mpr ⟨_, hj⟩
    · exact Option.isSome_iff_exists.mpr ⟨_, hj⟩
    · exact Option.isSome_iff_exists.mpr ⟨_, hj⟩
    · exact Option.isSome_iff_exists.mpr ⟨_, hj⟩
    · exact Option.isSome_iff_exists.mpr ⟨_, hj'⟩
  | trans _ _ _ ih => exact ih

theorem lt_of_hb {dom : Ctx → Domain} {run : Run} {i j : Nat} (h : Hb (readX dom dR ua run) i j) : j < run.length := by
  have hs := hb_target h
  cases he : (readX dom dR ua run).event j with
  | none => rw [he] at hs; cases hs
  | some e => exact (reading_at (he : (readRun (State.empty dom dR) [] run)[j]? = _)).1

/-- An allocation of the reading is the reading of an allocation step of A. -/
theorem run_alloc_of {dom : Ctx → Domain} {run : Run} {a : Nat} {c : Ctx} {base size gen o lb : Nat} {k : CellKind}
    {p du : Nat} {ly : Nat → Option (Nat × Nat)}
    (he : (readX dom dR ua run).event a = some (.alloc c base size gen o lb k p du ly shp)) :
    ∃ kd ex shp, run[a]? = some (.alloc c base size lb kd p du ly ex shp) ∧
      gen = (((State.empty dom dR).after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1) ∧
      o = ((State.empty dom dR).after (run.take a)).dom c := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[a]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[a] = st
  intro hs
  cases st with
  | alloc c' b' s' l' k' p' d' y' x' shp =>
    injection hs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    subst h1 h2 h3 h6 h8 h9 h10 h11
    exact ⟨k', x', shp, rfl, h4, h5⟩
  | _ => cases hs

/-- An unzeroed allocation of the reading is the reading of an unzeroed allocation step of A. -/
theorem run_allocFresh_of {dom : Ctx → Domain} {run : Run} {a : Nat} {c : Ctx} {base size gen o lb : Nat} {k : CellKind}
    {p du : Nat} {ly : Nat → Option (Nat × Nat)} {content : Loc → Nat}
    (he : (readX dom dR ua run).event a = some (.allocFresh c base size gen o lb k p du ly shp content)) :
    ∃ kd ex shp content, run[a]? = some (.allocFresh c base size lb kd p du ly ex shp content) ∧
      gen = (((State.empty dom dR).after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1) ∧
      o = ((State.empty dom dR).after (run.take a)).dom c := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[a]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[a] = st
  intro hs
  cases st with
  | allocFresh c' b' s' l' k' p' d' y' x' shp' content' =>
    injection hs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    subst h1 h2 h3 h6 h8 h9 h10 h11 h12
    exact ⟨k', x', shp, content, rfl, h4, h5⟩
  | _ => cases hs

/-- The cell an allocation of A created stays in its place, unchanged, while nothing ends it. -/
theorem cell_stays {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {a i : Nat} {c : Ctx} {base size lb : Nat} {kd : Kind} {p du : Nat} {ly : Nat → Option (Nat × Nat)} {ex : Bool}
    (ha : run[a]? = some (.alloc c base size lb kd p du ly ex shp) ∨
      ∃ content, run[a]? = some (.allocFresh c base size lb kd p du ly ex shp content)) (hi : i ≤ run.length)
    (hlive : ∀ f, (readX dom dR ua run).Ends f base
      ((((State.empty dom dR).after (run.take a)).cells base).elim 0 fun cell => cell.gen + 1) →
      f = i ∨ Hb (readX dom dR ua run) i f)
      (hnc : ∀ k, a < k → k < i → run[k]? ≠ some .crash ∧ run[k]? ≠ some .crashWarm) :
    ∀ d, a + 1 + d ≤ i →
      ((State.empty dom dR).after (run.take (a + 1 + d))).cells base = ((State.empty dom dR).after (run.take (a + 1))).cells base := by
  have hal : a < run.length := by
    rcases ha with ha | ⟨content, ha⟩ <;> exact (List.getElem?_eq_some_iff.mp ha).1
  have hfirst : ((State.empty dom dR).after (run.take (a + 1))).cells base = some ⟨size, ((State.empty dom dR).after (run.take a)).dom c,
      (((State.empty dom dR).after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1), lb, kd, p, .live, ly, ex⟩ := by
    rcases ha with ha | ⟨content, ha⟩
    · rw [after_succ _ run hal]
      rw [List.getElem?_eq_getElem hal] at ha
      rw [Option.some.inj ha, apply_alloc_cells, if_pos rfl]
    · rw [after_succ _ run hal]
      rw [List.getElem?_eq_getElem hal] at ha
      rw [Option.some.inj ha, apply_allocFresh_cells, if_pos rfl]
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro hd
    have hk : a + 1 + d < run.length := by omega
    have hcur := ih (by omega)
    rw [hfirst] at hcur
    rw [show a + 1 + (d + 1) = a + 1 + d + 1 from rfl, after_succ _ run hk, hfirst]
    have hms := allSteps_at hR.guar.memorySafe hk
    -- an end of the cell at step `a + 1 + d` would come before `i`
    have noEnd : ∀ (via : Cap), via.loc = base → Usable ((State.empty dom dR).after (run.take (a + 1 + d))) (run[a + 1 + d]).ctx via →
        (readX dom dR ua run).Ends (a + 1 + d) base via.gen → False := by
      intro via hl hu hend
      obtain ⟨_, cell', hcell', _, hgen'⟩ := hu
      rw [hl, hcur] at hcell'
      cases hcell'
      rw [hgen'] at hend
      rcases hlive _ hend with h | h
      · omega
      · have := hR.hb _ _ h
        omega
    cases hr : run[a + 1 + d] with
    | alloc c' b' s' l' k' p' d' y' x' shp =>
      rw [apply_alloc_cells]
      split
      · next hb =>
        rw [hr] at hms
        have := hms.2.1 _ (by rw [hb] at hcur; exact hcur)
        cases this
      · exact hcur
    | allocFresh c' b' s' l' k' p' d' y' x' shp content =>
      rw [apply_allocFresh_cells]
      split
      · next hb =>
        rw [hr] at hms
        have := hms.2.1 _ (by rw [hb] at hcur; exact hcur)
        cases this
      · exact hcur
    | free c' via d' shp =>
      rw [apply_free_cells]
      split
      · next hb =>
        rw [hr] at hms
        exfalso
        rcases hms with ⟨hu, _⟩ | ⟨_, _, cell', hc', hq, _⟩
        · obtain ⟨_, cell', hc', hl', hg'⟩ := id hu
          refine noEnd via hb.symm (by rw [hr]; exact hu) (Or.inl ⟨c', toHandle via, d', shp, ?_, hb.symm, rfl,
            not_revokedBefore dom run hR.guar.memorySafe (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic)
              (Nat.le_of_lt hk) (by rw [hb]; exact hc') hg'.symm hl'⟩)
          exact ev_of_run (by rw [List.getElem?_eq_getElem hk, hr])
        · rw [← hb, hcur] at hc'
          cases hc'
          cases hq
      · exact hcur
    | quarantine c' via shp =>
      rw [apply_quarantine_cells]
      split
      · next hb =>
        rw [hr] at hms
        exfalso
        refine noEnd via hb.symm (by rw [hr]; exact hms) (Or.inr (Or.inl ⟨c', toHandle via, shp, ?_, hb.symm, rfl⟩))
        exact ev_of_run (by rw [List.getElem?_eq_getElem hk, hr])
      · exact hcur
    | revoke c' via shp =>
      rw [apply_revoke_cells]
      split
      · next hb =>
        rw [hr] at hms
        exfalso
        refine noEnd via hb.symm (by rw [hr]; exact hms) (Or.inr (Or.inr ⟨c', toHandle via, shp, ?_, hb.symm, rfl⟩))
        exact ev_of_run (by rw [List.getElem?_eq_getElem hk, hr])
      · exact hcur
    | crash => exact absurd (by rw [List.getElem?_eq_getElem hk, hr]) ((hnc _ (by omega) (by omega)).1)
    | crashWarm => exact absurd (by rw [List.getElem?_eq_getElem hk, hr]) ((hnc _ (by omega) (by omega)).2)
    | restore snap =>
      exact absurd (hr ▸ List.getElem_mem hk) (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap)
    | _ => rw [apply_cells_other _ _ rfl]; exact hcur

theorem apply_sinceStart_mono {x : Loc} (s : State) (r : Step) (hr : r ≠ .crash ∧ r ≠ .crashWarm)
    (hres : ∀ snap : Snap, r ≠ .restore snap) (h : x ∈ s.sinceStart) :
    x ∈ (Step.apply s r).sinceStart := by
  cases r <;> first | exact h | exact List.mem_cons_of_mem _ h | exact absurd rfl hr.1 | exact absurd rfl hr.2 | exact absurd rfl (hres _)

/-- The base of the cell an event of `x` creates, or zero. -/
def allocBase (x : Execution) (a : Nat) : Nat :=
  match x.event a with
  | some (.alloc _ base ..) => base
  | some (.allocFresh _ base ..) => base
  | _ => 0

/-- A cell B counts at `i` was allocated before `i`, and from then to `i` A keeps it in its place, live,
    with its size and owner, and since the last start. -/
theorem member_facts {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i a d : Nat} {c : Ctx} {base size gen lb : Nat} {kind : CellKind} {purpose dur : Nat}
    {ly : Nat → Option (Nat × Nat)}
    (he : (readX dom dR ua run).event a = some (.alloc c base size gen d lb kind purpose dur ly shp) ∨
      ∃ content, (readX dom dR ua run).event a = some (.allocFresh c base size gen d lb kind purpose dur ly shp content))
    (hlv : (readX dom dR ua run).LiveAt i base gen) (hnc : ¬ (readX dom dR ua run).CrashBetween a i) :
    a < i ∧ i < run.length ∧ base ∈ ((State.empty dom dR).after (run.take i)).sinceStart ∧
      (∀ τ, a < τ → τ ≤ i → ((State.empty dom dR).after (run.take τ)).cells base =
        ((State.empty dom dR).after (run.take (a + 1))).cells base) ∧
      ∃ cell, ((State.empty dom dR).after (run.take (a + 1))).cells base = some cell ∧ cell.state = .live ∧
        cell.owner = d ∧ cell.size = size := by
  obtain ⟨kd, ex, shp2, hra, hgen, hown⟩ : ∃ kd ex shp2, (run[a]? = some (.alloc c base size lb kd purpose dur ly ex shp2) ∨
      ∃ cv, run[a]? = some (.allocFresh c base size lb kd purpose dur ly ex shp2 cv)) ∧
      gen = (((State.empty dom dR).after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1) ∧
      d = ((State.empty dom dR).after (run.take a)).dom c := by
    rcases he with he | ⟨cv, he⟩
    · obtain ⟨kd, ex, shp2, hra, hgen, hown⟩ := run_alloc_of he
      exact ⟨kd, ex, shp2, Or.inl hra, hgen, hown⟩
    · obtain ⟨kd, ex, shp2, cv2, hra, hgen, hown⟩ := run_allocFresh_of he
      exact ⟨kd, ex, shp2, Or.inr ⟨cv2, hra⟩, hgen, hown⟩
  obtain ⟨a', s', o', l', k', p', hcr', hb', _, hends⟩ := hlv
  have haa : a' = a := by
    rcases hcr' with ⟨c', du', ly', shp', ha'⟩ | ⟨c', du', ly', shp', cv', ha'⟩
    · by_cases h : a' = a
      · exact h
      · rcases he with he | ⟨cv, he⟩
        · exact (reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a' a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) (fun _ => 0) h (Or.inl ha') (Or.inl he)).elim
        · exact (reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a' a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) cv h (Or.inl ha') (Or.inr he)).elim
    by_cases h : a' = a
    · exact h
    · rcases he with he | ⟨cv, he⟩
      · exact (reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a' a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv' (fun _ => 0) h (Or.inr ha') (Or.inl he)).elim
      · exact (reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a' a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv' cv h (Or.inr ha') (Or.inr he)).elim
  subst haa
  have hai := hR.hb _ _ hb'
  have hil := lt_of_hb hb'
  have hal : a' < run.length := by omega
  rw [hgen] at hends
  have stays := cell_stays hR hra (Nat.le_of_lt hil) hends fun k h1 h2 => ⟨fun hk => hnc ⟨k,
    Or.inl ((crash_reading (dR := dR) (dom := dom)).mp hk),
    hb_to_crash h1 (isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega))
      ((crash_reading (dR := dR) (dom := dom)).mp hk),
    hb_from_crash h2 ((crash_reading (dR := dR) (dom := dom)).mp hk)
      (isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega))⟩,
    fun hk => hnc ⟨k,
    Or.inr ((crashWarm_reading (dR := dR) (dom := dom)).mp hk),
    hb_to_crashWarm h1 (isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega))
      ((crashWarm_reading (dR := dR) (dom := dom)).mp hk),
    hb_from_crashWarm h2 ((crashWarm_reading (dR := dR) (dom := dom)).mp hk)
      (isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega))⟩⟩
  have hfirst : ((State.empty dom dR).after (run.take (a' + 1))).cells base = some ⟨size,
      ((State.empty dom dR).after (run.take a')).dom c,
      (((State.empty dom dR).after (run.take a')).cells base).elim 0 (fun cell => cell.gen + 1), lb, kd, purpose,
      .live, ly, ex⟩ := by
    rcases hra with hra | ⟨cv, hra⟩
    · rw [after_succ _ run hal]
      rw [List.getElem?_eq_getElem hal] at hra
      rw [Option.some.inj hra, apply_alloc_cells, if_pos rfl]
    · rw [after_succ _ run hal]
      rw [List.getElem?_eq_getElem hal] at hra
      rw [Option.some.inj hra, apply_allocFresh_cells, if_pos rfl]
  have hs0 : base ∈ ((State.empty dom dR).after (run.take (a' + 1))).sinceStart := by
    rcases hra with hra | ⟨cv, hra⟩
    · rw [after_succ _ run hal]
      rw [List.getElem?_eq_getElem hal] at hra
      rw [Option.some.inj hra]
      exact List.mem_cons_self ..
    · rw [after_succ _ run hal]
      rw [List.getElem?_eq_getElem hal] at hra
      rw [Option.some.inj hra]
      exact List.mem_cons_self ..
  have haS : ((readRun (State.empty dom dR) [] run)[a']?).isSome = true := by
    rcases he with he | ⟨cv, he⟩
    · rw [show (readRun (State.empty dom dR) [] run)[a']? = _ from he]; rfl
    · rw [show (readRun (State.empty dom dR) [] run)[a']? = _ from he]; rfl
  have hiS : ((readRun (State.empty dom dR) [] run)[i]?).isSome = true := hb_target hb'
  have hsi := keeps_until_crash (State.empty dom dR) run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (fun s => base ∈ s.sinceStart)
    (fun s r hr hres h => apply_sinceStart_mono s r hr hres h) hs0 (i - (a' + 1)) (by omega)
    (fun m h1 h2 => ⟨fun hc => hnc (crash_between_of hai haS hiS ⟨m, by omega, by omega, Or.inl hc⟩), fun hc => hnc (crash_between_of hai haS hiS ⟨m, by omega, by omega, Or.inr hc⟩)⟩)
  rw [show a' + 1 + (i - (a' + 1)) = i by omega] at hsi
  refine ⟨hai, hil, hsi, fun τ h1 h2 => ?_, _, hfirst, rfl, hown.symm, rfl⟩
  have := stays (τ - (a' + 1)) (by omega)
  rwa [show a' + 1 + (τ - (a' + 1)) = τ by omega] at this


end Gabbro.Core.AB
