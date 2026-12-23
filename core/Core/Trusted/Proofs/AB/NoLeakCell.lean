module

public import Core.Trusted.Proofs.AB.NoLeakParts
public import Core.Trusted.Proofs.AB.Agree.Life.Owed

/- The cell component of `NoLeak` for the reading, split out of `AB/NoLeakParts` for size. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

theorem run_free_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {h : Handle} {d : Nat} {shp : Nat}
    (he : (readX dom dR ua run).event k = some (.free c h d shp)) :
    ∃ via, run[k]? = some (.free c via d shp) ∧ toHandle via = h := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | free c' via d' shp' => injection hs with h1 h2 h3 h4; subst h1 h3 h4; exact ⟨via, rfl, h2.symm⟩
  | _ => cases hs

theorem run_quarantine_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {h : Handle} {shp : Nat}
    (he : (readX dom dR ua run).event k = some (.quarantine c h shp)) :
    ∃ via, run[k]? = some (.quarantine c via shp) ∧ toHandle via = h := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | quarantine c' via shp' => injection hs with h1 h2 h3; subst h1 h3; exact ⟨via, rfl, h2.symm⟩
  | _ => cases hs

theorem run_revoke_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {h : Handle} {shp : Nat}
    (he : (readX dom dR ua run).event k = some (.revoke c h shp)) :
    ∃ via, run[k]? = some (.revoke c via shp) ∧ toHandle via = h := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | revoke c' via shp' => injection hs with h1 h2 h3; subst h1 h3; exact ⟨via, rfl, h2.symm⟩
  | _ => cases hs

/-- The cell component of `NoLeak` at a step of `c` (an end or a domain switch) whose leak and race
facts are given: every cell whose handle `c` owes there has ended before, in happens-before. -/
theorem noLeak_cell {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i : Nat} {c : Ctx} {e : Ev} {r : Step} (dur : Bool)
    (he : (readX dom dR ua run).event i = some e) (hctx : e.ctx = c) (hof : e.ofHw = false)
    (hri : run[i]? = some r)
    (hnend : ((State.empty dom dR).after (run.take i)).ended c = false)
    (hleak1 : ∀ cap, Owes (State.empty dom dR) run i c cap → ∀ cell,
      ((State.empty dom dR).after (run.take i)).cells cap.loc = some cell → cap.gen = cell.gen →
        ((State.empty dom dR).after (run.take i)).started
          (((State.empty dom dR).after (run.take i)).creator cap.loc cap.gen) = true →
        (dur = true → dR ≠ some (cap.loc, cell.size)) → cell.state ≠ .live)
    (hrace : ∀ f cap e, Owes (State.empty dom dR) run i c cap →
      (run[f]?).bind Step.capEnded = some e → e.loc = cap.loc → e.gen = cap.gen → f < i →
        StepHb run f i) :
    ∀ h, (readX dom dR ua run).Owes c h i →
      (∀ n c' size o lb k pu du ly shp, ((readX dom dR ua run).event n =
        some (.alloc c' h.base size h.gen o lb k pu du ly shp) ∨
        ∃ content, (readX dom dR ua run).event n =
          some (.allocFresh c' h.base size h.gen o lb k pu du ly shp content)) →
        (readX dom dR ua run).StartedAt c' i) →
      (dur = true → ¬ (readX dom dR ua run).DurableCell h) →
      ∃ f, (readX dom dR ua run).Ends f h.base h.gen ∧ Hb (readX dom dR ua run) f i := by
  intro h ho hprog hndur
  have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
  have hh := ho.holds
  have hcap := owes_read hR ho hil
    (fun k e' h2 hek hck hfk => Hb.po ⟨h2, _, _, hek, he, hck.trans hctx.symm, hfk, hof⟩) (Or.inl hnend)
  obtain ⟨a, size, o, lb, kd, p, hcr0, hai⟩ := created_of_holds hR hh
  obtain ⟨c', du, ly, shp', kd', ex, shp₂, hcr, hea, hra, hgen⟩ :
      ∃ c' du ly shp' kd' ex shp₂, (readX dom dR ua run).Created a h.base size h.gen o lb kd p ∧
        ((readX dom dR ua run).event a = some (.alloc c' h.base size h.gen o lb kd p du ly shp') ∨
          ∃ content, (readX dom dR ua run).event a = some (.allocFresh c' h.base size h.gen o lb kd p du ly shp' content)) ∧
        (run[a]? = some (.alloc c' h.base size lb kd' p du ly ex shp₂) ∨
          ∃ content, run[a]? = some (.allocFresh c' h.base size lb kd' p du ly ex shp₂ content)) ∧
        h.gen = (((State.empty dom dR).after (run.take a)).cells h.base).elim 0 (fun cell => cell.gen + 1) := by
    rcases hcr0 with ⟨c', du, ly, shp', hea⟩ | ⟨c', du, ly, shp', cv', hea⟩
    · obtain ⟨kd', ex, shp₂, hra, hgen, _⟩ := run_alloc_of hea
      exact ⟨c', du, ly, shp', kd', ex, shp₂, Or.inl ⟨c', du, ly, shp', hea⟩, Or.inl hea, Or.inl hra, hgen⟩
    · obtain ⟨kd', ex, shp₂, content₂, hra, hgen, _⟩ := run_allocFresh_of hea
      exact ⟨c', du, ly, shp', kd', ex, shp₂, Or.inr ⟨c', du, ly, shp', cv', hea⟩, Or.inr ⟨cv', hea⟩, Or.inr ⟨content₂, hra⟩, hgen⟩
  have hloc : (ofHandle h).loc = h.base := rfl
  have hgn : (ofHandle h).gen = h.gen := rfl
  rcases alloc_fate hR hra (i - (a + 1)) (by omega) with ⟨cell, hcell, hcg, hlive, hsize⟩ | ⟨f, e, h1, h2, h3, h4, h5, cell, h6, h7, h8⟩ |
    ⟨f, h1, h2, h3⟩
  rotate_left 2
  · exfalso
    rw [show a + 1 + (i - (a + 1)) = i by omega] at h2
    have hsome : ∀ n, n < run.length → ((readRun (State.empty dom dR) [] run)[n]?).isSome = true :=
      fun n hn => isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
    obtain ⟨s, hsi, hg, hnl⟩ := hh
    have hsi' := hR.hb _ _ hsi
    rcases h3 with h3 | h3
    · have hfB := (crash_reading (dR := dR) (dom := dom)).mp h3
      by_cases hsf : s < f
      · exact hnl f (hb_to_crash hsf (hsome s (by omega)) hfB) (hb_from_crash h2 hfB (hsome i hil))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfB)))))))
      · have hfs : f < s := by
          rcases Nat.lt_or_ge f s with h | h
          · exact h
          · exfalso
            have hfs' : f = s := by omega
            subst hfs'
            rcases hg with ⟨_, _, _, _, _, _, _, shp, hes, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hes, _⟩ | ⟨_, _, _, hes⟩ | ⟨_, _, hes⟩ | ⟨_, _, hes, _, _⟩ | ⟨_, _, _shp, hes, _, _⟩ <;>
              exact absurd (hes.symm.trans hfB) (fun h => by cases h)
        have hcrs : (readX dom dR ua run).CrashBetween a s :=
          ⟨f, Or.inl hfB, hb_to_crash h1 (hsome a (by omega)) hfB, hb_from_crash hfs hfB (hsome s (by omega))⟩
        exact gives_noCrash hR hcr s c h rfl rfl hg hcrs
    · have hfB := (crashWarm_reading (dR := dR) (dom := dom)).mp h3
      by_cases hsf : s < f
      · exact hnl f (hb_to_crashWarm hsf (hsome s (by omega)) hfB) (hb_from_crashWarm h2 hfB (hsome i hil))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfB))))))))
      · have hfs : f < s := by
          rcases Nat.lt_or_ge f s with h | h
          · exact h
          · exfalso
            have hfs' : f = s := by omega
            subst hfs'
            rcases hg with ⟨_, _, _, _, _, _, _, shp, hes, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hes, _⟩ | ⟨_, _, _, hes⟩ | ⟨_, _, hes⟩ | ⟨_, _, hes, _, _⟩ | ⟨_, _, _shp, hes, _, _⟩ <;>
              exact absurd (hes.symm.trans hfB) (fun h => by cases h)
        have hcrs : (readX dom dR ua run).CrashBetween a s :=
          ⟨f, Or.inr hfB, hb_to_crashWarm h1 (hsome a (by omega)) hfB, hb_from_crashWarm hfs hfB (hsome s (by omega))⟩
        exact gives_noCrash hR hcr s c h rfl rfl hg hcrs
  · rw [show a + 1 + (i - (a + 1)) = i by omega] at hcell
    exfalso
    refine hleak1 _ hcap cell (by rw [hloc]; exact hcell) (by rw [hgn, hcg, hgen]) ?_ ?_ hlive
    rotate_left 1
    · intro hd heq
      exact hndur hd ⟨a, size, o, lb, kd, p, by rw [← hsize]; exact heq, ‹(readX dom dR ua run).Created a _ _ _ _ _ _ _›⟩
    have hcr : ((State.empty dom dR).after (run.take i)).creator (ofHandle h).loc (ofHandle h).gen = c' := by
      exact creator_of_creation hR hai (Nat.le_of_lt hil) hea hra hgen
    rw [hcr]
    exact startedAt_read hR (hprog a c' size o lb kd p du ly shp' hea) (Nat.le_of_lt hil)
  · rw [show a + 1 + (i - (a + 1)) = i by omega] at h2
    rw [← hgen] at h5
    have hsh := hrace f _ e hcap h3 (h4.trans hloc.symm) (h5.trans hgn.symm) h2
    refine ⟨f, ?_, stepHb_read hR hsh⟩
    have hfl : f < run.length := by omega
    have hget : run[f]? = some run[f] := List.getElem?_eq_getElem hfl
    rw [hget] at h3
    revert hget h3
    generalize run[f] = st
    intro h3 hget
    cases st with
    | free c'' via d shp =>
      have h3' : via = e := Option.some.inj (h3 : some via = some e)
      subst h3'
      exact Or.inl ⟨c'', toHandle via, d, shp, ev_of_run hget, h4, h5,
        not_revokedBefore dom run hR.guar.memorySafe (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic)
          (by omega) h6 (h7.trans h5) h8⟩
    | quarantine c'' via shp =>
      have h3' : via = e := Option.some.inj (h3 : some via = some e)
      subst h3'
      exact Or.inr (Or.inl ⟨c'', toHandle via, shp, ev_of_run hget, h4, h5⟩)
    | revoke c'' via shp =>
      have h3' : via = e := Option.some.inj (h3 : some via = some e)
      subst h3'
      exact Or.inr (Or.inr ⟨c'', toHandle via, shp, ev_of_run hget, h4, h5⟩)
    | _ => exact absurd (h3 : none = some e) (by intro h; cases h)


/-- The ordering component of `NoLeak` at a step of `c`: every earlier end of a cell whose handle `c`
    owes there happens-before the step, as A's `RaceFree` orders it, for every creator. -/
theorem noLeak_cell_order {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i : Nat} {c : Ctx} {e : Ev} {r : Step}
    (he : (readX dom dR ua run).event i = some e) (hctx : e.ctx = c) (hof : e.ofHw = false)
    (hri : run[i]? = some r)
    (hnend : ((State.empty dom dR).after (run.take i)).ended c = false)
    (hrace : ∀ f cap e, Owes (State.empty dom dR) run i c cap →
      (run[f]?).bind Step.capEnded = some e → e.loc = cap.loc → e.gen = cap.gen → f < i →
        StepHb run f i) :
    ∀ h, (readX dom dR ua run).Owes c h i →
      ∀ f, (readX dom dR ua run).Ends f h.base h.gen → f < i → Hb (readX dom dR ua run) f i := by
  intro h ho f hf hfi
  have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
  have hcap := owes_read hR ho hil
    (fun k e' h2 hek hck hfk => Hb.po ⟨h2, _, _, hek, he, hck.trans hctx.symm, hfk, hof⟩) (Or.inl hnend)
  have hloc : (ofHandle h).loc = h.base := rfl
  have hgn : (ofHandle h).gen = h.gen := rfl
  rcases hf with ⟨c', h', d, shp, hev, hb, hg, _⟩ | ⟨c', h', shp, hev, hb, hg⟩ |
    ⟨c', h', shp, hev, hb, hg⟩
  · obtain ⟨via, hr, hvia⟩ := run_free_of hev
    exact stepHb_read hR (hrace f _ via hcap (by simp only [hr, Option.bind_some, Step.capEnded])
      ((congrArg Handle.base hvia).trans (hb.trans hloc.symm))
      ((congrArg Handle.gen hvia).trans (hg.trans hgn.symm)) hfi)
  · obtain ⟨via, hr, hvia⟩ := run_quarantine_of hev
    exact stepHb_read hR (hrace f _ via hcap (by simp only [hr, Option.bind_some, Step.capEnded])
      ((congrArg Handle.base hvia).trans (hb.trans hloc.symm))
      ((congrArg Handle.gen hvia).trans (hg.trans hgn.symm)) hfi)
  · obtain ⟨via, hr, hvia⟩ := run_revoke_of hev
    exact stepHb_read hR (hrace f _ via hcap (by simp only [hr, Option.bind_some, Step.capEnded])
      ((congrArg Handle.base hvia).trans (hb.trans hloc.symm))
      ((congrArg Handle.gen hvia).trans (hg.trans hgn.symm)) hfi)


end Gabbro.Core.AB
