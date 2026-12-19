module

public import Core.Trusted.Proofs.AB.NoLeakParts

/- The cell component of `NoLeak` for the reading, split out of `AB/NoLeakParts` for size. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- The cell component of `NoLeak` at a step of `c` (an end or a domain switch) whose leak and race
facts are given: every cell whose handle `c` holds there has ended before, in happens-before. -/
theorem noLeak_cell {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i : Nat} {c : Ctx} {e : Ev} {r : Step}
    (he : (readX dom dR run).event i = some e) (hctx : e.ctx = c) (hof : e.ofHw = false)
    (hri : run[i]? = some r)
    (hnend : ((State.empty dom dR).after (run.take i)).ended c = false)
    (hleak1 : ∀ cap ∈ ((State.empty dom dR).after (run.take i)).held c, ∀ cell,
      ((State.empty dom dR).after (run.take i)).cells cap.loc = some cell → cap.gen = cell.gen →
        ((State.empty dom dR).after (run.take i)).started
          (((State.empty dom dR).after (run.take i)).creator cap.loc cap.gen) = true →
        cell.state ≠ .live)
    (hrace : ∀ f cap e, cap ∈ ((State.empty dom dR).after (run.take i)).held c →
      (run[f]?).bind Step.capEnded = some e → e.loc = cap.loc → e.gen = cap.gen → f < i →
        StepHb run f i) :
    ∀ h, (readX dom dR run).Holds c h i →
      (∀ n c' size o lb k pu du ly shp, ((readX dom dR run).event n =
        some (.alloc c' h.base size h.gen o lb k pu du ly shp) ∨
        ∃ content, (readX dom dR run).event n =
        some (.allocFresh c' h.base size h.gen o lb k pu du ly shp content)) →
        some (.alloc c' h.base size h.gen o lb k pu du ly shp) →
        c' = 0 ∨ ∃ s c₀ d, (readX dom dR run).event s = some (.spawn c₀ c' d) ∧ s < i ∧
          ∀ k, s < k → k < i → (readX dom dR run).event k ≠ some .crash) →
      ∃ f, (readX dom dR run).Ends f h.base h.gen ∧ Hb (readX dom dR run) f i := by
  intro h hh hprog
  have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
  obtain ⟨cap, hcap, hch⟩ := holds_to_held hR he hctx hof hh hnend
  obtain ⟨a, size, o, lb, kd, p, hcr, hai⟩ := created_of_holds hR hh
  rcases hcr with ⟨c', du, ly, shp', hea⟩ | ⟨c', du, ly, shp', cv', hea⟩
  · obtain ⟨kd', ex, shp₂, hra, hgen, _⟩ := run_alloc_of hea
    have hloc : cap.loc = h.base := congrArg Handle.base hch
    have hgn : cap.gen = h.gen := congrArg Handle.gen hch
    rcases alloc_fate hR (Or.inl hra) (i - (a + 1)) (by omega) with ⟨cell, hcell, hcg, hlive⟩ | ⟨f, e, h1, h2, h3, h4, h5⟩ |
      ⟨f, h1, h2, h3⟩
    rotate_left 2
    · exfalso
      rw [show a + 1 + (i - (a + 1)) = i by omega] at h2
      have hfB := (crash_reading (dR := dR) (dom := dom)).mp h3
      have hsome : ∀ n, n < run.length → ((readRun (State.empty dom dR) [] run)[n]?).isSome = true :=
        fun n hn => isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
      obtain ⟨s, hsi, hg, hnl⟩ := hh
      have hsi' := hR.hb _ _ hsi
      by_cases hsf : s < f
      · exact hnl f (hb_to_crash hsf (hsome s (by omega)) hfB) (hb_from_crash h2 hfB (hsome i hil))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfB)))))))
      · have hfs : f < s := by
          rcases Nat.lt_or_ge f s with h | h
          · exact h
          · exfalso
            have hfs' : f = s := by omega
            subst hfs'
            rcases hg with ⟨_, _, _, _, _, _, _, shp, hes, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hes, _⟩ | ⟨_, _, _, hes⟩ |
            ⟨_, _, hes⟩ | ⟨_, hes, _⟩ | ⟨_, _, hes, _⟩ <;>
              exact absurd (hes.symm.trans hfB) (fun h => by cases h)
        have hcrs : (readX dom dR run).CrashBetween a s :=
          ⟨f, hfB, hb_to_crash h1 (hsome a (by omega)) hfB, hb_from_crash hfs hfB (hsome s (by omega))⟩
        exact gives_noCrash hR (Or.inl ⟨c', du, ly, shp', hea⟩) s c h rfl rfl hg hcrs
    · exfalso
      rw [show a + 1 + (i - (a + 1)) = i by omega] at hcell
      refine hleak1 cap hcap cell (by rw [hloc]; exact hcell) (by rw [hgn, hcg, hgen]) ?_ hlive
      have hcr : ((State.empty dom dR).after (run.take i)).creator cap.loc cap.gen = c' := by
        rw [hloc, hgn, hgen]
        rcases creator_until (s₀ := State.empty dom dR) (Or.inl hra) (i - (a + 1)) (by omega) with hc' |
          ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, h1, h2, h3, h4⟩ |
          ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, content₂, h1, h2, h3, h4⟩
        · rw [show a + 1 + (i - (a + 1)) = i by omega] at hc'
          exact hc'
        · exfalso
          have hek : (readX dom dR run).event k = some (.alloc c₂ h.base s₂
              ((((State.empty dom dR).after (run.take k)).cells h.base).elim 0 (fun cell => cell.gen + 1)) _ _ _ _ _ _ shp₂) :=
            reading_at_step (s₀ := State.empty dom dR) h3
          rw [h4] at hek
          rw [hgen] at hea
          exact reading_freshGen _ run dom a k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            fun _ => 0 (fun _ => 0) (by omega) (Or.inl hea) (Or.inl hek)
        · exfalso
          have hek : (readX dom dR run).event k = some (.allocFresh c₂ h.base s₂
              ((((State.empty dom dR).after (run.take k)).cells h.base).elim 0 (fun cell => cell.gen + 1)) _ _ _ _ _ _ shp₂ content₂) :=
            reading_at_step (s₀ := State.empty dom dR) h3
          rw [h4] at hek
          rw [hgen] at hea
          exact reading_freshGen _ run dom a k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            fun _ => 0 content₂ (by omega) (Or.inl hea) (Or.inr hek)
      rcases hprog a c' size o lb kd p du ly shp' (Or.inl hea) with h0 | ⟨s, c₀, d, hs, hsi, hnc⟩
      · rw [h0]
        exact started_zero dom run i (by omega)
      · obtain ⟨hsl, hsr⟩ := reading_at (hs : (readRun (State.empty dom dR) [] run)[s]? = _)
        have hrs : run[s] = .spawn c₀ c' d := by
          revert hsr
          generalize run[s] = st
          intro hsr
          cases st <;> cases hsr
          rfl
        have hst : ((State.empty dom dR).after (run.take (s + 1))).started c' = true := by
          rw [after_succ _ run hsl, hrs]
          exact apply_spawn_started _ _ _ _
        rcases started_until hst i (by omega) (by omega) with h' | ⟨k, h1, h2, h3⟩
        · exact h'
        · exact absurd ((crash_reading (dR := dR) (dom := dom)).mp h3) (hnc k (by omega) h2)
    · rw [show a + 1 + (i - (a + 1)) = i by omega] at h2
      rw [← hgen] at h5
      have hsh := hrace f cap e hcap h3 (h4.trans hloc.symm) (h5.trans hgn.symm) h2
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
        exact Or.inl ⟨c'', toHandle via, d, shp, ev_of_run hget, h4, h5⟩
      | quarantine c'' via =>
        have h3' : via = e := Option.some.inj (h3 : some via = some e)
        subst h3'
        exact Or.inr (Or.inl ⟨c'', toHandle via, ev_of_run hget, h4, h5⟩)
      | revoke c'' via =>
        have h3' : via = e := Option.some.inj (h3 : some via = some e)
        subst h3'
        exact Or.inr (Or.inr ⟨c'', toHandle via, ev_of_run hget, h4, h5⟩)
      | _ => exact absurd (h3 : none = some e) (by intro h; cases h)

  /-- The lock component of `NoLeak` at a step of `c` (an end or a domain switch) whose lock and ticket
  facts are given: an acquisition before it is released before it, a wait before it is answered by an
  acquisition before it, unless a crash intervenes. -/
  theorem noLeak_locks {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
      {i : Nat} {c : Ctx} {r : Step} (hri : run[i]? = some r) (hctx : r.ctx = c) (hof : r.ofHw = false)
      (hlock : ∀ l r', ((State.empty dom dR).after (run.take i)).locks l ≠ some (c, r'))
      (htick : ∀ l, ((State.empty dom dR).after (run.take i)).ticket c l = none) :
      ∀ l r', (∀ a, (readX dom dR run).event a = some (.lockAcquire c l r') →
          Hb (readX dom dR run) a i →
          (readX dom dR run).CrashBetween a i ∨ ∃ t, Hb (readX dom dR run) a t ∧
            Hb (readX dom dR run) t i ∧ (readX dom dR run).event t = some (.lockRelease c l)) ∧
        ∀ w, (readX dom dR run).event w = some (.lockWait c l) → Hb (readX dom dR run) w i →
          (readX dom dR run).CrashBetween w i ∨ ∃ a r'', (readX dom dR run).event a =
            some (.lockAcquire c l r'') ∧ Hb (readX dom dR run) w a ∧ Hb (readX dom dR run) a i := by
    intro l r'
    have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
    have hss : ∀ {k : Nat} {s : Step}, run[k]? = some s →
        ((readRun (State.empty dom dR) [] run)[k]?).isSome = true :=
      fun {k s} h => by rw [reading_at_step h]; exact rfl
    refine ⟨fun a ha hai => ?_, fun w hw hwi => ?_⟩
    · by_cases hcr : (readX dom dR run).CrashBetween a i
      · exact Or.inl hcr
      · right
        by_contra hno
        push_neg at hno
        have hai' : a < i := hR.hb _ _ hai
        have hacq : run[a]? = some (.lockAcquire c l r') := run_acquire_of ha
        have hnc : ∀ t, a < t → t < i → run[t]? ≠ some .crash := by
          intro t ht1 ht2 htc
          apply hcr
          have hkB : (readX dom dR run).event t = some .crash :=
            (crash_reading (dR := dR) (dom := dom)).mp htc
          exact ⟨t, hkB, hb_to_crash ht1 (hss hacq) hkB, hb_from_crash ht2 hkB (hss hri)⟩
        have hnrel : ∀ t, a < t → t < i → run[t]? ≠ some (.lockRelease c l) := by
          intro t ht1 ht2 htr
          have htB : (readX dom dR run).event t = some (.lockRelease c l) := ev_of_run htr
          have hb1 : Hb (readX dom dR run) a t :=
            stepHb_read hR (StepHb.po ht1 hacq htr rfl rfl rfl)
          have hb2 : Hb (readX dom dR run) t i :=
            stepHb_read hR (StepHb.po ht2 htr hri hctx.symm rfl hof)
          exact hno t hb1 hb2 htB
        exact hlock l r' (held_forward hR.guar.lockDiscipline hacq hai' (Nat.le_of_lt hil) hnc hnrel)
    · have hwi' : w < i := hR.hb _ _ hwi
      have hrw : run[w]? = some (.lockWait c l) := by
        obtain ⟨hk, hs⟩ := reading_at (hw : (readRun (State.empty dom dR) [] run)[w]? = _)
        rw [List.getElem?_eq_getElem hk]
        revert hs
        generalize run[w] = st
        intro hs
        cases st <;> cases hs
        rfl
      obtain ⟨k, hk1, hk2, hk3⟩ := ticket_none_between dom run c l i (Nat.le_of_lt hil) (htick l) w hwi' hrw
      rcases hk3 with hcrash | ⟨rk, hacq⟩
      · exact Or.inl ⟨k, (crash_reading (dR := dR) (dom := dom)).mp hcrash,
          hb_to_crash hk1 (hss hrw) ((crash_reading (dR := dR) (dom := dom)).mp hcrash),
          hb_from_crash hk2 ((crash_reading (dR := dR) (dom := dom)).mp hcrash) (hss hri)⟩
      · exact Or.inr ⟨k, rk, ev_of_run hacq, stepHb_read hR (StepHb.po hk1 hrw hacq rfl rfl rfl),
          stepHb_read hR (StepHb.po hk2 hacq hri hctx.symm rfl hof)⟩


  · obtain ⟨kd', ex, shp₂, content₂, hra, hgen, _⟩ := run_allocFresh_of hea
    have hloc : cap.loc = h.base := congrArg Handle.base hch
    have hgn : cap.gen = h.gen := congrArg Handle.gen hch
    rcases alloc_fate hR (Or.inr ⟨content₂, hra⟩) (i - (a + 1)) (by omega) with ⟨cell, hcell, hcg, hlive⟩ | ⟨f, e, h1, h2, h3, h4, h5⟩ |
      ⟨f, h1, h2, h3⟩
    rotate_left 2
    · exfalso
      rw [show a + 1 + (i - (a + 1)) = i by omega] at h2
      have hfB := (crash_reading (dR := dR) (dom := dom)).mp h3
      have hsome : ∀ n, n < run.length → ((readRun (State.empty dom dR) [] run)[n]?).isSome = true :=
        fun n hn => isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
      obtain ⟨s, hsi, hg, hnl⟩ := hh
      have hsi' := hR.hb _ _ hsi
      by_cases hsf : s < f
      · exact hnl f (hb_to_crash hsf (hsome s (by omega)) hfB) (hb_from_crash h2 hfB (hsome i hil))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfB)))))))
      · have hfs : f < s := by
          rcases Nat.lt_or_ge f s with h | h
          · exact h
          · exfalso
            have hfs' : f = s := by omega
            subst hfs'
            rcases hg with ⟨_, _, _, _, _, _, _, shp, hes, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hes, _⟩ | ⟨_, _, _, hes⟩ |
            ⟨_, _, hes⟩ | ⟨_, hes, _⟩ | ⟨_, _, hes, _⟩ <;>
              exact absurd (hes.symm.trans hfB) (fun h => by cases h)
        have hcrs : (readX dom dR run).CrashBetween a s :=
          ⟨f, hfB, hb_to_crash h1 (hsome a (by omega)) hfB, hb_from_crash hfs hfB (hsome s (by omega))⟩
        exact gives_noCrash hR (Or.inr ⟨c', du, ly, shp', cv', hea⟩) s c h rfl rfl hg hcrs
    · exfalso
      rw [show a + 1 + (i - (a + 1)) = i by omega] at hcell
      refine hleak1 cap hcap cell (by rw [hloc]; exact hcell) (by rw [hgn, hcg, hgen]) ?_ hlive
      have hcr : ((State.empty dom dR).after (run.take i)).creator cap.loc cap.gen = c' := by
        rw [hloc, hgn, hgen]
        rcases creator_until (s₀ := State.empty dom dR) (Or.inr ⟨content₂, hra⟩) (i - (a + 1)) (by omega) with hc' |
          ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, h1, h2, h3, h4⟩ |
          ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, content₂, h1, h2, h3, h4⟩
        · rw [show a + 1 + (i - (a + 1)) = i by omega] at hc'
          exact hc'
        · exfalso
          have hek : (readX dom dR run).event k = some (.alloc c₂ h.base s₂
              ((((State.empty dom dR).after (run.take k)).cells h.base).elim 0 (fun cell => cell.gen + 1)) _ _ _ _ _ _ shp₂) :=
            reading_at_step (s₀ := State.empty dom dR) h3
          rw [h4] at hek
          rw [hgen] at hea
          exact reading_freshGen _ run dom a k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            cv' (fun _ => 0) (by omega) (Or.inr hea) (Or.inl hek)
        · exfalso
          have hek : (readX dom dR run).event k = some (.allocFresh c₂ h.base s₂
              ((((State.empty dom dR).after (run.take k)).cells h.base).elim 0 (fun cell => cell.gen + 1)) _ _ _ _ _ _ shp₂ content₂) :=
            reading_at_step (s₀ := State.empty dom dR) h3
          rw [h4] at hek
          rw [hgen] at hea
          exact reading_freshGen _ run dom a k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            cv' content₂ (by omega) (Or.inr hea) (Or.inr hek)
      rcases hprog a c' size o lb kd p du ly shp' (Or.inr ⟨cv', hea⟩) with h0 | ⟨s, c₀, d, hs, hsi, hnc⟩
      · rw [h0]
        exact started_zero dom run i (by omega)
      · obtain ⟨hsl, hsr⟩ := reading_at (hs : (readRun (State.empty dom dR) [] run)[s]? = _)
        have hrs : run[s] = .spawn c₀ c' d := by
          revert hsr
          generalize run[s] = st
          intro hsr
          cases st <;> cases hsr
          rfl
        have hst : ((State.empty dom dR).after (run.take (s + 1))).started c' = true := by
          rw [after_succ _ run hsl, hrs]
          exact apply_spawn_started _ _ _ _
        rcases started_until hst i (by omega) (by omega) with h' | ⟨k, h1, h2, h3⟩
        · exact h'
        · exact absurd ((crash_reading (dR := dR) (dom := dom)).mp h3) (hnc k (by omega) h2)
    · rw [show a + 1 + (i - (a + 1)) = i by omega] at h2
      rw [← hgen] at h5
      have hsh := hrace f cap e hcap h3 (h4.trans hloc.symm) (h5.trans hgn.symm) h2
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
        exact Or.inl ⟨c'', toHandle via, d, shp, ev_of_run hget, h4, h5⟩
      | quarantine c'' via =>
        have h3' : via = e := Option.some.inj (h3 : some via = some e)
        subst h3'
        exact Or.inr (Or.inl ⟨c'', toHandle via, ev_of_run hget, h4, h5⟩)
      | revoke c'' via =>
        have h3' : via = e := Option.some.inj (h3 : some via = some e)
        subst h3'
        exact Or.inr (Or.inr ⟨c'', toHandle via, ev_of_run hget, h4, h5⟩)
      | _ => exact absurd (h3 : none = some e) (by intro h; cases h)

  /-- The lock component of `NoLeak` at a step of `c` (an end or a domain switch) whose lock and ticket
  facts are given: an acquisition before it is released before it, a wait before it is answered by an
  acquisition before it, unless a crash intervenes. -/
  theorem noLeak_locks {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
      {i : Nat} {c : Ctx} {r : Step} (hri : run[i]? = some r) (hctx : r.ctx = c) (hof : r.ofHw = false)
      (hlock : ∀ l r', ((State.empty dom dR).after (run.take i)).locks l ≠ some (c, r'))
      (htick : ∀ l, ((State.empty dom dR).after (run.take i)).ticket c l = none) :
      ∀ l r', (∀ a, (readX dom dR run).event a = some (.lockAcquire c l r') →
          Hb (readX dom dR run) a i →
          (readX dom dR run).CrashBetween a i ∨ ∃ t, Hb (readX dom dR run) a t ∧
            Hb (readX dom dR run) t i ∧ (readX dom dR run).event t = some (.lockRelease c l)) ∧
        ∀ w, (readX dom dR run).event w = some (.lockWait c l) → Hb (readX dom dR run) w i →
          (readX dom dR run).CrashBetween w i ∨ ∃ a r'', (readX dom dR run).event a =
            some (.lockAcquire c l r'') ∧ Hb (readX dom dR run) w a ∧ Hb (readX dom dR run) a i := by
    intro l r'
    have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
    have hss : ∀ {k : Nat} {s : Step}, run[k]? = some s →
        ((readRun (State.empty dom dR) [] run)[k]?).isSome = true :=
      fun {k s} h => by rw [reading_at_step h]; exact rfl
    refine ⟨fun a ha hai => ?_, fun w hw hwi => ?_⟩
    · by_cases hcr : (readX dom dR run).CrashBetween a i
      · exact Or.inl hcr
      · right
        by_contra hno
        push_neg at hno
        have hai' : a < i := hR.hb _ _ hai
        have hacq : run[a]? = some (.lockAcquire c l r') := run_acquire_of ha
        have hnc : ∀ t, a < t → t < i → run[t]? ≠ some .crash := by
          intro t ht1 ht2 htc
          apply hcr
          have hkB : (readX dom dR run).event t = some .crash :=
            (crash_reading (dR := dR) (dom := dom)).mp htc
          exact ⟨t, hkB, hb_to_crash ht1 (hss hacq) hkB, hb_from_crash ht2 hkB (hss hri)⟩
        have hnrel : ∀ t, a < t → t < i → run[t]? ≠ some (.lockRelease c l) := by
          intro t ht1 ht2 htr
          have htB : (readX dom dR run).event t = some (.lockRelease c l) := ev_of_run htr
          have hb1 : Hb (readX dom dR run) a t :=
            stepHb_read hR (StepHb.po ht1 hacq htr rfl rfl rfl)
          have hb2 : Hb (readX dom dR run) t i :=
            stepHb_read hR (StepHb.po ht2 htr hri hctx.symm rfl hof)
          exact hno t hb1 hb2 htB
        exact hlock l r' (held_forward hR.guar.lockDiscipline hacq hai' (Nat.le_of_lt hil) hnc hnrel)
    · have hwi' : w < i := hR.hb _ _ hwi
      have hrw : run[w]? = some (.lockWait c l) := by
        obtain ⟨hk, hs⟩ := reading_at (hw : (readRun (State.empty dom dR) [] run)[w]? = _)
        rw [List.getElem?_eq_getElem hk]
        revert hs
        generalize run[w] = st
        intro hs
        cases st <;> cases hs
        rfl
      obtain ⟨k, hk1, hk2, hk3⟩ := ticket_none_between dom run c l i (Nat.le_of_lt hil) (htick l) w hwi' hrw
      rcases hk3 with hcrash | ⟨rk, hacq⟩
      · exact Or.inl ⟨k, (crash_reading (dR := dR) (dom := dom)).mp hcrash,
          hb_to_crash hk1 (hss hrw) ((crash_reading (dR := dR) (dom := dom)).mp hcrash),
          hb_from_crash hk2 ((crash_reading (dR := dR) (dom := dom)).mp hcrash) (hss hri)⟩
      · exact Or.inr ⟨k, rk, ev_of_run hacq, stepHb_read hR (StepHb.po hk1 hrw hacq rfl rfl rfl),
          stepHb_read hR (StepHb.po hk2 hacq hri hctx.symm rfl hof)⟩


end Gabbro.Core.AB
