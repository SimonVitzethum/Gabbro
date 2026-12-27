module

public import Core.Trusted.Proofs.AB.Agree.Erasure
public import Core.Trusted.Proofs.AB.Run.Read.BypassRead
public import Core.Trusted.Proofs.AB.CrashUpdates
public import Core.Trusted.Proofs.AB.CrashSets

/-
  A and B agree on crash consistency. Every image B allows at a crash is one A's crash images allow: an
  update, a persist and a zeroing of B are the readings of the same steps of A, with the same covered
  words (the reading creates every cell with A's extent); a crash lies between two events of B exactly when
  it lies between them in the run; and A's happens-before is part of B's.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- An undeclared write B reads is the undeclared-write step of A. -/
theorem run_undWrite_of {dom : Ctx → Domain} {run : Run} {k l v : Nat}
    (he : (readX dom dR ua run).event k = some (.undWrite l v)) : run[k]? = some (.undWrite l v) := by
  obtain ⟨hk, hread⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  cases hst : run[k] with
  | undWrite l'' v'' =>
    rw [hst] at hread
    dsimp only [readStep] at hread
    injection hread with h1 h2
    subst h1
    subst h2
    exact List.getElem?_eq_some_iff.mpr ⟨hk, hst⟩
  | _ =>
    rw [hst] at hread
    simp only [readStep, ↓reduceCtorEq] at hread
theorem run_writeBack_of {dom : Ctx → Domain} {run : Run} {k l : Nat}
    (he : (readX dom dR ua run).event k = some (.writeBack l)) : run[k]? = some (.writeBack l) := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st <;> cases hs
  rfl

/-- A persist B reads is a persist of the same step of A, and back. -/
theorem persists_iff {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    (p l : Nat) : (readX dom dR ua run).Persists p l ↔ PersistsStep (State.empty dom dR) run p l := by
  constructor
  · rintro (⟨c, h, he, hcov⟩ | he)
    · obtain ⟨via, hr, hv⟩ := run_persist_of he
      subst hv
      exact ⟨_, hr, (cover_iff hR hr rfl l).mpr hcov⟩
    · exact ⟨_, run_writeBack_of he, rfl⟩
  · rintro ⟨r, hr, hp⟩
    cases r with
    | persist c via => exact Or.inl ⟨c, toHandle via, ev_of_run hr, (cover_iff hR hr rfl l).mp hp⟩
    | writeBack l' =>
      have hl : l' = l := hp
      subst hl
      exact Or.inr (ev_of_run hr)
    | _ => exact hp.elim

theorem isSome_of_run {dom : Ctx → Domain} {run : Run} {k : Nat} {r : Step} (h : run[k]? = some r) :
    ((readRun (State.empty dom dR) [] run)[k]?).isSome = true := by
  rw [show (readRun (State.empty dom dR) [] run)[k]? = _ from ev_of_run (ua := fun _ => 0) (dR := dR) (dom := dom) h]
  rfl

theorem isSome_of_event {dom : Ctx → Domain} {run : Run} {k : Nat} {e : Ev} (h : (readX dom dR ua run).event k = some e) :
    ((readRun (State.empty dom dR) [] run)[k]?).isSome = true := by
  rw [show (readRun (State.empty dom dR) [] run)[k]? = _ from h]
  rfl

/-- No crash lies between two events in B exactly when none lies between them in the run. -/
theorem noCrash_iff {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {a b : Nat} (ha : ((readRun (State.empty dom dR) [] run)[a]?).isSome = true)
    (hb : ((readRun (State.empty dom dR) [] run)[b]?).isSome = true) :
    (readX dom dR ua run).NoCrashBetween a b ↔ NoCrashStep run a b := by
  constructor
  · intro h k hk h1 h2
    rcases hk with hk | hk
    · have hk' := (crash_reading (dR := dR) (dom := dom)).mp hk
      exact h k (Or.inl hk') (hb_to_crash h1 ha hk') (hb_from_crash h2 hk' hb)
    · have hk' := (crashWarm_reading (dR := dR) (dom := dom)).mp hk
      exact h k (Or.inr hk') (hb_to_crashWarm h1 ha hk') (hb_from_crashWarm h2 hk' hb)
  · intro h k hk h1 h2
    rcases hk with hk | hk
    · exact h k (Or.inl ((crash_reading (dR := dR) (dom := dom)).mpr hk)) (hR.hb _ _ h1) (hR.hb _ _ h2)
    · exact h k (Or.inr ((crashWarm_reading (dR := dR) (dom := dom)).mpr hk)) (hR.hb _ _ h1) (hR.hb _ _ h2)

/-- The value B gives an update is the value of the step of A. -/
theorem value_BA {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {u l v : Nat} {r : Step} (hr : run[u]? = some r)
    (h : (readX dom dR ua run).UpdateValue u l v) :
    Step.updateValue ((State.empty dom dR).after (run.take u)) l r v := by
  have he := ev_of_run (ua := ua) (dR := dR) (dom := dom) hr
  rcases h with ⟨hh, e, a, d, hu, hv⟩ | ⟨⟨c, base, size, gen, o, lb, kd, p, du, ly, shp, hu⟩ | ⟨c, hh, hu⟩, hv⟩ |
    ⟨c, base, size, gen, o, lb, kd, p, du, ly, shp, content, hu, hb1, hb2, hcv⟩ | hresets | hfault |
    ⟨l', w, hh, e, hu, hew, hkw, hloc, hval, hlt, hmax⟩ | ⟨hh, e, v', w, hu, hv', _hpend⟩ |
    ⟨l', v', hu, _hv'⟩
  all_goals
    try rw [hu] at he
  all_goals
    first
      | have he' := Option.some.inj he
      | skip
  · cases r with
    | access c v' ev a' d' => injection he' with _ h2; subst h2; exact hv
    | _ => simp only [readStep, ↓reduceCtorEq] at he'
  · cases r with
    | alloc c base size lb kd p du ly ex shp => exact hv
    | _ => simp only [readStep, ↓reduceCtorEq] at he'
  · cases r with
    | erase c via => exact hv
    | _ => simp only [readStep, ↓reduceCtorEq] at he'
  · cases r with
    | allocFresh c base size lb kd p du ly ex shp content =>
      injection he' with _ hb hs _ _ _ _ _ _ _ _ hc
      rw [hb] at hb1
      rw [hb, hs] at hb2
      rw [hc] at hcv
      exact ⟨hb1, hb2, hcv⟩
    | _ => simp only [readStep, ↓reduceCtorEq] at he'
  · obtain ⟨m, hu, hv0⟩ := hresets
    obtain ⟨d', -, -, -, -, -, -, -, -, -, heR, -, -, -, -, -, -⟩ := hu
    have he' : Ev.resetDev d' =
        readStep ((State.empty dom dR).after (run.take u))
          (readRun (State.empty dom dR) [] (run.take u)) r := by
      have h2 := he
      rw [heR] at h2
      exact Option.some.inj h2
    cases r with
    | resetDev d => exact hv0
    | _ => simp only [readStep, ↓reduceCtorEq] at he'
  · obtain ⟨m, hu⟩ := hfault
    rw [hu] at he
    have he' := Option.some.inj he
    cases r with
    | fault l' v' => injection he' with _ h2; exact h2.symm
    | _ => simp only [readStep, ↓reduceCtorEq] at he'
  · cases r with
    | drainDev l'' =>
      injection he' with h2
      subst h2
      have hlenU : u < run.length := (List.getElem?_eq_some_iff.mp hr).1
      have hrr : run[u] = Step.drainDev l' := by
        have h2 := hr
        rw [List.getElem?_eq_getElem hlenU] at h2
        exact Option.some.inj h2
      have hms := allSteps_at hR.guar.memorySafe hlenU
      rw [hrr] at hms
      obtain ⟨c, v0, E, hmem, hlocE, _⟩ := hms
      obtain ⟨p0, hp0⟩ : ∃ p0, ((State.empty dom dR).after (run.take u)).devPending.find?
          (fun p => p.2.2.loc = l') = some p0 := ⟨(c, v0, E), hmem⟩
      have hp0loc : p0.2.2.loc = l' := decide_eq_true_iff.mp (List.find?_some (p := fun p : Ctx × Cap × Event => decide (p.2.2.loc = l')) hp0)
      obtain ⟨w', h', e', hev', -, hwr', hloc', hval', hlt', hmax', hdrain', hcrash', hreset', hnoTo'⟩ :=
        pending_find_reading hR.fit u hlenU.le l' p0.1 p0.2.1 p0.2.2 hp0 hp0loc
      have hweq : w = w' := by
        rcases Nat.lt_trichotomy w w' with hlt2 | heq2 | hgt2
        · rcases hmax.1 w' h' e' hlt2 hlt' hev' hwr' with hlocne | ⟨k, hk1, hk2, hk3⟩
          · exact (hlocne hloc').elim
          · rcases hk3 with hd | hc | ⟨d, hd⟩ | ⟨v, hd⟩
            · exact (hdrain' k hk1 hk2 hd).elim
            · exact (hcrash' k hk1 hk2 hc).elim
            · exact (hreset' k hk1 hk2 d hd).elim
            · rcases (hnoTo' k hk1 hk2 h' e' v) with hne | hnp | hal
              · exact (hne hd.1).elim
              · exact (hnp ⟨rfl, rfl⟩).elim
              · rw [hal] at hd
                exact False.elim ((by decide : ¬((true : Bool) = false)) hd.2)
        · exact heq2
        · rcases hmax' w hh e hgt2 hlt hkw hloc with hlocne | ⟨k, hk1, hk2, hk3⟩
          · exact (hlocne hval).elim
          · rcases hk3 with hd | hc | ⟨d, hd⟩ | ⟨v, hd⟩
            · exact (hmax.2.1 k hk1 hk2 hd).elim
            · exact (hmax.2.2.1 k hk1 hk2 hc).elim
            · exact (hmax.2.2.2.1 k hk1 hk2 d hd).elim
            · have hal : identAlive (readX dom dR ua run).event l' hh e w (k + 1) = true :=
              identAlive_antitone (by omega) (by omega) hmax.2.2.2.2
              rw [hal] at hd
              exact False.elim ((by decide : ¬((true : Bool) = false)) hd.2)
      subst hweq
      rw [hev'] at hkw
      cases hkw
      show (((State.empty dom dR).after (run.take u)).devPending.find?
        (fun p => p.2.2.loc = l')).elim (((State.empty dom dR).after (run.take u)).word l')
        (fun p => p.2.2.value) = v
      rw [hp0]
      exact hval'.symm.trans hew
    | _ => simp only [readStep, ↓reduceCtorEq] at he'
  · cases r with
    | drainDevTo c via ev val =>
      injection he' with _ h2 h3
      subst h3
      exact hv'
    | _ => simp only [readStep, ↓reduceCtorEq] at he'
  · cases r with
    | undWrite l'' v'' =>
      have hlt : u < run.length := (List.getElem?_eq_some_iff.mp hr).1
      have hms := allSteps_at hR.guar.memorySafe hlt
      rw [List.getElem?_eq_getElem hlt] at hr
      rw [Option.some.inj hr] at hms
      exact (hms : False).elim
    | _ => simp only [readStep, ↓reduceCtorEq] at he'

end Gabbro.Core.AB
