module

public import Core.Trusted.Proofs.AB.Agree.Erasure
public import Core.Trusted.Proofs.AB.Run.BypassRead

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

variable {dR : Option (Nat × Nat)}

theorem run_erase_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {h : Handle}
    (he : (readX dom dR run).event k = some (.erase c h)) : ∃ via, run[k]? = some (.erase c via) ∧ toHandle via = h := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | erase c' via => injection hs with h1 h2; subst h1; exact ⟨via, rfl, h2.symm⟩
  | _ => cases hs

theorem run_persist_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {h : Handle}
    (he : (readX dom dR run).event k = some (.persist c h)) : ∃ via, run[k]? = some (.persist c via) ∧ toHandle via = h := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | persist c' via => injection hs with h1 h2; subst h1; exact ⟨via, rfl, h2.symm⟩
  | _ => cases hs

theorem run_fault_of {dom : Ctx → Domain} {run : Run} {k : Nat} {l v : Nat}
    (he : (readX dom dR run).event k = some (.fault l v)) : run[k]? = some (.fault l v) := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st <;> cases hs
  rfl

theorem run_drainDev_of {dom : Ctx → Domain} {run : Run} {k l : Nat}
    (he : (readX dom dR run).event k = some (.drainDev l)) : run[k]? = some (.drainDev l) := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | drainDev l' => injection hs with h1; rw [h1]
  | _ => cases hs

/-- A's cover of a word by the cell of a usable handle is B's. -/
theorem cover_iff {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {u : Nat} {r : Step} {via : Cap} (hr : run[u]? = some r) (hu : r.capUsed = some via) (l : Loc) :
    (∃ cell, ((State.empty dom dR).after (run.take u)).cells via.loc = some cell ∧ via.loc ≤ l ∧ l < via.loc + cell.size) ↔
      (readX dom dR run).Covers (toHandle via) l := by
  have hul : u < run.length := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨_, cell, hcell, _, hgen⟩ := usable_of_use hR hr hu
  obtain ⟨n', c', du', shp', _, he'⟩ := cells_created_kind dom run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) u (Nat.le_of_lt hul) via.loc cell hcell
  have hn' : (readX dom dR run).event n' = some (.alloc c' via.loc cell.size via.gen cell.owner cell.label (toCellKind cell.kind cell.exec)
      cell.purpose du' cell.layout shp') := by
    show (readRun (State.empty dom dR) [] run)[n']? = _
    rw [he', hgen]
  constructor
  · rintro ⟨cell', hc', h1, h2⟩
    rw [hcell] at hc'
    cases hc'
    exact ⟨n', cell.size, cell.owner, cell.label, toCellKind cell.kind cell.exec, cell.purpose, ⟨c', du', cell.layout, shp', hn'⟩, h1, h2⟩
  · rintro ⟨n, size, o, lb, kd, p, ⟨c'', du, ly, shp2, hn⟩, h1, h2⟩
    have hsz : size = cell.size := by
      by_cases hnn : n = n'
      · subst hnn
        rw [hn'] at hn
        exact (Ev.alloc.inj (Option.some.inj hn)).2.2.1.symm
      · exact (reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) n n' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnn hn hn').elim
    exact ⟨cell, hcell, h1, by rw [← hsz]; exact h2⟩

/-- An undeclared write B reads is the undeclared-write step of A. -/
theorem run_undWrite_of {dom : Ctx → Domain} {run : Run} {k l v : Nat}
    (he : (readX dom dR run).event k = some (.undWrite l v)) : run[k]? = some (.undWrite l v) := by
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
    dsimp only [readStep] at hread
    cases hread

/-- An update B reads is an update of the same step of A. -/
theorem updates_BA {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {u l : Nat} (h : (readX dom dR run).Updates u l) : UpdatesStep (State.empty dom dR) run u l := by
  rcases h with hw' | hz | hf
  · rcases hw' with ⟨hh, e, a, d, he, hw, hl⟩ | ⟨l', w, hh2, e, he, hl', _hew, _hkw, _hloc, _hlt⟩ |
      ⟨l', v, he, _hl'⟩
    · obtain ⟨c, v, E, a', d', hr, hl', _, hk', _⟩ := run_access_of he
      exact ⟨_, hr, Or.inl ⟨by rw [← hk']; exact hw, by rw [← hl']; exact hl⟩⟩
    · exact ⟨_, run_drainDev_of he, Or.inl hl'⟩
    · have hr := run_undWrite_of he
      have hlt : u < run.length := (List.getElem?_eq_some_iff.mp hr).1
      have hms := allSteps_at hR.guar.memorySafe hlt
      rw [List.getElem?_eq_getElem hlt] at hr
      rw [Option.some.inj hr] at hms
      exact (hms : False).elim
  · rcases hz with ⟨c, base, size, gen, o, lb, kd, p, du, ly, shp, he, h1, h2, hnk⟩ |
      ⟨c, hh, he, hcov⟩
    · obtain ⟨kd', ex, shp, hr, _, _⟩ := run_alloc_of he
      exact ⟨_, hr, Or.inr ⟨Bool.eq_false_iff.mpr fun ht => hnk ((keepsAt_run hR hr).mpr ht), h1, h2⟩⟩
    · obtain ⟨via, hr, hv⟩ := run_erase_of he
      subst hv
      exact ⟨_, hr, Or.inr ((cover_iff hR hr rfl l).mpr hcov)⟩
  · obtain ⟨v, he⟩ := hf
    exact ⟨_, run_fault_of he, Or.inr rfl⟩

/-- An update of a step of A is an update B reads. -/
theorem updates_AB {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {u l : Nat} (h : UpdatesStep (State.empty dom dR) run u l) : (readX dom dR run).Updates u l := by
  obtain ⟨r, hr, hw | hs⟩ := h
  · cases r with
    | access c v ev a d =>
      obtain ⟨h1, h2⟩ := hw
      unfold Execution.Updates Execution.WritesAt
      refine Or.inl (Or.inl ?_)
      exact ⟨_, _, _, _, ev_of_run hr, h1, h2⟩
    | drainDev l' =>
      have hl' : l' = l := hw
      subst hl'
      have hlt : u < run.length := (List.getElem?_eq_some_iff.mp hr).1
      have hrr : run[u] = Step.drainDev l' := by
        have h2 := hr
        rw [List.getElem?_eq_getElem hlt] at h2
        exact Option.some.inj h2
      have hms := allSteps_at hR.guar.memorySafe hlt
      rw [hrr] at hms
      obtain ⟨c, v0, E, hmem, hlocE, _⟩ := hms
      obtain ⟨p0, hp0⟩ : ∃ p0, ((State.empty dom dR).after (run.take u)).devPending.find?
          (fun p => p.2.2.loc = l') = some p0 := ⟨(c, v0, E), hmem⟩
      have hp0loc : p0.2.2.loc = l' := decide_eq_true_iff.mp (List.find?_some (p := fun p : Ctx × Cap × Event => decide (p.2.2.loc = l')) hp0)
      obtain ⟨w, h, e, hev, -, hwr, hloc, -, hltw, hmaxE, hnodE, hnocrE⟩ :=
        pending_find_reading hR u hlt.le l' p0.1 p0.2.1 p0.2.2 hp0 hp0loc
      unfold Execution.Updates Execution.WritesAt
      refine Or.inl (Or.inr (Or.inl ?_))
      exact ⟨l', w, h, e, ev_of_run hr, rfl, hev, hwr, hloc, hltw,
        fun w' h' e' hw1 hw2 hev' hwr' hloc' => (hmaxE w' h' e' hw1 hw2 hev' hloc' hwr').elim,
        hnodE, hnocrE⟩
    | undWrite l' v =>
      unfold Execution.Updates Execution.WritesAt
      exact Or.inl (Or.inr (Or.inr ⟨l', v, ev_of_run hr, hw⟩))
    | _ => exact hw.elim
  · cases r with
    | alloc c base size lb kd p du ly ex shp =>
      exact Or.inr (Or.inl (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, shp, ev_of_run hr, hs.2.1, hs.2.2,
        fun hk => absurd ((keepsAt_run hR hr).mp hk) (by rw [hs.1]; exact Bool.false_ne_true)⟩))
    | erase c via => exact Or.inr (Or.inl (Or.inr ⟨c, toHandle via, ev_of_run hr, (cover_iff hR hr rfl l).mp hs⟩))
    | fault l' v =>
      have hl : l' = l := hs
      subst hl
      exact Or.inr (Or.inr ⟨v, ev_of_run hr⟩)
    | undWrite l' v =>
      unfold Execution.Updates Execution.WritesAt
      exact Or.inl (Or.inr (Or.inr ⟨l', v, ev_of_run hr, hs⟩))
    | _ => exact hs.elim

theorem run_writeBack_of {dom : Ctx → Domain} {run : Run} {k l : Nat}
    (he : (readX dom dR run).event k = some (.writeBack l)) : run[k]? = some (.writeBack l) := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st <;> cases hs
  rfl

/-- A persist B reads is a persist of the same step of A, and back. -/
theorem persists_iff {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    (p l : Nat) : (readX dom dR run).Persists p l ↔ PersistsStep (State.empty dom dR) run p l := by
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

/-- A step of A sets a word exactly when B reads it as a zeroing, a fault or an undeclared write of the word. -/
theorem sets_iff {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    (u l : Nat) : ((readX dom dR run).Zeroes u l ∨ (∃ v, (readX dom dR run).Faults u l v) ∨
      ∃ l' v, (readX dom dR run).event u = some (.undWrite l' v) ∧ l' = l) ↔
      ∃ r, run[u]? = some r ∧ r.setsWord ((State.empty dom dR).after (run.take u)) l := by
  constructor
  · rintro ((⟨c, base, size, gen, o, lb, kd, p, du, ly, shp, he, h1, h2, hnk⟩ | ⟨c, hh, he, hcov⟩) | ⟨v, he⟩ | ⟨l', v, he, hl'⟩)
    · obtain ⟨kd', ex, shp, hr, _, _⟩ := run_alloc_of he
      exact ⟨_, hr, Bool.eq_false_iff.mpr fun ht => hnk ((keepsAt_run hR hr).mpr ht), h1, h2⟩
    · obtain ⟨via, hr, hv⟩ := run_erase_of he
      subst hv
      exact ⟨_, hr, (cover_iff hR hr rfl l).mpr hcov⟩
    · exact ⟨_, run_fault_of he, rfl⟩
    · exact ⟨_, run_undWrite_of he, hl'⟩
  · rintro ⟨r, hr, hs⟩
    cases r with
    | alloc c base size lb kd p du ly ex shp =>
      exact Or.inl (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, shp, ev_of_run hr, hs.2.1, hs.2.2,
        fun hk => absurd ((keepsAt_run hR hr).mp hk) (by rw [hs.1]; exact Bool.false_ne_true)⟩)
    | erase c via => exact Or.inl (Or.inr ⟨c, toHandle via, ev_of_run hr, (cover_iff hR hr rfl l).mp hs⟩)
    | fault l' v =>
      have hl : l' = l := hs
      subst hl
      exact Or.inr (Or.inl ⟨v, ev_of_run hr⟩)
    | undWrite l' v =>
      exact Or.inr (Or.inr ⟨l', v, ev_of_run hr, hs⟩)
    | _ => exact hs.elim

theorem isSome_of_run {dom : Ctx → Domain} {run : Run} {k : Nat} {r : Step} (h : run[k]? = some r) :
    ((readRun (State.empty dom dR) [] run)[k]?).isSome = true := by
  rw [show (readRun (State.empty dom dR) [] run)[k]? = _ from ev_of_run (dR := dR) (dom := dom) h]
  rfl

theorem isSome_of_event {dom : Ctx → Domain} {run : Run} {k : Nat} {e : Ev} (h : (readX dom dR run).event k = some e) :
    ((readRun (State.empty dom dR) [] run)[k]?).isSome = true := by
  rw [show (readRun (State.empty dom dR) [] run)[k]? = _ from h]
  rfl

/-- No crash lies between two events in B exactly when none lies between them in the run. -/
theorem noCrash_iff {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {a b : Nat} (ha : ((readRun (State.empty dom dR) [] run)[a]?).isSome = true)
    (hb : ((readRun (State.empty dom dR) [] run)[b]?).isSome = true) :
    (readX dom dR run).NoCrashBetween a b ↔ NoCrashStep run a b := by
  constructor
  · intro h k hk h1 h2
    have hk' := (crash_reading (dR := dR) (dom := dom)).mp hk
    exact h k hk' (hb_to_crash h1 ha hk') (hb_from_crash h2 hk' hb)
  · intro h k hk h1 h2
    exact h k (crash_reading.mpr hk) (hR.hb _ _ h1) (hR.hb _ _ h2)

/-- The value B gives an update is the value of the step of A. -/
theorem value_BA {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {u v : Nat} {r : Step} (hr : run[u]? = some r)
    (h : (readX dom dR run).UpdateValue u v) :
    Step.updateValue ((State.empty dom dR).after (run.take u)) r v := by
  have he := ev_of_run (dR := dR) (dom := dom) hr
  rcases h with ⟨hh, e, a, d, hu, hv⟩ | ⟨⟨c, base, size, gen, o, lb, kd, p, du, ly, shp, hu⟩ | ⟨c, hh, hu⟩, hv⟩ |
    ⟨l', w, hh, e, hu, hew, hkw, hloc, hval, hlt, hmax⟩ | ⟨l, hu⟩ | ⟨l', v', hu, _hv'⟩
  all_goals
    rw [hu] at he
    have he' := Option.some.inj he
  · cases r with
    | access c v' ev a' d' => injection he' with _ h2; subst h2; exact hv
    | _ => cases he'
  · cases r with
    | alloc c base size lb kd p du ly ex shp => exact hv
    | _ => cases he'
  · cases r with
    | erase c via => exact hv
    | _ => cases he'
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
      obtain ⟨w', h', e', hev', -, hwr', hloc', hval', hlt', hmax', _, _⟩ :=
        pending_find_reading hR u hlenU.le l' p0.1 p0.2.1 p0.2.2 hp0 hp0loc
      have hweq : w = w' := by
        rcases Nat.lt_trichotomy w w' with hlt2 | heq2 | hgt2
        · exact ((hmax.1 w' h' e' hlt2 hlt' hev' hwr') hloc').elim
        · exact heq2
        · exact (hmax' w hh e hgt2 hlt hkw hval hloc).elim
      subst hweq
      rw [hev'] at hkw
      cases hkw
      show (((State.empty dom dR).after (run.take u)).devPending.find?
        (fun p => p.2.2.loc = l')).elim (((State.empty dom dR).after (run.take u)).word l')
        (fun p => p.2.2.value) = v
      rw [hp0]
      exact hval'.symm.trans hew
    | _ => cases he'
  · cases r with
    | fault l' v' => injection he' with _ h2; exact h2.symm
    | _ => cases he'
  · have hr' := run_undWrite_of hu
    have hlt : u < run.length := (List.getElem?_eq_some_iff.mp hr').1
    have hms := allSteps_at hR.guar.memorySafe hlt
    rw [List.getElem?_eq_getElem hlt] at hr'
    rw [Option.some.inj hr'] at hms
    exact (hms : False).elim

end Gabbro.Core.AB
