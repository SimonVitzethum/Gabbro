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
  obtain ⟨n', c', du', shp', _, he'⟩ := cells_created_kind dom run u (Nat.le_of_lt hul) via.loc cell hcell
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
      · exact (reading_freshGen _ run dom n n' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnn hn hn').elim
    exact ⟨cell, hcell, h1, by rw [← hsz]; exact h2⟩

/-- An update B reads is an update of the same step of A. -/
theorem updates_BA {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {u l : Nat} (h : (readX dom dR run).Updates u l) : UpdatesStep (State.empty dom dR) run u l := by
  rcases h with hw' | hz | hf
  · rcases hw' with ⟨hh, e, a, d, he, hw, hl⟩ | ⟨l', w, hh2, e, he, hl', _hew, _hkw, _hloc, _hlt⟩
    · obtain ⟨c, v, E, a', d', hr, hl', _, hk', _⟩ := run_access_of he
      exact ⟨_, hr, Or.inl ⟨by rw [← hk']; exact hw, by rw [← hl']; exact hl⟩⟩
    · exact ⟨_, run_drainDev_of he, Or.inl hl'⟩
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
      refine Or.inl (Or.inr ?_)
      exact ⟨l', w, h, e, ev_of_run hr, rfl, hev, hwr, hloc, hltw,
        fun w' h' e' hw1 hw2 hev' hwr' hloc' => (hmaxE w' h' e' hw1 hw2 hev' hloc' hwr').elim,
        hnodE, hnocrE⟩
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

/-- A step of A sets a word exactly when B reads it as a zeroing or a fault of the word. -/
theorem sets_iff {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    (u l : Nat) : ((readX dom dR run).Zeroes u l ∨ ∃ v, (readX dom dR run).Faults u l v) ↔
      ∃ r, run[u]? = some r ∧ r.setsWord ((State.empty dom dR).after (run.take u)) l := by
  constructor
  · rintro ((⟨c, base, size, gen, o, lb, kd, p, du, ly, shp, he, h1, h2, hnk⟩ | ⟨c, hh, he, hcov⟩) | ⟨v, he⟩)
    · obtain ⟨kd', ex, shp, hr, _, _⟩ := run_alloc_of he
      exact ⟨_, hr, Bool.eq_false_iff.mpr fun ht => hnk ((keepsAt_run hR hr).mpr ht), h1, h2⟩
    · obtain ⟨via, hr, hv⟩ := run_erase_of he
      subst hv
      exact ⟨_, hr, (cover_iff hR hr rfl l).mpr hcov⟩
    · exact ⟨_, run_fault_of he, rfl⟩
  · rintro ⟨r, hr, hs⟩
    cases r with
    | alloc c base size lb kd p du ly ex shp =>
      exact Or.inl (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, shp, ev_of_run hr, hs.2.1, hs.2.2,
        fun hk => absurd ((keepsAt_run hR hr).mp hk) (by rw [hs.1]; exact Bool.false_ne_true)⟩)
    | erase c via => exact Or.inl (Or.inr ⟨c, toHandle via, ev_of_run hr, (cover_iff hR hr rfl l).mp hs⟩)
    | fault l' v =>
      have hl : l' = l := hs
      subst hl
      exact Or.inr ⟨v, ev_of_run hr⟩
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
    ⟨l', w, hh, e, hu, hew, hkw, hloc, hval, hlt, hmax⟩ | ⟨l, hu⟩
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

theorem ctx_of_ofHw {r : Step} (h : r.ofHw = true) : r.ctx = 0 := by
  cases r <;> first | rfl | cases h

/-- In A a step of the hardware other than a crash happens after a step only across a crash between them:
    it is in no program order, and only a crash, or a spawn of context `0` (which confinement forbids),
    synchronises with it. -/
theorem stepHb_to_hw {run : Run} (hsp : ∀ (i : Nat) (c : Ctx) (d : Domain), run[i]? ≠ some (Step.spawn c 0 d))
    {u p : Nat}
    (h : StepHb run u p) : ∀ {r : Step}, run[p]? = some r → r.ofHw = true → r ≠ .crash →
      (∀ l, r ≠ .drainDev l) → ∃ k, u ≤ k ∧ k < p ∧ run[k]? = some .crash := by
  induction h with
  | po _ _ hb _ _ hbf =>
    intro r hr hhw _ _
    rw [hb] at hr
    cases hr
    rw [hbf] at hhw
    cases hhw
  | @sync i j hs =>
    intro r hr hhw hnc hnd
    obtain ⟨hij, hd⟩ := hs
    rcases hd with ⟨c, c', l, rk, hI, hJ, _⟩ | ⟨c, c', d, s, hI, hJ, hs⟩ | ⟨c, c', hI, hJ, _⟩ | ⟨_, hJ⟩ |
      ⟨hI, _⟩ | ⟨c, q, m, hI, hJ, _⟩ | ⟨c, cap, d, shp, b, sz, a, asz, hI, hJ, _⟩ | ⟨c, c', l, hI, hJ⟩ |
      ⟨c1, v1, e1, a1, d1, c2, v2, e2, a2, d2, hI, hJ, _⟩ | ⟨c, c', s, hJ, _⟩ | ⟨c, c', c'', hI, hJ, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hJ, _, _, _⟩ | ⟨_, _, _, _, _, _, hJ, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hJ, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hJ, _, _, _⟩ | ⟨c, v, e, l, hI, hJ, hloc, hlatest, hnodrain, hnoc⟩
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr
      cases hr
      have h0 := ctx_of_ofHw hhw
      rw [hs] at h0
      subst h0
      exact absurd hI (hsp i c d)
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; exact absurd rfl hnc
    · exact ⟨i, Nat.le_refl _, hij, hI⟩
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hr] at hJ
      cases r <;> first | (cases hJ; done) | (cases hhw; done)
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; exact absurd rfl (hnd _)
  | trans h1 _ _ ih2 =>
    intro r hr hhw hnc hnd
    obtain ⟨k, hk1, hk2, hk3⟩ := ih2 hr hhw hnc hnd
    exact ⟨k, Nat.le_trans (Nat.le_of_lt (stepHb_lt h1)) hk1, hk2, hk3⟩

/-- Every image B allows at a crash of the reading is one A's crash images allow. -/
theorem image_BA {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} (hk : (readX dom dR run).event k = some .crash) {img : Nat → Nat} (h : (readX dom dR run).DurableImage k img) :
    DurableImageStep (State.empty dom dR) run k img := by
  have hkS : ((readRun (State.empty dom dR) [] run)[k]?).isSome = true := isSome_of_event hk
  have hkr : (readRun (State.empty dom dR) [] run)[k]? = some .crash := hk
  -- an update A certainly made durable before the crash is one B certainly made durable
  have must : ∀ u l, UpdatesStep (State.empty dom dR) run u l → u < k → MustPersistStep (State.empty dom dR) run u l k →
      (readX dom dR run).MustPersist u l k := by
    intro u l hu huk hm
    obtain ⟨r, hr, _⟩ := id hu
    have huS := isSome_of_run (dR := dR) (dom := dom) hr
    obtain ⟨p, hp, hup, hpk, hnc⟩ := hm
    obtain ⟨rp, hrp, _⟩ := id hp
    rcases (persists_iff hR p l).mpr hp with ⟨c, h, hpe, hcov⟩ | hwb
    · exact ⟨p, c, h, hpe, hcov, stepHb_read hR hup, hb_to_crash hpk (isSome_of_run hrp) hkr, (noCrash_iff hR huS (isSome_of_run hrp)).mpr hnc⟩
    · exfalso
      have hsp : ∀ (i : Nat) (c : Ctx) (d : Domain), run[i]? ≠ some (Step.spawn c 0 d) :=
        fun i c d he => (agree_spawnOnce hR.guar.confinement).1 i c d (ev_of_run (dR := dR) (dom := dom) he)
      obtain ⟨k', hk1, hk2, hk3⟩ := stepHb_to_hw hsp hup (run_writeBack_of hwb) rfl (fun e => by cases e)
        (fun l e => by cases e)
      rcases Nat.eq_or_lt_of_le hk1 with e | e
      · subst e
        obtain ⟨r', hr', hw'⟩ := hu
        rw [hk3] at hr'
        cases hr'
        rcases hw' with h' | h' <;> cases h'
      · exact hnc k' hk3 e hk2
  intro l
  rcases h l with ⟨u, hu, hv, huk, hmay, hneg⟩ | ⟨h0, hneg⟩
  · left
    have huk' := hR.hb _ _ huk
    have hu' := updates_BA hR hu
    obtain ⟨r, hr, _⟩ := id hu'
    have huS := isSome_of_run (dR := dR) (dom := dom) hr
    refine ⟨u, r, hr, hu', value_BA hR hr hv, huk', ?_, fun u' hu'' hs hu'k hm => ?_⟩
    · rcases hmay with hz | hf | ⟨p, hp, hpu, hpk, hnc, hup⟩ | hw | hm5
      · exact Or.inl ((sets_iff hR u l).mp (Or.inl hz))
      · exact Or.inl ((sets_iff hR u l).mp (Or.inr hf))
      · obtain ⟨rp, hrp, _⟩ := (persists_iff hR p l).mp hp
        exact Or.inr (Or.inl ⟨p, (persists_iff hR p l).mp hp, fun hs => hpu (stepHb_read hR hs), hR.hb _ _ hpk,
          (noCrash_iff hR huS (isSome_of_run hrp)).mp hnc, hup⟩)
      · obtain ⟨hw1, hnck⟩ := hw
        rcases hw1 with ⟨hh, e, a, d, he, hw1w, hw2⟩ | ⟨l', w, hh2, e, he, hl', _hew, _hkw, _hloc, _hlt⟩
        · obtain ⟨c, v, E, a', d', hrr, hl', _, hk', _⟩ := run_access_of he
          rw [hr] at hrr
          cases hrr
          exact Or.inr (Or.inr (Or.inl ⟨_, hr, ⟨by rw [← hk']; exact hw1w, by rw [← hl']; exact hw2⟩,
            (noCrash_iff hR huS hkS).mp hnck⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨_, run_drainDev_of he, hl',
            (noCrash_iff hR huS hkS).mp hnck⟩))
      · obtain ⟨p, hp, hpu, hpk, hnc⟩ := hm5
        obtain ⟨rp, hrp, _⟩ := (persists_iff hR p l).mp hp
        exact Or.inr (Or.inl ⟨p, (persists_iff hR p l).mp hp,
          fun hs => by have h1 := hR.hb _ _ (stepHb_read hR hs); have h2 := hR.hb _ _ hpu; omega, hR.hb _ _ hpk,
          (noCrash_iff hR huS (isSome_of_run hrp)).mp hnc, hR.hb _ _ hpu⟩)
    · obtain ⟨r', hr', _⟩ := id hu''
      exact hneg u' (updates_AB hR hu'') (stepHb_read hR hs) (hb_to_crash hu'k (isSome_of_run hr') hkr)
        (must u' l hu'' hu'k hm)
  · right
    have hd0 : (readX dom dR run).seedVal l = (State.empty dom dR).durable l := by
      cases dR with
      | none => rfl
      | some bn =>
        obtain ⟨b, n⟩ := bn
        show (if b ≤ l ∧ l < b + n then (0 : Nat) else 0) = 0
        split <;> rfl
    refine Or.inl ⟨hd0 ▸ h0, fun u hu huk hm => ?_⟩
    obtain ⟨r, hr, _⟩ := id hu
    exact hneg u (updates_AB hR hu) (hb_to_crash huk (isSome_of_run hr) hkr) (must u l hu huk hm)

/-- The reading of a run of A keeps every recovery invariant A's crash images keep. -/
theorem agree_crashConsistent {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) : CrashConsistent (readX dom dR run) decl.recover := by
  intro k hk img himg
  exact hR.guar.crashImages k ((crash_reading (dR := dR) (dom := dom)).mpr hk) img (image_BA hR hk himg)

theorem run_access_cap_of {dom : Ctx → Domain} {run : Run} {k : Nat} {h : Handle} {e : Event} {a : Option Nat}
    {d : Nat} (he : (readX dom dR run).event k = some (.access h e a d)) :
    ∃ c v E a' d', run[k]? = some (.access c v E a' d') ∧ toHandle v = h := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | access c v E a' d' =>
    injection hs with hh _ _ _
    exact ⟨c, v, E, a', d', rfl, hh.symm⟩
  | _ => cases hs

theorem readsMem_read {s : State} {evs : List Ev} {r : Step} {l : Loc} :
    (readStep s evs r).ReadsMem l ↔ r.ReadsMem l := by
  cases r with
  | crypto c key nonce p al d => cases nonce <;> exact Iff.rfl
  | _ => exact Iff.rfl

theorem writesMem_read {s : State} {evs : List Ev} {r : Step} {l : Loc} :
    (readStep s evs r).WritesMem l ↔ r.WritesMem l := by
  cases r <;> exact Iff.rfl

/-- The reading of a run of A orders every access with every erasure of its cell, and every word a comparison, a
    nonce or a wrap touches with every access or such step that writes it. -/
theorem agree_erasesOrdered {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    ErasesOrdered (readX dom dR run) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h e a d c h' hi hj hb hg
    obtain ⟨c1, v, E, a', d', hri, hv⟩ := run_access_cap_of hi
    obtain ⟨via, hrj, hvia⟩ := run_erase_of hj
    refine Classical.byContradiction fun hno => hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c1, v, E, a', d', c, via, hri, hrj, ?_, ?_, fun hs => hno (Or.inl (stepHb_read hR hs)),
        fun hs => hno (Or.inr (stepHb_read hR hs))⟩))))
    · rw [← hvia, ← hv] at hb
      exact hb
    · rw [← hvia, ← hv] at hg
      exact hg
  · intro i j e l h2 e2 a2 d2 hi htouch hj hloc hcond
    obtain ⟨hki, hsi⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
    subst hsi
    obtain ⟨c2, v2, E2, a2', d2', hrj, hl2, _, hk2, _⟩ := run_access_of hj
    have htouch' : run[i].ReadsMem l ∨ run[i].WritesMem l := by
      rcases htouch with ht | ht
      · exact Or.inl (readsMem_read.mp ht)
      · exact Or.inr (writesMem_read.mp ht)
    have hcond' : E2.kind.writes = true ∨ run[i].WritesMem l := by
      rcases hcond with hw | hw
      · left
        rw [← hk2]
        exact hw
      · exact Or.inr (writesMem_read.mp hw)
    exact Classical.byContradiction fun hno => hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨run[i], l, c2, v2, E2, a2', d2', List.getElem?_eq_getElem hki, htouch', hrj, hl2 ▸ hloc, hcond',
        fun hs => hno (Or.inl (stepHb_read hR hs)), fun hs => hno (Or.inr (stepHb_read hR hs))⟩)))))
  · intro i j e e' l hi hj hw ht hne
    obtain ⟨hki, hsi⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
    obtain ⟨hkj, hsj⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
    subst hsi hsj
    have ht' : run[j].ReadsMem l ∨ run[j].WritesMem l := by
      rcases ht with ht | ht
      · exact Or.inl (readsMem_read.mp ht)
      · exact Or.inr (writesMem_read.mp ht)
    exact Classical.byContradiction fun hno => hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨run[i], run[j], l, List.getElem?_eq_getElem hki, List.getElem?_eq_getElem hkj,
        writesMem_read.mp hw, ht', hne, fun hs => hno (Or.inl (stepHb_read hR hs)),
        fun hs => hno (Or.inr (stepHb_read hR hs))⟩))))))
  · intro i j e l c h hi htouch hj hl
    obtain ⟨hki, hsi⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
    subst hsi
    obtain ⟨via, hrj, hvia⟩ := run_erase_of hj
    have htouch' : run[i].ReadsMem l ∨ run[i].WritesMem l := by
      rcases htouch with ht | ht
      · exact Or.inl (readsMem_read.mp ht)
      · exact Or.inr (writesMem_read.mp ht)
    obtain ⟨a, size, o, lb, kd, pu, hcr, h1, h2⟩ := hl
    have hbase : via.loc = h.base := congrArg Handle.base hvia
    have hgen : via.gen = h.gen := congrArg Handle.gen hvia
    have hcov : (readX dom dR run).Covers (toHandle via) l := by
      refine ⟨a, size, o, lb, kd, pu, ?_, ?_, ?_⟩
      · rw [show (toHandle via).base = h.base from hbase, show (toHandle via).gen = h.gen from hgen]; exact hcr
      · rw [show (toHandle via).base = h.base from hbase]; exact h1
      · rw [show (toHandle via).base = h.base from hbase]; exact h2
    obtain ⟨cell, hcell, hr1, hr2⟩ := (cover_iff hR hrj rfl l).mpr hcov
    exact Classical.byContradiction fun hno => hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨run[i], l, c, via, List.getElem?_eq_getElem hki, htouch', hrj, hr1,
        by rw [hcell]; exact hr2,
        fun hs => hno (Or.inl (stepHb_read hR hs)), fun hs => hno (Or.inr (stepHb_read hR hs))⟩)))))))))
  · intro i j h e c h' hi hj hb hg
    obtain ⟨c1, v1, E1, hri, hh1, hl1, hc1, hk1, ho1⟩ := run_devWrite_of hi
    obtain ⟨via, hrj, hvia⟩ := run_erase_of hj
    exact Classical.byContradiction fun hno => hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, v1, E1, c, via, hri, hrj,
        (congrArg Handle.base hvia).trans (hb.trans (congrArg Handle.base hh1).symm),
        (congrArg Handle.gen hvia).trans (hg.trans (congrArg Handle.gen hh1).symm),
        fun hs => hno (Or.inl (stepHb_read hR hs)), fun hs => hno (Or.inr (stepHb_read hR hs))⟩))))))))))))
  · intro i j l w h' e' c h hi hj hnew hl
    obtain ⟨hev', hw'w, hloc', hwlt, hlatest, hnodrain, hnocrash⟩ := hnew
    have hri : run[i]? = some (.drainDev l) := run_drain_of hi
    obtain ⟨via, hrj, hvia⟩ := run_erase_of hj
    obtain ⟨c2, v2, E2, hrw, hh2, hl2, hc2, hk2, ho2⟩ := run_devWrite_of hev'
    have hlatest' : ∀ k, w < k → k < i → ∀ c v e, run[k]? = some (.devWrite c v e) → e.loc ≠ l := by
      intro k hk1 hk2 c v e hk3
      have hklen : k < run.length := (List.getElem?_eq_some_iff.mp hk3).1
      have hms := allSteps_at hR.guar.memorySafe (List.getElem?_eq_some_iff.mp hk3).1
      rw [show run[k] = .devWrite c v e from
        Option.some.inj ((List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp hk3).1).symm.trans hk3)] at hms
      exact hlatest k (toHandle v) e hk1 hk2 (ev_of_run hk3) (by rw [hms.1]; rfl)
    have hpend : ((State.empty dom dR).after (run.take i)).devPending.find?
        (fun p => p.2.2.loc = l) = some (c2, v2, E2) :=
      devPending_find_of_devWrite hrw (hl2.symm.trans hloc') hwlt
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hri).1)
        (fun k hk1 hk2 => ⟨fun hk3 => hnodrain k hk1 hk2 (ev_of_run hk3),
          fun hk3 => hnocrash k hk1 hk2 (ev_of_run hk3)⟩) hlatest'
    obtain ⟨a, size, o, lb, kd, pu, hcr, h1, h2⟩ := hl
    have hbase : via.loc = h.base := congrArg Handle.base hvia
    have hgen : via.gen = h.gen := congrArg Handle.gen hvia
    have hcov : (readX dom dR run).Covers (toHandle via) l := by
      refine ⟨a, size, o, lb, kd, pu, ?_, ?_, ?_⟩
      · rw [show (toHandle via).base = h.base from hbase, show (toHandle via).gen = h.gen from hgen]; exact hcr
      · rw [show (toHandle via).base = h.base from hbase]; exact h1
      · rw [show (toHandle via).base = h.base from hbase]; exact h2
    obtain ⟨cell, hcell, hr1, hr2⟩ := (cover_iff hR hrj rfl l).mpr hcov
    exact Classical.byContradiction fun hno => hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨l, c2, v2, E2, c, via, hri, hrj, hpend,
        hl2.symm.trans hloc', by rw [hbase]; exact h1,
        by rw [hcell]; exact hr2,
        fun hs => hno (Or.inl (stepHb_read hR hs)), fun hs => hno (Or.inr (stepHb_read hR hs))⟩)))))))))))))

end Gabbro.Core.AB
