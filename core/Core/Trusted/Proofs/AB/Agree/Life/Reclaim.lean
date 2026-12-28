module

public import Core.Trusted.Proofs.AB.Agree.Life.LifeB

/-
  Memory given back after a revoke: a free of a revoked cell in a guaranteed run of A is one `Reclaims` of B, once and
  after the revoke, and an end of a cell in the reading is an end of a live cell in A.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- A revoked cell was revoked by a step of the run. -/
theorem revoked_from (s₀ : State) (run : Run) (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ n, n ≤ run.length → ∀ p ∈ (s₀.after (run.take n)).revoked, p ∈ s₀.revoked ∨
      ∃ r c cap shp, r < n ∧ run[r]? = some (.revoke c cap shp) ∧ p = (cap.loc, cap.gen) := by
  intro n
  induction n with
  | zero => exact fun _ p hp => Or.inl hp
  | succ n ih =>
    intro hn p hp
    have hnl : n < run.length := hn
    rw [after_succ _ run hnl] at hp
    have old : p ∈ (s₀.after (run.take n)).revoked → p ∈ s₀.revoked ∨
        ∃ r c cap shp, r < n + 1 ∧ run[r]? = some (.revoke c cap shp) ∧ p = (cap.loc, cap.gen) := fun h =>
      (ih (Nat.le_of_lt hnl) p h).imp id fun ⟨r, c, cap, shp, hr, h1, h2⟩ => ⟨r, c, cap, shp, Nat.lt_succ_of_lt hr, h1, h2⟩
    cases hr : run[n] with
    | restore snap => exact absurd (hr ▸ List.getElem_mem hnl) (hres snap)
    | revoke c via shp =>
      rw [hr] at hp
      rcases List.mem_cons.mp hp with hp | hp
      · exact Or.inr ⟨n, c, via, shp, Nat.lt_succ_self n, by rw [List.getElem?_eq_getElem hnl, hr], hp⟩
      · exact old hp
    | _ => rw [hr] at hp; first | exact old hp | cases hp

/-- The cell `(base, g)` is freed, and no later cell at `base` has its generation. -/
def Gone (base g : Nat) (s : State) : Prop :=
  ∃ cell, s.cells base = some cell ∧ g ≤ cell.gen ∧ (cell.gen = g → cell.state = .freed)

/-- A memory-safe step frees no cell a second time. -/
theorem apply_gone {base g : Nat} (s : State) (r : Step) (hr : ∀ snap : Snap, r ≠ .restore snap)
    (hms : memorySafeAt s r) (h : Gone base g s) : Gone base g (Step.apply s r) := by
  obtain ⟨cell, hc, hg, hl⟩ := h
  cases ht : touchesCells r with
  | false => exact ⟨cell, by rw [apply_cells_other s r ht]; exact hc, hg, hl⟩
  | true =>
    cases r with
    | alloc c b size label kind purpose dur layout exec shp =>
      unfold Gone
      rw [apply_alloc_cells]
      split
      · next hb =>
        subst hb
        rw [hc]
        exact ⟨_, rfl, Nat.le_succ_of_le hg, fun he => absurd (show cell.gen + 1 = g from he) (by omega)⟩
      · exact ⟨cell, hc, hg, hl⟩
    | allocFresh c b size label kind purpose dur layout exec shp content =>
      unfold Gone
      rw [apply_allocFresh_cells]
      split
      · next hb =>
        subst hb
        rw [hc]
        exact ⟨_, rfl, Nat.le_succ_of_le hg, fun he => absurd (show cell.gen + 1 = g from he) (by omega)⟩
      · exact ⟨cell, hc, hg, hl⟩
    | free c via dur shp =>
      unfold Gone
      rw [apply_free_cells]
      split
      · next hb => subst hb; rw [hc]; exact ⟨_, rfl, hg, fun _ => rfl⟩
      · exact ⟨cell, hc, hg, hl⟩
    | quarantine c via =>
      unfold Gone
      rw [apply_quarantine_cells]
      split
      · next hb =>
        subst hb
        obtain ⟨_, cell', hc', hlive, _⟩ := hms
        rw [hc] at hc'
        cases hc'
        rw [hc]
        exact ⟨_, rfl, hg, fun he => by rw [hl he] at hlive; cases hlive⟩
      · exact ⟨cell, hc, hg, hl⟩
    | revoke c via =>
      unfold Gone
      rw [apply_revoke_cells]
      split
      · next hb =>
        subst hb
        obtain ⟨_, cell', hc', hlive, _⟩ := hms
        rw [hc] at hc'
        cases hc'
        rw [hc]
        exact ⟨_, rfl, hg, fun he => by rw [hl he] at hlive; cases hlive⟩
      · exact ⟨cell, hc, hg, hl⟩
    | crash =>
      unfold Gone
      rw [apply_crash_cells, hc]
      exact ⟨_, rfl, hg, fun _ => rfl⟩
    | crashWarm =>
      unfold Gone
      rw [apply_crashWarm_cells, hc]
      exact ⟨_, rfl, hg, fun _ => rfl⟩
    | restore snap => exact absurd rfl (hr snap)
    | _ => cases ht

theorem gone_stays (s₀ : State) (run : Run) (hms : MemorySafe s₀ run) (hres : ∀ snap : Snap, .restore snap ∉ run)
    {base g a : Nat} (h0 : Gone base g (s₀.after (run.take a))) :
    ∀ n, a ≤ n → n ≤ run.length → Gone base g (s₀.after (run.take n)) := by
  intro n han
  induction n, han using Nat.le_induction with
  | base => exact fun _ => h0
  | succ n han ih =>
    intro hn
    rw [after_succ _ run hn]
    exact apply_gone _ _ (fun snap heq => hres snap (heq ▸ List.getElem_mem hn)) (allSteps_at hms hn)
      (ih (Nat.le_of_lt hn))

/-- After the free of a cell of a memory-safe run the cell is gone. -/
theorem gone_of_free (s₀ : State) (run : Run) (hms : MemorySafe s₀ run) {f : Nat} {c : Ctx} {via : Cap} {d shp : Nat}
    (hr : run[f]? = some (.free c via d shp)) : Gone via.loc via.gen (s₀.after (run.take (f + 1))) := by
  obtain ⟨hf, hr⟩ := List.getElem?_eq_some_iff.mp hr
  have hsafe := allSteps_at hms hf
  rw [after_succ _ run hf]
  rw [hr] at hsafe ⊢
  obtain ⟨cell, hc, hg⟩ : ∃ cell, (s₀.after (run.take f)).cells via.loc = some cell ∧ via.gen = cell.gen := by
    rcases hsafe with ⟨⟨_, cell, hc, _, hg⟩, _⟩ | ⟨_, _, cell, hc, _, hg⟩ <;> exact ⟨cell, hc, hg⟩
  exact ⟨{ cell with state := .freed }, by rw [apply_free_cells, if_pos rfl, hc]; rfl, Nat.le_of_eq hg, fun _ => rfl⟩

/-- A free in a memory-safe run finds its cell not gone. -/
theorem not_gone_of_free {s : State} {c : Ctx} {via : Cap} {d shp : Nat} (hs : memorySafeAt s (.free c via d shp)) :
    ¬ Gone via.loc via.gen s := by
  rintro ⟨cell, hc, _, hfr⟩
  rcases hs with ⟨⟨_, cell', hc', hl, hg⟩, _⟩ | ⟨_, _, cell', hc', hl, hg⟩ <;>
    (rw [hc] at hc'; cases hc'; rw [hfr hg.symm] at hl; cases hl)

/-- An end of a cell in the reading of a guaranteed run is no return of a revoked one: the step uses the live cell. -/
theorem end_used {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {f base g : Nat} (h : (readX dom dR ua run).Ends f base g) :
    ∃ r cap, run[f]? = some r ∧ r.capUsed = some cap ∧ cap.loc = base ∧ cap.gen = g ∧
      ¬ Reclaiming ((State.empty dom dR).after (run.take f)) r := by
  obtain ⟨hfl, c, via, hb, hg, hr⟩ := ends_step h
  refine ⟨run[f], via, List.getElem?_eq_getElem hfl, ?_, hb, hg, fun hrec => ?_⟩
  · rcases hr with ⟨d, _shp, hr⟩ | ⟨_shp, hr⟩ | ⟨_shp, hr⟩ <;> rw [hr] <;> rfl
  · rcases hr with ⟨d, shp, hr⟩ | ⟨_shp, hr⟩ | ⟨_shp, hr⟩ <;> rw [hr] at hrec
    · have hef := ev_of_run (ua := ua) (dR := dR) (dom := dom) ((List.getElem?_eq_getElem hfl).trans (congrArg some hr))
      rcases h with ⟨c', h', d', shp', he, _, _, hnr⟩ | ⟨c', h', shp', he, _, _⟩ | ⟨c', h', shp', he, _, _⟩
      · rcases revoked_from _ run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) f (Nat.le_of_lt hfl) _
          hrec.2.1 with h0 | ⟨r, c1, cap, shp1, hrf, hr1, hp⟩
        · cases h0
        · exact hnr ⟨r, c1, toHandle cap, shp1, hrf, ev_of_run hr1, (congrArg Prod.fst hp).symm.trans hb,
            (congrArg Prod.snd hp).symm.trans hg⟩
      · rw [hef] at he; cases he
      · rw [hef] at he; cases he
    · exact hrec
    · exact hrec

/-- A free of B's reading is a free of A of the same cell. -/
theorem free_of_frees {dom : Ctx → Domain} {run : Run} {f base g : Nat} (hf : (readX dom dR ua run).Frees f base g) :
    ∃ c via d shp, run[f]? = some (.free c via d shp) ∧ via.loc = base ∧ via.gen = g := by
  obtain ⟨c', h', d', shp', he, hb, hg⟩ := hf
  obtain ⟨hfl, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[f]? = _)
  rw [List.getElem?_eq_getElem hfl]
  cases hq : run[f] with
  | free c1 via1 d1 shp1 => rw [hq] at hstep; cases hstep; exact ⟨_, via1, _, _, rfl, hb, hg⟩
  | _ => rw [hq] at hstep; simp only [readStep] at hstep; cases hstep

/-- The revoke behind a cell that is revoked and not gone at step `i`: before `i` in happens-before where the race
    freedom orders the two, in the same start. -/
theorem revoke_before {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i : Nat} {via : Cap} (hil : i < run.length)
    (hgone : ¬ Gone via.loc via.gen ((State.empty dom dR).after (run.take i)))
    (hrev : (via.loc, via.gen) ∈ ((State.empty dom dR).after (run.take i)).revoked)
    (hord : ∀ r c cap shp, r < i → run[r]? = some (.revoke c cap shp) → cap.loc = via.loc → cap.gen = via.gen →
      StepHb run r i) :
    ∃ r c h' shp, (readX dom dR ua run).event r = some (.revoke c h' shp) ∧ h'.base = via.loc ∧ h'.gen = via.gen ∧
      Hb (readX dom dR ua run) r i ∧ ¬ (readX dom dR ua run).CrashBetween r i := by
  have hms := hR.guar.memorySafe
  have hres := not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic
  rcases revoked_from _ run hres i (Nat.le_of_lt hil) _ hrev with h0 | ⟨r, c1, cap, shp1, hri, hr1, hp⟩
  · cases h0
  have hl : cap.loc = via.loc := (congrArg Prod.fst hp).symm
  have hg : cap.gen = via.gen := (congrArg Prod.snd hp).symm
  refine ⟨r, c1, toHandle cap, shp1, ev_of_run hr1, hl, hg, stepHb_read hR (hord r c1 cap shp1 hri hr1 hl hg), ?_⟩
  rintro ⟨k, hk, h1, h2⟩
  have hrk := hR.hb r k h1
  have hki := hR.hb k i h2
  have hkl : k < run.length := Nat.lt_trans hki hil
  have hrl : r < run.length := Nat.lt_trans hrk hkl
  have hsr := allSteps_at hms hrl
  rw [(List.getElem?_eq_some_iff.mp hr1).2] at hsr
  obtain ⟨_, cell, hc, _, hgc⟩ := hsr
  have hd0 : Dead cap.loc cap.gen ((State.empty dom dR).after (run.take (r + 1))) := by
    rw [after_succ _ run hrl, (List.getElem?_eq_some_iff.mp hr1).2]
    exact ⟨{ cell with state := .quarantined }, by rw [apply_revoke_cells, if_pos rfl, hc]; rfl,
      Nat.le_of_eq hgc, fun _ h => by cases h⟩
  have hd := dead_stays _ run hd0 hres (k - (r + 1)) (by omega)
  rw [show r + 1 + (k - (r + 1)) = k by omega] at hd
  obtain ⟨cell', hc', hge, _⟩ := hd
  have hgk : Gone cap.loc cap.gen ((State.empty dom dR).after (run.take (k + 1))) := by
    rw [after_succ _ run hkl]
    rcases hk with hk | hk
    · have hk' := (crash_reading (dR := dR) (dom := dom)).mpr hk
      rw [(List.getElem?_eq_some_iff.mp hk').2]
      exact ⟨{ cell' with state := .freed }, by rw [apply_crash_cells, hc']; rfl, hge, fun _ => rfl⟩
    · have hk' := (crashWarm_reading (dR := dR) (dom := dom)).mpr hk
      rw [(List.getElem?_eq_some_iff.mp hk').2]
      exact ⟨{ cell' with state := .freed }, by rw [apply_crashWarm_cells, hc']; rfl, hge, fun _ => rfl⟩
  have hgi := gone_stays _ run hms hres hgk i hki (Nat.le_of_lt hil)
  rw [hl, hg] at hgi
  exact hgone hgi

/-- A free of a revoked cell in a guaranteed run of A gives its memory back in B: once, after the revoke, in the same
    start. -/
theorem reclaims_of_free {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i : Nat} {c : Ctx} {via : Cap} {d shp : Nat} (hr : run[i]? = some (.free c via d shp))
    (hrec : Reclaims ((State.empty dom dR).after (run.take i)) via) :
    (readX dom dR ua run).Reclaims i (toHandle via) := by
  have hms := hR.guar.memorySafe
  have hres := not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic
  have hil : i < run.length := (List.getElem?_eq_some_iff.mp hr).1
  have hsafe := allSteps_at hms hil
  rw [(List.getElem?_eq_some_iff.mp hr).2] at hsafe
  refine ⟨hrec.1, ⟨c, toHandle via, d, _, ev_of_run hr, rfl, rfl⟩, fun f hf => ?_, ?_⟩
  · obtain ⟨c', via', d', shp'', hrf, hl', hg'⟩ := free_of_frees hf
    replace hl' : via'.loc = via.loc := hl'
    replace hg' : via'.gen = via.gen := hg'
    have hfl := (List.getElem?_eq_some_iff.mp hrf).1
    have hgone := gone_of_free _ run hms hrf
    rw [hl', hg'] at hgone
    rcases Nat.lt_trichotomy f i with hlt | heq | hgt
    · exact (not_gone_of_free hsafe (gone_stays _ run hms hres hgone i hlt (Nat.le_of_lt hil))).elim
    · exact heq
    · have hs' := allSteps_at hms hfl
      rw [(List.getElem?_eq_some_iff.mp hrf).2] at hs'
      have hg2 := gone_stays _ run hms hres (gone_of_free _ run hms hr) f hgt (Nat.le_of_lt hfl)
      rw [← hl', ← hg'] at hg2
      exact (not_gone_of_free hs' hg2).elim
  · exact revoke_before hR hil (not_gone_of_free hsafe) hrec.2.1 fun r c1 cap shp1 hri hr1 hl hg => by
      by_cases hhb : StepHb run r i
      · exact hhb
      · exact (hR.guar.raceFree.1 r i (Or.inr (Or.inl ⟨cap, via, by rw [hr1]; rfl, by rw [hr]; rfl, hl, hg, hri,
          hhb⟩))).elim

/-- An erasure of a revoked cell in a guaranteed run of A wipes a revoked cell of B: after the revoke, before the free,
    in the same start. -/
theorem revoked_of_erase {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i : Nat} {c : Ctx} {via : Cap} (hr : run[i]? = some (.erase c via))
    (hrec : Reclaims ((State.empty dom dR).after (run.take i)) via) :
    (readX dom dR ua run).Revoked i (toHandle via) := by
  have hms := hR.guar.memorySafe
  have hres := not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic
  have hil : i < run.length := (List.getElem?_eq_some_iff.mp hr).1
  have hng : ¬ Gone via.loc via.gen ((State.empty dom dR).after (run.take i)) := by
    rintro ⟨cell, hc, _, hfr⟩
    obtain ⟨_, _, cell', hc', hl, hg⟩ := hrec
    rw [hc] at hc'
    cases hc'
    rw [hfr hg.symm] at hl
    cases hl
  refine ⟨hrec.1, fun f hf => ?_, revoke_before hR hil hng hrec.2.1 fun r c1 cap shp1 hri hr1 hl hg => ?_⟩
  · obtain ⟨c', via', d', shp', hrf, hl', hg'⟩ := free_of_frees hf
    have hgone := gone_of_free _ run hms hrf
    rw [hl', hg'] at hgone
    rcases Nat.lt_trichotomy f i with hlt | rfl | hgt
    · exact (hng (gone_stays _ run hms hres hgone i hlt (Nat.le_of_lt hil))).elim
    · rw [hr] at hrf; cases hrf
    · exact hgt
  · by_cases hhb : StepHb run r i
    · exact hhb
    · exact (hR.guar.raceFree.1 r i (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c1, cap, shp1, c, via, hr1, hr, hl, hg, hri,
          hhb⟩))))))))))))))))).elim

end Gabbro.Core.AB
