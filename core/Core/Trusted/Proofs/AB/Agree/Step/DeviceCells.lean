module

public import Core.Trusted.Proofs.AB.Agree.Step.StepHbA

/-
  Device memory of a run of A is device memory of its reading: the cell an access goes through was last created as
  device memory exactly where the handle names a cell the reading created so (`deviceAt_iff`). So the order A gives
  through device memory is in the reading (`deviceSync_read`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
  {i a c : Nat} {v : Cap} {kd : Kind}

/-- A step that creates a cell states its size, too. -/
theorem allocExtent_of_kind {st : Step} {b : Loc} (h : st.allocKind = some (b, kd)) :
    ∃ sz, st.allocExtent = some (b, sz) := by
  cases st <;> first | (cases h; exact ⟨_, rfl⟩) | cases h

/-- A step that states the size of a new cell states its kind. -/
theorem allocKind_of_extent {st : Step} {b : Loc} {sz : Nat} (h : st.allocExtent = some (b, sz)) :
    ∃ kd, st.allocKind = some (b, kd) := by
  cases st <;> first | (cases h; exact ⟨_, rfl⟩) | cases h

/-- The last creation at the base of a handle in use reads as the creation of the cell the handle names. -/
theorem created_read (hR : RunOk decl hw dom dR run) (hil : i < run.length)
    (hu : Usable ((State.empty dom dR).after (run.take i)) c v) (hai : a < i)
    (ha : (run[a]?).bind Step.allocKind = some (v.loc, kd))
    (hno : ∀ k, a < k → k < i → ∀ kd', (run[k]?).bind Step.allocKind ≠ some (v.loc, kd')) :
    ∃ c' size owner label purpose d ly shp, ∃ ex,
      (readX dom dR ua run).event a =
        some (.alloc c' v.loc size v.gen owner label (toCellKind kd ex) purpose d ly shp) ∨
      ∃ content, (readX dom dR ua run).event a =
        some (.allocFresh c' v.loc size v.gen owner label (toCellKind kd ex) purpose d ly shp content) := by
  obtain ⟨-, cell, hcell, -, hgen⟩ := hu
  cases hra : run[a]? with
  | none => rw [hra] at ha; cases ha
  | some ra =>
    rw [hra] at ha
    obtain ⟨sz, hsz⟩ := allocExtent_of_kind ha
    have hno' : ∀ k, a < k → k < a + 1 + (i - (a + 1)) → ∀ sz, (run[k]?).bind Step.allocExtent ≠ some (v.loc, sz) := by
      intro k h1 h2 sz h
      rw [show a + 1 + (i - (a + 1)) = i by omega] at h2
      cases hk : run[k]? with
      | none => rw [hk] at h; cases h
      | some st =>
        rw [hk] at h
        obtain ⟨kd', h3⟩ := allocKind_of_extent h
        exact hno k h1 h2 kd' (by rw [hk]; exact h3)
    have hg := gen_last_alloc (dR := dR) (dom := dom) (by rw [hra]; exact hsz)
      (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (i - (a + 1)) (by omega) hno'
    rw [show a + 1 + (i - (a + 1)) = i by omega, hcell] at hg
    have hcg := hgen.trans (Option.some.inj hg)
    cases ra with
    | alloc c' b size label kind purpose d ly ex shp =>
      cases ha
      exact ⟨_, _, _, _, _, _, _, _, ex, .inl (by rw [hcg]; exact ev_of_run hra)⟩
    | allocFresh c' b size label kind purpose d ly ex shp content =>
      cases ha
      exact ⟨_, _, _, _, _, _, _, _, ex, .inr ⟨_, by rw [hcg]; exact ev_of_run hra⟩⟩
    | _ => cases ha

/-- Of the creations at a base before `i` there is a last one. -/
theorem last_created {b : Loc} (h : (run[a]?).bind Step.allocKind = some (b, kd)) : ∀ i, a < i →
    ∃ a' kd', a' < i ∧ (run[a']?).bind Step.allocKind = some (b, kd') ∧
      ∀ k, a' < k → k < i → ∀ kd'', (run[k]?).bind Step.allocKind ≠ some (b, kd'')
  | 0, hi => absurd hi (Nat.not_lt_zero _)
  | i + 1, hi => by
    by_cases hc : ∃ kd', (run[i]?).bind Step.allocKind = some (b, kd')
    · obtain ⟨kd', hc⟩ := hc
      exact ⟨i, kd', Nat.lt_succ_self i, hc, fun k h1 h2 => absurd h1 (Nat.not_lt.mpr (Nat.le_of_lt_succ h2))⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
      · obtain ⟨a', kd', h2, h3, h4⟩ := last_created h i h1
        refine ⟨a', kd', Nat.lt_succ_of_lt h2, h3, fun k h5 h6 kd'' h7 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h6 with h8 | rfl
        · exact h4 k h5 h8 kd'' h7
        · exact hc ⟨kd'', h7⟩
      · exact absurd ⟨kd, h⟩ hc

/-- The cell a handle in use names is device memory in the reading exactly where it is in the run. -/
theorem deviceAt_iff (hR : RunOk decl hw dom dR run) (hil : i < run.length)
    (hu : Usable ((State.empty dom dR).after (run.take i)) c v) :
    DeviceAt (readX dom dR ua run).event i (toHandle v) ↔ DeviceCell run i v.loc := by
  constructor
  · rintro ⟨a, c', size, owner, label, purpose, d, ly, shp, hai, ha⟩
    obtain ⟨st, h1, h2⟩ : ∃ st, run[a]? = some st ∧ st.allocKind = some (v.loc, .device) := by
      have hal : a < run.length := Nat.lt_trans hai hil
      refine ⟨run[a], List.getElem?_eq_getElem hal, ?_⟩
      have h3 := ev_of_run (dR := dR) (ua := ua) (dom := dom) (List.getElem?_eq_getElem hal)
      cases hr : run[a] with
      | alloc c₁ b₁ sz₁ lb₁ k₁ p₁ d₁ ly₁ ex₁ shp₁ =>
        rw [hr] at h3
        rcases ha with ha | ⟨_, ha⟩
        · obtain ⟨-, hb, -, -, -, -, hk, -⟩ := Ev.alloc.inj (Option.some.inj (h3.symm.trans ha))
          cases hb
          cases k₁ <;> cases ex₁ <;> first | rfl | cases hk
        · cases h3.symm.trans ha
      | allocFresh c₁ b₁ sz₁ lb₁ k₁ p₁ d₁ ly₁ ex₁ shp₁ ct₁ =>
        rw [hr] at h3
        rcases ha with ha | ⟨_, ha⟩
        · cases h3.symm.trans ha
        · obtain ⟨-, hb, -, -, -, -, hk, -⟩ := Ev.allocFresh.inj (Option.some.inj (h3.symm.trans ha))
          cases hb
          cases k₁ <;> cases ex₁ <;> first | rfl | cases hk
      | _ =>
        rw [hr] at h3
        rcases ha with ha | ⟨_, ha⟩ <;> cases h3.symm.trans ha
    have h3 : (run[a]?).bind Step.allocKind = some (v.loc, .device) := by rw [h1]; exact h2
    obtain ⟨a', kd', h4, h5, h6⟩ := last_created h3 i hai
    obtain ⟨_, _, _, _, _, _, _, _, ex, h7⟩ := created_read (ua := ua) hR hil hu h4 h5 h6
    have h8 : a = a' := Classical.byContradiction fun hne => by
      have F := reading_freshGen (dR := dR) (ua := ua) (State.empty dom dR) run dom
        (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a a'
      have z : Loc → Nat := fun _ => 0
      rcases ha with ha | ⟨ct, ha⟩ <;> rcases h7 with h7 | ⟨ct', h7⟩
      · exact F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z z hne (.inl ha) (.inl h7)
      · exact F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z ct' hne (.inl ha) (.inr h7)
      · exact F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ct z hne (.inr ha) (.inl h7)
      · exact F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ct ct' hne (.inr ha) (.inr h7)
    subst h8
    exact ⟨a, h4, h3, h6⟩
  · rintro ⟨a, hai, ha, hno⟩
    obtain ⟨_, _, _, _, _, _, _, _, ex, h⟩ := created_read (ua := ua) hR hil hu hai ha hno
    have hk : toCellKind .device ex = .device := by cases ex <;> rfl
    rw [hk] at h
    exact ⟨a, _, _, _, _, _, _, _, _, hai, h⟩

/-- A read that no step hides a write from reads from it in the reading. -/
theorem sees_read (hR : RunOk decl hw dom dR run) {j : Nat} {c1 c2 : Ctx} {v1 v2 : Cap} {e1 e2 : Event}
    {a1 a2 : Option Msg} {d1 d2 : Nat} (hij : i < j) (hI : run[i]? = some (.access c1 v1 e1 a1 d1))
    (hJ : run[j]? = some (.access c2 v2 e2 a2 d2)) (hw' : e1.kind.writes = true) (hk : e2.kind ≠ .write)
    (hloc : e1.loc = e2.loc) (hpart : e1.part = e2.part)
    (hblk : ∀ k, i < k → k < j → ∀ st, run[k]? = some st → st.blocksRead e2.loc e2.part = false) :
    (if e2.kind = .write then none else visibleUpdate ((State.empty dom dR).after (run.take j)).durRegion
      (readRun (State.empty dom dR) [] (run.take j)) e2.loc e2.part) = some i := by
  have hjl : j < run.length := (List.getElem?_eq_some_iff.mp hJ).1
  have hok : e1.part.Ok := by
    obtain ⟨hil, h⟩ := List.getElem?_eq_some_iff.mp hI
    have hm := allSteps_at hR.guar.memorySafe hil
    rw [h] at hm
    obtain ⟨-, -, _, -, -, -, -, -, -, -, -, hp⟩ := hm
    exact hp
  rw [if_neg hk, ← hloc]
  rw [← hloc] at hblk
  exact visible_read (dR := dR) (dom := dom) hij (Nat.le_of_lt hjl) hI hw' (by rw [← hpart]; exact hok.meets_self) hblk

/-- A handle an access of the run goes through is in use. -/
theorem access_usable (hR : RunOk decl hw dom dR run) {e : Event} {au : Option Msg} {d : Nat}
    (h : run[i]? = some (.access c v e au d)) :
    i < run.length ∧ Usable ((State.empty dom dR).after (run.take i)) c v := by
  obtain ⟨hil, h1⟩ := List.getElem?_eq_some_iff.mp h
  have hm := allSteps_at hR.guar.memorySafe hil
  rw [h1] at hm
  exact ⟨hil, hm.1⟩

/-- The order A gives through device memory is in the reading. -/
theorem deviceSync_read (hR : RunOk decl hw dom dR run) {j : Nat} (h : deviceSync run i j) :
    (readX dom dR ua run).ThroughDevice i j := by
  obtain ⟨w, r, c1, v1, e1, a1, d1, c2, v2, e2, a2, d2, hW, hr, hwr, hcell, hw', hk, -, hloc, hpart, hblk, hahead,
    hbehind⟩ := h
  obtain ⟨hwl, hu⟩ := access_usable hR hW
  have fenced : ∀ {a b : Nat} {st st' : Step}, a < b → run[a]? = some st → run[b]? = some st' → st.ctx = st'.ctx →
      st.ofHw = false → st'.ofHw = false → (readX dom dR ua run).po a b := fun h1 h2 h3 h4 h5 h6 =>
    ⟨h1, _, _, ev_of_run (ua := ua) h2, ev_of_run (ua := ua) h3, (ctx_of_run hR h2).trans (h4.trans (ctx_of_run hR
        h3).symm),
      readStep_ofHw.trans h5, readStep_ofHw.trans h6⟩
  have hc1 : e1.ctx = c1 := ctx_of_run hR hW
  have hc2 : e2.ctx = c2 := ctx_of_run hR hr
  refine ⟨w, r, _, _, _, _, _, _, _, _, ev_of_run hW, ev_of_run hr, hw', sees_read hR hwr hW hr hw' hk hloc hpart hblk,
    hloc, hpart, hwr, (deviceAt_iff hR hwl hu).mpr hcell, ?_, ?_⟩
  · rcases hahead with h | h
    · exact .inl h
    refine .inr ⟨fenced h.1 h.2 hW rfl rfl rfl, ?_⟩
    show _ = some (Ev.fence e1.ctx .beforeDevice)
    rw [hc1]
    exact ev_of_run h.2
  · rcases hbehind with h | h
    · exact .inl h
    refine .inr ⟨fenced h.1 hr h.2 rfl rfl rfl, ?_⟩
    show _ = some (Ev.fence e2.ctx .afterDevice)
    rw [hc2]
    exact ev_of_run h.2

end Gabbro.Core.AB
