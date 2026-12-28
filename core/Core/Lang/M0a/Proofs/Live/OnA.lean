module

public import Core.Lang.M0a.Model
public import Core.Lang.M0a.Proofs.A.Guarantees
public import Core.Lang.M0a.Proofs.Live.Crew.Ends
public import Core.Trusted.Goal.Legs2

/-
  Progress on machine A: from every state of a run of an accepted text, crashes included, with its starts and its
  locks, the program executes only finitely many instructions more before a crash, it can execute the next one until it
  has ended, and its end is a synchronising step.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {u0 : CSys}

/-- An accepted text in the terms of the goal. -/
theorem model_text (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)
    {t : String} {h : Hw} (hp : M.accepts t) (hr : M.rowsHold t h) :
    ∃ p : Prog, p.Ok ∧ p.text = t ∧ Selected p.text h ∧ M.code t = elaborateText t ∧ durableOfText t = none := by
  rw [ha] at hp
  obtain ⟨p, hok, rfl⟩ := accepts_program hp
  replace hp := hok
  refine ⟨p, hp, rfl, (selected he hr), ?_, hp.headed.durable⟩
  rw [CodeModel.code, hp.headed.devices, (he _).1]
  rfl

section goal

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)

include ha he

theorem starts_init {t : String} {h : Hw} (hp : M.accepts t) (hr : M.rowsHold t h) :
    ∃ p : Prog, p.Ok ∧ p.text = t ∧ Selected p.text h ∧ M.code t = elaborateText t ∧ Starts p h (M.init t) := by
  obtain ⟨p, h1, rfl, h2, h3, _⟩ := model_text M ha he hp hr
  refine ⟨p, h1, rfl, h2, h3, ?_⟩
  rw [CodeModel.init, h3]
  exact h1.init h

theorem starts_free {t : String} {h : Hw} (hp : M.accepts t) (hr : M.rowsHold t h) {s : State} {ctl : Ctx → Ctl}
    {ua : Nat → Nat} (hs : AdmissibleStart s) (hm : s.dom = domainsOfText t) (hd : s.durRegion = durableOfText t)
    (hc : AdmissibleCtl (M.code t) ctl) :
    ∃ p : Prog, p.Ok ∧ p.text = t ∧ Selected p.text h ∧ M.code t = elaborateText t ∧ Starts p h ⟨s, ctl, ua, []⟩
        := by
  obtain ⟨p, h1, rfl, h2, h3, _⟩ := model_text M ha he hp hr
  rw [h3] at hc
  exact ⟨p, h1, rfl, h2, h3, h1.free h hs hm hd hc⟩

omit he in
theorem progress_from {p : Prog} {h : Hw} (hp : p.Ok) (hw' : Selected p.text h)
    (hcode : M.code p.text = elaborateText p.text) (hs : Starts p h u0) :
    (∀ state label, IsInfRun (M.code p.text) (M.decl p.text) h u0 state label →
      FairRun (M.code p.text) (M.decl p.text) h state label → M.Progresses p.text state label) ∧
      M.ContinuesFrom p.text h u0 := by
  have hG := hp.rig hw'
  have h0 := hs.rig hp hw'
  rw [hcode]
  constructor
  · intro state label hr hf _ hN n c h1 _ _ _
    obtain ⟨N, hN⟩ := hN
    have hsn : ∀ n, ∃ see, p.rig.Alive (elaborateText p.text) (Decl.ofText p.text) h see (state n) := by
      intro n
      induction n with
      | zero => rw [hr.1]; exact ⟨_, h0⟩
      | succ n ih =>
        rcases hr.2 n with h1 | ⟨_, h1⟩
        · obtain ⟨_, h2⟩ := ih
          exact h2.next hG h1
        · rw [h1]
          exact ih
    have go : ∀ k, (state (n + k)).ref.started c = true ∨ ∃ t, n ≤ t ∧ t ≤ n + k ∧ Crash (label t) := by
      intro k
      induction k with
      | zero => exact .inl h1
      | succ k ih =>
        rcases ih with ih | ⟨t, h2, h3, h4⟩
        · by_cases hx : Crash (label (n + k))
          · exact .inr ⟨_, Nat.le_add_right _ _, Nat.le_succ _, hx⟩
          · rcases hr.2 (n + k) with h2 | ⟨_, h2⟩
            · obtain ⟨_, h3⟩ := hsn (n + k)
              obtain ⟨_, _, h3, _⟩ := h3.seg
              obtain ⟨_, _, _, h3, _⟩ := Rig.Runs.after hG ⟨_, h3⟩ h2 hx
              exact .inl (h3 c ih)
            · exact .inl (by rw [← Nat.add_assoc, h2]; exact ih)
        · exact .inr ⟨t, h2, Nat.le_succ_of_le h3, h4⟩
    rcases go N with h2 | ⟨t, h2, h3, h4⟩
    · obtain ⟨m, hm, h3⟩ := Rig.ends hG hr.2 (fun m hm hc => by
        obtain ⟨_, _, _, h3, h4⟩ := hN m hm
        exact hc.elim h3 h4) hsn hf (Nat.le_add_left N n) h2
      exact ⟨m, Nat.le_trans (Nat.le_add_right _ _) hm, .inr (.inl h3)⟩
    · exact ⟨n + N, Nat.le_add_right _ _, .inr (.inr ⟨t, h2, h3, h4⟩)⟩
  · intro es u c hr _ h1 _ _ h2
    rw [CodeModel.step, hcode] at hr ⊢
    obtain ⟨⟨_, hu⟩, _⟩ := h0.run hG hr
    obtain ⟨es', w, sh, v, d, cell, x, rd, t, h3, h4, h5⟩ := hu.goesOn hG h1 h2
    refine .inr ⟨es', w, .endCtx c sh, v, d, cell, x, rd, t, h3, fun hm => ?_, fun hm => ?_, fun _ _ hm => ?_,
      fun _ _ _ _ _ hm => ?_, fun _ _ _ _ _ _ hm => ?_, h5, rfl, trivial⟩ <;>
      (obtain ⟨_, _, _, _, _, _, _, h⟩ := h4 _ hm; cases h)

/-- Progress on every fair run of A from the start of the program. -/
theorem goal_progressA : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ state label,
    IsInfRun (M.code p) (M.decl p) h (M.init p) state label → FairRun (M.code p) (M.decl p) h state label →
    M.Progresses p state label := by
  intro t h hp hr _ state label
  obtain ⟨p, h1, rfl, h2, h3, h4⟩ := starts_init M ha he hp hr
  exact (progress_from M ha h1 h2 h3 h4).1 state label

/-- From every state of a run of A the program can go on. -/
theorem goal_continues : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → M.Continues p h := by
  intro t h hp hr _
  obtain ⟨p, h1, rfl, h2, h3, h4⟩ := starts_init M ha he hp hr
  exact (progress_from M ha h1 h2 h3 h4).2

/-- The same from every start the goal admits. -/
theorem goal_progressAFree : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat), AdmissibleStart s → s.dom = M.initDom p →
    s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
    (∀ state label, IsInfRun (M.code p) (M.decl p) h ⟨s, ctl, ua, []⟩ state label →
      FairRun (M.code p) (M.decl p) h state label → M.Progresses p state label) ∧ M.ContinuesFrom p h
          ⟨s, ctl, ua, []⟩ := by
  intro t h hp hr _ s ctl ua hs hm hd hc
  obtain ⟨p, h1, rfl, h2, h3, h4⟩ := starts_free M ha he hp hr hs hm hd hc (ua := ua)
  exact progress_from M ha h1 h2 h3 h4

end goal

end Gabbro.Core.Lang.M0a
