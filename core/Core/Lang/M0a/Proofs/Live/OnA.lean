module

public import Core.Lang.M0a.Model
public import Core.Lang.M0a.Proofs.A.Begin
public import Core.Lang.M0a.Proofs.Live.Body
public import Core.Lang.M0a.Proofs.Live.Quits
public import Core.Trusted.Goal.Legs2

/-
  Progress on machine A: from every state of a run of an accepted text, crashes included, the program executes only
  finitely many instructions more before a crash, it can execute the next one until it has ended, and its end is a
  synchronising step.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog} {hw : Hw} {u v u0 : CSys}

/-- Since the last start or crash the state has come about by a run without a crash. -/
def Since (p : Prog) (hw : Hw) (u : CSys) : Prop :=
  ∃ w n tr, Begins (elaborateText p.text) (Decl.ofText p.text) hw w ∧
    Goes (elaborateText p.text) (Decl.ofText p.text) hw n w tr u

theorem Begins.since (h : Begins (elaborateText p.text) (Decl.ofText p.text) hw u) : Since p hw u :=
  ⟨u, 0, [], h, .refl u⟩

section

variable (hp : p.Ok) (hw' : Selected p.text hw)

include hp hw'

theorem Since.world (h : Since p hw u) : World (Decl.ofText p.text) hw.pageWords u.ref := by
  obtain ⟨_, _, _, h1, h2⟩ := h
  rcases hp.stands hw' h1 h2 with ⟨_, h, _⟩ | ⟨_, h, _⟩
  · exact h
  · exact h.1.world

theorem Since.step (h : Since p hw u) {e : Option CEv}
    (hs : CStep (elaborateText p.text) (Decl.ofText p.text) hw u e v) :
    Since p hw v := by
  have hu := h.world hp hw'
  by_cases hn : Crash e
  · rcases hn with rfl | rfl
    · cases hs with
      | env h1 h2 => exact Begins.since (.crash hu (h2.1 (.inl rfl)))
    · cases hs with
      | env h1 h2 =>
        have h3 := (hp.calm hw').reset
        rw [h1.2] at h3
        cases h3
  · obtain ⟨w, n, tr, h1, h2⟩ := h
    obtain ⟨k, h3⟩ := h2.trans (.step hs hn (.refl v))
    exact ⟨w, k, _, h1, h3⟩

theorem Since.reach {es : List (Option CEv)} (h : Since p hw u)
    (hr : ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) hw) u es v) : Since p hw v := by
  induction hr with
  | refl => exact h
  | cons e hs _ ih => exact ih (h.step hp hw' hs)

/-- Only finitely many instructions follow before a crash. -/
theorem Since.quits (h : Since p hw u) : Quits (elaborateText p.text) (Decl.ofText p.text) hw u := by
  obtain ⟨w, n, tr, hb, hg⟩ := h
  have hc := hp.calm hw'
  have hnew := hb.new (wordReg p.text)
  refine Quits.goes ?_ hg
  refine lines_quits hc Prog.Ok.names p.code hp.stops Prog.Ok.holding (fun _ => id) (hp.spot hnew)
    (hb.whole _ _ _) (hb.pc.trans (hp.entry 0)) fun S x tr hS _ _ => ?_
  rcases whole_lines hS with ⟨_, _, h4 | h4⟩ | ⟨_, h4⟩
  · cases h4
  · cases h4
  · exact h4.elim

/-- An instruction of the stage can always be executed; it is the last one, or the program goes on. -/
theorem exec_some {s : State} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} (hi : InstrForm i) :
    ∃ r m, Exec hw s 0 l d tl i r m := by
  cases i with
  | const => exact ⟨_, _, .const _ _⟩
  | arith => exact ⟨_, _, .arith _ _ _ _⟩
  | jump => exact ⟨_, _, .jump _⟩
  | branch r t =>
    by_cases h : l.reg r = 0
    · exact ⟨_, _, .branchNext _ _ h⟩
    · exact ⟨_, _, .branchTaken _ _ h⟩
  | free => exact ⟨_, _, .free _⟩
  | ask => exact ⟨_, _, .ask _⟩
  | take => exact ⟨_, _, .take _ _⟩
  | msgPresent => exact ⟨_, _, .msgPresent _ _⟩
  | msgPayload => exact ⟨_, _, .msgPayload _ _⟩
  | assert => exact ⟨_, _, .assert _⟩
  | stop => exact ⟨_, _, .stop⟩
  | load => exact ⟨_, _, .load _ _ _ _ _ _⟩
  | store => exact ⟨_, _, .store _ _ _ _ _ _ _⟩
  | allocS => exact ⟨_, _, .allocSFail _ _ _ _ _ _ _ _⟩
  | send => exact ⟨_, _, .send _ _ _ _ _ _⟩
  | _ => exact hi.elim

/-- A program that has not ended can execute its next instruction, and ends with it or goes on. -/
theorem Since.acts (h : Since p hw u) (he : u.ref.ended 0 = false) :
    ∃ r v d cell x rd t, CStep (elaborateText p.text) (Decl.ofText p.text) hw u (some (.act 0 r v d cell x rd)) t ∧
      ((∃ sh, r = some (.endCtx 0 sh)) ∨ t.ref.ended 0 = false) := by
  have hc := hp.calm hw'
  have hu := h.world hp hw'
  obtain ⟨i, hi⟩ : ∃ i, (elaborateText p.text).instr (u.ctl 0).pc = some i := by
    obtain ⟨_, _, _, h1, h2⟩ := h
    rcases hp.stands hw' h1 h2 with ⟨h, _⟩ | ⟨_, _, ⟨⟨i, h, _⟩, _⟩ | ⟨a, _, h⟩⟩
    · rw [he] at h
      cases h
    · exact ⟨i, h⟩
    · exact ⟨_, h⟩
  have h0 : u.ref.started 0 = true := by
    rw [hu.started]
    rfl
  have hnf : ¬ CodeFinal (Decl.ofText p.text) u := fun hf => by
    have := hf 0 h0 hc.main
    rw [he] at this
    cases this
  have hform := hp.instrForm hi
  obtain ⟨r, m, hx⟩ := exec_some (hw := hw) hp hw' (s := u.ref) (l := (u.ctl 0).atJoin (elaborateText p.text))
    (d := hw.dur i (u.uarch (hw.timingCell (u.ref.dom 0))) (ctlView u.ref (u.ctl 0) i))
        (tl := u.ref.clockTicks hw.isolated 0) hform
  refine ⟨_, _, _, _, _, _, _, .act hnf hc.main h0 he hi hx, ?_⟩
  cases hx <;> first
    | exact .inl ⟨_, rfl⟩
    | exact .inr he
    | exact hform.elim

/-- Every fair run without a crash from some step on comes to the end of the program. -/
theorem Since.ends {state : Nat → CSys} {label : Nat → Option CEv} (h : Since p hw u0)
    (hr : IsInfRun (elaborateText p.text) (Decl.ofText p.text) hw u0 state label)
    (hf : FairRun (elaborateText p.text) (Decl.ofText p.text) hw state label) {N : Nat}
    (hN : ∀ m, N ≤ m → ¬ Crash (label m)) : ∃ m, N ≤ m ∧ (state m).ref.ended 0 = true := by
  have hs : ∀ n, Since p hw (state n) := by
    intro n
    induction n with
    | zero => rw [hr.1]; exact h
    | succ n ih =>
      rcases hr.2 n with h1 | ⟨_, h1⟩
      · exact ih.step hp hw' h1
      · rw [h1]
        exact ih
  have far : ∀ n k, N ≤ n → ∃ l tr, Goes (elaborateText p.text) (Decl.ofText p.text) hw l (state n) tr
      (state (n + k)) := by
    intro n k hn
    induction k with
    | zero => exact ⟨0, [], .refl _⟩
    | succ k ih =>
      obtain ⟨l, tr, h1⟩ := ih
      rcases hr.2 (n + k) with h2 | ⟨_, h2⟩
      · obtain ⟨l', h3⟩ := h1.trans (.step h2 (hN _ (Nat.le_trans hn (Nat.le_add_right _ _))) (.refl _))
        exact ⟨l', _, h3⟩
      · rw [← Nat.add_assoc, h2]
        exact ⟨l, tr, h1⟩
  have go : ∀ u, Quits (elaborateText p.text) (Decl.ofText p.text) hw u → ∀ n, N ≤ n → state n = u →
      ∃ m, N ≤ m ∧ (state m).ref.ended 0 = true := by
    intro u hq
    induction hq with
    | intro u _ ih =>
      intro n hn hu
      by_contra hne
      have hall : ∀ m, N ≤ m → (state m).ref.ended 0 = false := fun m hm =>
        Bool.not_eq_true _ ▸ fun h => hne ⟨m, hm, h⟩
      obtain ⟨m, hm, r, v, d, cell, x, rd, hl⟩ := hf.1 0 (fun k => ⟨max k N, Nat.le_max_left _ _, by
        obtain ⟨r, v, d, cell, x, rd, t, h1, _⟩ := (hs (max k N)).acts hp hw' (hall _ (Nat.le_max_right _ _))
        exact ⟨r, v, d, cell, x, rd, t, h1⟩⟩) n
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      obtain ⟨l, tr, h1⟩ := far n k hn
      have h2 : CStep (elaborateText p.text) (Decl.ofText p.text) hw (state (n + k)) (label (n + k))
          (state (n + k + 1)) := by
        rcases hr.2 (n + k) with h2 | ⟨h2, _⟩
        · exact h2
        · rw [hl] at h2
          cases h2
      exact hne (ih _ ⟨l, tr, _, _, hu ▸ h1, h2, _, _, _, _, _, _, _, hl⟩ (n + k + 1) (by omega) rfl)
  exact go _ ((hs N).quits hp hw') N (Nat.le_refl N) rfl

/-- The program can always go on to its end, which is a synchronising step, without a crash and without a fault. -/
theorem Since.goesOn (h : Since p hw u) (he : u.ref.ended 0 = false) :
    ∃ es w sh v d cell x rd t, ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) hw) u es w ∧
      (∀ e ∈ es, IsAct e) ∧ CStep (elaborateText p.text) (Decl.ofText p.text) hw w
        (some (.act 0 (some (.endCtx 0 sh)) v d cell x rd)) t := by
  have hq := h.quits hp hw'
  induction hq with
  | intro u _ ih =>
    obtain ⟨r, v, d, cell, x, rd, t, h1, ⟨sh, rfl⟩ | h2⟩ := h.acts hp hw' he
    · exact ⟨[], u, sh, v, d, cell, x, rd, t, .refl _, fun _ h => (by cases h), h1⟩
    · have ha : IsAct (some (.act 0 r v d cell x rd)) := ⟨_, _, _, _, _, _, _, rfl⟩
      obtain ⟨es, w, sh, v', d', cell', x', rd', t', h3, h4, h5⟩ :=
        ih t ⟨0, [], u, _, .refl u, h1, ha⟩ (h.step hp hw' h1) h2
      exact ⟨_ :: es, w, sh, v', d', cell', x', rd', t', .cons _ h1 h3, fun e he =>
        (List.mem_cons.mp he).elim (fun h => h ▸ ha) (h4 e), h5⟩

end

/-- An accepted text in the terms of the goal. -/
theorem model_text (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (he : ∀ t, M.elaborate t = elaborateText t)
    {t : String} {h : Hw} (hp : M.accepts t) (hr : M.rowsHold t h) :
    ∃ p : Prog, p.Ok ∧ p.text = t ∧ Selected p.text h ∧ M.code t = elaborateText t ∧ durableOfText t = none := by
  rw [ha] at hp
  obtain ⟨p, hok, rfl⟩ := accepts_program hp
  replace hp := hok
  refine ⟨p, hp, rfl, ⟨hr.1, hr.2.1⟩, ?_, hp.headed.durable⟩
  rw [CodeModel.code, hp.headed.devices, he]
  rfl

section goal

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (he : ∀ t, M.elaborate t = elaborateText t)

include ha he

theorem since_init {t : String} {h : Hw} (hp : M.accepts t) (hr : M.rowsHold t h) :
    ∃ p : Prog, p.Ok ∧ p.text = t ∧ Selected p.text h ∧ M.code t = elaborateText t ∧ Since p h (M.init t) := by
  obtain ⟨p, h1, rfl, h2, h3, h4⟩ := model_text M ha he hp hr
  refine ⟨p, h1, rfl, h2, h3, Begins.since ?_⟩
  rw [CodeModel.init, h3, h4]
  exact .init _ _ _ _

theorem since_free {t : String} {h : Hw} (hp : M.accepts t) (hr : M.rowsHold t h) {s : State} {ctl : Ctx → Ctl}
    {ua : Nat → Nat} (hs : AdmissibleStart s) (hd : s.durRegion = durableOfText t) (hc : AdmissibleCtl (M.code t) ctl) :
    ∃ p : Prog, p.Ok ∧ p.text = t ∧ Selected p.text h ∧ M.code t = elaborateText t ∧ Since p h ⟨s, ctl, ua, []⟩ := by
  obtain ⟨p, h1, rfl, h2, h3, h4⟩ := model_text M ha he hp hr
  rw [h3] at hc
  exact ⟨p, h1, rfl, h2, h3, Begins.since (.free hs (hd.trans h4) hc)⟩

omit he in
theorem progress_from {p : Prog} {h : Hw} (hp : p.Ok) (hw' : Selected p.text h)
    (hcode : M.code p.text = elaborateText p.text) (hs : Since p h u0) :
    (∀ state label, IsInfRun (M.code p.text) (M.decl p.text) h u0 state label →
      FairRun (M.code p.text) (M.decl p.text) h state label → M.Progresses p.text state label) ∧
      M.ContinuesFrom p.text h u0 := by
  rw [hcode]
  constructor
  · intro state label hr hf _ hN n c h1 _ _ _
    obtain ⟨N, hN⟩ := hN
    obtain ⟨m, hm, h2⟩ := hs.ends (N := max n N) hp hw' hr hf fun m hm hc => by
      obtain ⟨_, _, _, h3, h4⟩ := hN m (Nat.le_trans (Nat.le_max_right _ _) hm)
      exact hc.elim h3 h4
    have hsn : ∀ n, Since p h (state n) := by
      intro n
      induction n with
      | zero => rw [hr.1]; exact hs
      | succ n ih =>
        rcases hr.2 n with h1 | ⟨_, h1⟩
        · exact ih.step hp hw' h1
        · rw [h1]
          exact ih
    rw [((hsn n).world hp hw').started] at h1
    obtain rfl : c = 0 := decide_eq_true_eq.mp h1
    exact ⟨m, Nat.le_trans (Nat.le_max_left _ _) hm, .inr (.inl h2)⟩
  · intro es u c hr _ h1 _ _ h2
    rw [CodeModel.step, hcode] at hr ⊢
    have hu := hs.reach hp hw' hr
    rw [(hu.world hp hw').started] at h1
    obtain rfl : c = 0 := decide_eq_true_eq.mp h1
    obtain ⟨es', w, sh, v, d, cell, x, rd, t, h3, h4, h5⟩ := hu.goesOn hp hw' h2
    have no : ∀ e ∈ es', ∃ c r v d cell x rd, e = some (.act c r v d cell x rd) := h4
    refine .inr ⟨es', w, .endCtx 0 sh, v, d, cell, x, rd, t, h3, fun hm => ?_, fun hm => ?_, fun _ _ hm => ?_,
      fun _ _ _ _ _ hm => ?_, fun _ _ _ _ _ _ hm => ?_, h5, rfl, trivial⟩ <;>
      (obtain ⟨_, _, _, _, _, _, _, h⟩ := no _ hm; cases h)

/-- Progress on every fair run of A from the start of the program. -/
theorem goal_progressA : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ state label,
    IsInfRun (M.code p) (M.decl p) h (M.init p) state label → FairRun (M.code p) (M.decl p) h state label →
    M.Progresses p state label := by
  intro t h hp hr _ state label
  obtain ⟨p, h1, rfl, h2, h3, h4⟩ := since_init M ha he hp hr
  exact (progress_from M ha h1 h2 h3 h4).1 state label

/-- From every state of a run of A the program can go on. -/
theorem goal_continues : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → M.Continues p h := by
  intro t h hp hr _
  obtain ⟨p, h1, rfl, h2, h3, h4⟩ := since_init M ha he hp hr
  exact (progress_from M ha h1 h2 h3 h4).2

/-- The same from every start the goal admits. -/
theorem goal_progressAFree : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat), AdmissibleStart s → s.durRegion = durableOfText p →
    AdmissibleCtl (M.code p) ctl →
    (∀ state label, IsInfRun (M.code p) (M.decl p) h ⟨s, ctl, ua, []⟩ state label →
      FairRun (M.code p) (M.decl p) h state label → M.Progresses p state label) ∧ M.ContinuesFrom p h
          ⟨s, ctl, ua, []⟩ := by
  intro t h hp hr _ s ctl ua hs hd hc
  obtain ⟨p, h1, rfl, h2, h3, h4⟩ := since_free M ha he hp hr hs hd hc (ua := ua)
  exact progress_from M ha h1 h2 h3 h4

end goal

end Gabbro.Core.Lang.M0a
