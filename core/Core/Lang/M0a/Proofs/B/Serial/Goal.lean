module

public import Core.Trusted.Proofs.Solo.Answers
public import Core.Lang.M0a.Proofs.B.Serial.Build

/-
  The conjunct of the goal on sequential consistency: every execution of B of an accepted text has a run of A in which
  each context that is not outside does the same (`goal_scOnlyB`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal Gabbro.Core.AB

variable {x : Execution} {hw : Hw} {p : Prog} {t0 : Ctx → TCtl} {n : Nat} {u : CSys} {L W : List Ev}

section Text

variable (hp : p.Accepted) (hs : Selected p.text hw)
include hp hs

/-- One event of the program, from a stage of B to the next. -/
theorem Mirrors.go (R : Ran p hw t0 x) (H : Mirrors p hw x n u L W) {s s' : ThreadStage} {e : Ev}
    {evs : List (Nat × Ev)} (B : Beside p u ((n, e) :: evs) s W) (he : x.event n = some e) (ho : e.Of 0)
    (h : ThreadGo x (elaborateText p.text) hw 0 n s e s') :
    ∃ u' L' W', Mirrors p hw x (n + 1) u' L' W' ∧ Beside p u' evs s' W' := by
  have S := R.solo hp hs
  by_cases hcr : e = .crash
  · subst hcr
    have hW : W = [] := by
      cases B with
      | rest => rfl
      | over => rfl
      | run t D K _ _ _ h1 =>
        cases h2 : owing t with
        | nil => rfl
        | cons a l =>
          obtain ⟨_, _, _, h3, h4, -⟩ := h1 (by rw [h2]; exact List.cons_ne_nil _ _)
          cases h3
          exact absurd rfl h4
    subst hW
    obtain ⟨u', L', h1, h2, h3⟩ := H.crash hp hs R he
    cases h with
    | crash _ t' h4 =>
      have h5 : owing t' = [] := owing_none (by
        rcases h4.1 with h | rfl
        · exact h.2.2.2
        · rfl)
      refine ⟨u', L', [], h1, ?_⟩
      rw [← h5]
      exact .run t' _ _ (by rw [h3]) (.fresh h4.1) (by rw [h2]; exact .fresh h4.1) fun h => absurd h5 h
    | emit _ _ _ _ _ _ _ h5 => exact (emits_crash h5).elim
  · have hc : e.ctx = 0 ∧ e.ofHw = false := by
      rcases ho with h1 | h1 | h1
      · exact h1
      · exact absurd h1 hcr
      · subst h1
        rcases S.ev _ _ he with h | h | h <;> cases h
    have run : ∀ t, s = .run t → u.ref.ended 0 = false ∧ W = owing t ∧ (∃ D K, Open (elaborateText p.text) t D K ∧
        Abreast (u.ctl 0) t D K) ∧ (owing t ≠ [] → ∀ m, e ≠ .recv 0 m) := by
      intro t ht
      cases B with
      | rest _ h1 =>
        rcases h1 with h1 | ⟨_, _, h1⟩
        · cases h1
        · cases h1; exact absurd rfl hcr
      | run t' D K h1 h2 h3 h4 =>
        cases ht
        refine ⟨h1, rfl, ⟨D, K, h2, h3⟩, fun h => ?_⟩
        obtain ⟨_, _, _, h5, -, h6⟩ := h4 h
        cases h5
        exact h6
      | over => cases ht
    have over : ∀ cell d tk, s = .over cell d tk → W = [] := by
      intro cell d tk ht
      cases B <;> first | rfl | cases ht
    -- an event A has no step for, which leaves the control as it is
    have plain : ∀ t t', s = .run t → Ev.Calm e → (∀ m, e ≠ .recv 0 m) → (∀ q, e ≠ .ask 0 q) → t'.pc = t.pc →
        t'.reg = t.reg → t'.cap = t.cap → t'.msg = t.msg → t'.lab = t.lab → t'.capLab = t.capLab →
        t'.msgLab = t.msgLab → t'.ctl = t.ctl → owing t' = [] → (∀ c, threadOf c (owing t) = threadOf c [e]) →
        ∃ u' L' W', Mirrors p hw x (n + 1) u' L' W' ∧ Beside p u' evs (.run t') W' := by
      intro t t' ht h1 h2 hq e1 e2 e3 e4 e5 e6 e7 e8 h3 h4
      obtain ⟨h5, rfl, ⟨D, K, h6, h7⟩, -⟩ := run t ht
      refine ⟨u, L, owing t', H.calm hp hs R he h1 h2 hq fun c => ?_, .run t' D K h5 (h6.same e1 e5 e6 e7 e4 e8)
        (h7.same e1 e2 e3 e4) fun h => absurd h3 h⟩
      rw [h3, h4 c]
      exact (List.append_nil _).symm
    have after : ∀ cell d tk, s = .over cell d tk → Ev.Calm e → (∀ m, e ≠ .recv 0 m) → (∀ q, e ≠ .ask 0 q) →
        (∀ c, threadOf c [e] = []) →
        ∃ u' L' W', Mirrors p hw x (n + 1) u' L' W' ∧ Beside p u' evs (.over cell d tk) W' := by
      intro cell d tk ht h1 h2 hq h3
      cases over _ _ _ ht
      refine ⟨u, L, [], H.calm hp hs R he h1 h2 hq fun c => ?_, .over _ _ _⟩
      rw [h3 c]; rfl
    cases h with
    | answer _ m =>
      cases s with
      | run t =>
        obtain ⟨h1, rfl, ⟨D, K, h2, h3⟩, h4⟩ := run t rfl
        have h5 : owing t = [] := by
          cases h6 : owing t with
          | nil => rfl
          | cons a l => exact absurd rfl (h4 (by rw [h6]; exact List.cons_ne_nil _ _) m)
        rw [h5] at H
        obtain ⟨u', L', h6, h7, h8⟩ := H.recv hp hs R he
        refine ⟨u', L', owing t, by rw [h5]; exact h6, .run t D K (by rw [h8]; exact h1) h2 (by rw [h7]; exact h3)
          fun h => absurd h5 h⟩
      | over cell d tk =>
        cases over _ _ _ rfl
        obtain ⟨u', L', h6, -⟩ := H.recv hp hs R he
        exact ⟨u', L', [], h6, .over _ _ _⟩
    | crash => exact absurd rfl hcr
    | crashWarm | resetDev | glitch | glitchPc | undSet => rcases S.ev _ _ he with h | h | h <;> cases h
    | emit t v ins _ dm h1 h2 h3 h4 =>
      obtain ⟨h5, rfl, ⟨D, K, h6, h7⟩, -⟩ := run t rfl
      rw [owing_none h1] at H
      obtain ⟨u', L', h8, h9⟩ := H.emit hp hs R (evs := evs) (o := ⟨ins, _, _, _, _, false⟩) he hc.1 hc.2 h5 h6 h7
        h2 h3 rfl rfl
      exact ⟨u', L', [], h8, h9⟩
    | tick t q h1 h2 =>
      refine plain t _ rfl trivial nofun nofun rfl rfl rfl rfl rfl rfl rfl rfl ?_ fun c => ?_
      · show (if true = false ∧ _ then _ else _) = _
        rw [if_neg fun h => by cases h.1]
      · unfold owing
        rw [h1]
        show threadOf c (if q.ticked = false ∧ q.ins.readsArrival = true then _ else _) = _
        rw [h2]
        cases hr : q.ins.readsArrival with
        | true => rw [if_pos ⟨rfl, rfl⟩]; exact threadOf_untimed rfl
        | false => rw [if_neg fun h => by cases h.2]; exact (threadOf_nil (.inr rfl)).symm
    | touch t q h1 h2 =>
      refine plain t _ rfl trivial nofun nofun rfl rfl rfl rfl rfl rfl rfl rfl rfl fun c => ?_
      unfold owing
      rw [h1]
      show threadOf c (if q.ticked = false ∧ q.ins.readsArrival = true then _ else _) = _
      rw [h2, if_neg fun h => by cases h.1]
      exact (threadOf_nil (.inl rfl)).symm
    | spec t pc m w ds sc dm h1 =>
      refine plain t _ rfl trivial nofun nofun rfl rfl rfl rfl rfl rfl rfl rfl (owing_none h1) fun c => ?_
      rw [owing_none h1]
      exact (threadOf_nil (.inl rfl)).symm
    | stop t dm h1 h2 =>
      obtain ⟨h5, rfl, ⟨D, K, h6, h7⟩, -⟩ := run t rfl
      rw [owing_none h1] at H
      obtain ⟨u', L', h8⟩ := H.stop hp hs R h5 h6 h7 he h2
      exact ⟨u', L', [], h8, .over _ _ _⟩
    | overTick cell d tk =>
      exact after _ _ _ rfl trivial nofun nofun fun c => threadOf_nil (.inr rfl)
    | overTouch cell d tk =>
      exact after _ _ _ rfl trivial nofun nofun fun c => threadOf_nil (.inl rfl)

/-- A runs beside the program of B until the last event. -/
theorem Mirrors.serial (R : Ran p hw t0 x) {s : ThreadStage} {evs : List (Nat × Ev)}
    (h : ThreadSteps x (elaborateText p.text) hw 0 s evs) :
    ∀ {n u L W}, Mirrors p hw x n u L W → Beside p u evs s W → Left x 0 n evs →
      ∃ u' L', Mirrors p hw x x.size u' L' [] := by
  induction h with
  | done s =>
    intro n u L W H B hl
    obtain ⟨h1, h2, h3⟩ := hl.next R.wf
    have hW : W = [] := by
      cases B with
      | rest => rfl
      | over => rfl
      | run t D K _ _ _ h4 =>
        cases h5 : owing t with
        | nil => rfl
        | cons a l =>
          obtain ⟨_, _, _, h6, -⟩ := h4 (by rw [h5]; exact List.cons_ne_nil _ _)
          cases h6
    subst hW
    obtain ⟨u', L', h4, -⟩ := H.idle hp hs R h1 h2.le h3
    exact ⟨u', L', h4⟩
  | ran t t₁ evs h1 h2 _ ih =>
    intro n u L W H B hl
    obtain ⟨h3, h4, h5⟩ := hl.next R.wf
    have rest : Over evs → W = [] → ∃ u' L', Mirrors p hw x x.size u' L' [] := fun h6 h7 => by
      subst h7
      exact ih H (.rest _ h6) hl
    cases B with
    | rest _ h6 => exact rest h6 rfl
    | run _ D K h6 h7 h8 h9 =>
      have ho := owing_none h1.1
      cases evs with
      | nil => exact rest (.inl rfl) ho
      | cons q evs =>
        obtain ⟨i, e⟩ := q
        by_cases hcr : e = .crash
        · subst hcr; exact rest (.inr ⟨_, _, rfl⟩) ho
        · obtain ⟨-, he, hof⟩ := hl.is (i, e) List.mem_cons_self
          have hc : e.ctx = 0 ∧ e.ofHw = false := by
            rcases hof with h | h | h
            · exact h
            · exact absurd h hcr
            · rw [show e = .crashWarm from h] at he
              rcases (R.solo hp hs).ev _ _ he with h | h | h <;> cases h
          rw [ho] at H
          obtain ⟨u', L', h10, h11, h12⟩ := H.idle hp hs R h3 h4.le h5
          obtain ⟨u₂, L₂, W₂, h13, h14⟩ := h10.ran hp hs R (r := evs) he hc.1 hc.2 (by rw [h12]; exact h6) h7
            (by rw [h11]; exact h8) hcr h1
          exact ih h13 h14 h4
  | go s s' i e evs h1 _ ih =>
    intro n u L W H B hl
    obtain ⟨h3, h4, h5⟩ := hl.next R.wf
    obtain ⟨-, he, hof⟩ := hl.is (i, e) List.mem_cons_self
    obtain ⟨u', L', h10, h11, h12⟩ := H.idle hp hs R h3 h4.le h5
    obtain ⟨u₂, L₂, W₂, h13, h14⟩ := Mirrors.go hp hs R h10 (B.congr h11 h12) he hof h1
    exact ih h13 h14 (h4.drop R.wf (l := [])).2.2

/-- An execution of B from the start of the text has a run of A in which the program does the same. -/
theorem Ran.serial (R : Ran p hw (TCtl.init (elaborateText p.text)) x) (hd : x.domain0 = domainsOfText p.text) :
    ∃ u L, Mirrors p hw x x.size u L [] := by
  obtain ⟨evs, h1, h2, -⟩ := R.thread (hp.calm hs).main
  refine Mirrors.serial hp hs R h2.steps (.start hp hs R hd) ?_ (h1.left R.wf)
  exact .run (TCtl.init (elaborateText p.text) 0) _ _ rfl (.fresh (.inr rfl)) (.fresh (.inr rfl)) fun h => absurd rfl h

end Text

section Goal

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (he : ∀ t, M.elaborate t = elaborateText t)
include ha he

/-- Sequential consistency for accepted texts: each execution of B has a run of A in which every context that is not
    outside does the same. -/
theorem goal_scOnlyB : ∀ p h, M.accepts p → M.rowsHold p h → Code.ScOnly (M.code p) → Code.ClockFree (M.code p) →
    ∀ x, M.execsB p h x → WithinEnvelopeB (M.decl p) x →
      ∃ y, M.execsA p h y ∧ SameThreadsInside (M.decl p).outside x y := by
  intro t h hac hr _ _ x hx _
  obtain ⟨p, hp, rfl, hs, R⟩ := ran_init M ha he hac hr hx
  have hcode : M.code p.text = elaborateText p.text := by
    rw [CodeModel.code, hp.headed.devices, he]
    rfl
  have hdom : x.domain0 = domainsOfText p.text := by
    obtain ⟨_, _, X⟩ := R.run
    exact X.parts.2.2.2.1
  obtain ⟨u, L, H⟩ := R.serial hp hs hdom
  obtain ⟨es, h1, h2, -⟩ := H.run
  refine ⟨Execution.ofList L (domainsOfText p.text) none, ⟨es, u, ?_, ?_⟩, .of (fun i e he => R.wf.lt_size he) fun c
    hc => (H.same c hc).trans (congrArg _ (List.append_nil _))⟩
  · show ReachesBy (CStep (M.code p.text) _ h) (codeInit (M.code p.text) _ (durableOfText p.text)) es u
    rw [hcode, hp.headed.durable]
    exact h1
  · show _ = Execution.ofList (readRun (State.empty _ (durableOfText p.text)) [] _) _ (durableOfText p.text)
    rw [hp.headed.durable, h2]
    rfl

end Goal

end Gabbro.Core.Lang.M0a
