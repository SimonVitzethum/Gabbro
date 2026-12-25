module

public import Core.Trusted.Proofs.AB.Several.Kept.Reach

/-
  The thread of a context beside another way through its code over the same events, from another start (`Lag`): they
  stand level, or one of them is one instruction without an event ahead, for the events do not say after how many
  answers it ran. So the thread finds the answers the other way found (`Thread.reach`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {t t₁ t₂ s s' : TCtl} {tk : Nat → Option Nat}
  {evs l pre : List (Nat × Ev)} {q j n : Nat} {e : Ev} {st : ThreadStage}

/-- `s` ran an instruction without an event that `t` did not run yet; `P` says what came of it. -/
def Ahead (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (evs : List (Nat × Ev))
    (P : Instr → TCtl → TCtl → Prop) (t s : TCtl) : Prop :=
  ∃ s₀ i ins v p, Abreast code t s₀ ∧ s₀.owed = none ∧ code.instr s₀.pc = some ins ∧
    Silent x hw.hash c i (s₀.atJoin code.joinAt) ins v ∧ s = { v with owed := some p } ∧ p.ticked = false ∧
    (i = nextIndex x evs ∨ ¬ AtTick x c i) ∧ P ins s₀ v

/-- The context that looked knows what it found. -/
def KnowsAnswer (tk : Nat → Option Nat) (ins : Instr) (s v : TCtl) : Prop :=
  ∀ m z, ins = .take m z → tk (s.reg z) = (v.msg m).map Prod.fst

/-- How the thread at `s` stands to another way at `t`, both before the events `evs`. -/
inductive Lag (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (evs : List (Nat × Ev)) (tk : Nat → Option Nat)
    (t s : TCtl) : Prop where
  | even : Abreast code t s → t.owed = none → s.owed = none → Lag x code hw c evs tk t s
  | owing (p p' : Pending) : Abreast code t s → t.owed = some p → s.owed = some p' → p.ticked = p'.ticked →
      Lag x code hw c evs tk t s
  | ahead : t.owed = none → Ahead x code hw c evs (KnowsAnswer tk) t s → Lag x code hw c evs tk t s
  | behind : s.owed = none → Ahead x code hw c evs (fun _ _ _ => True) s t → Lag x code hw c evs tk t s

/-- An answer comes to both. -/
theorem Lag.answer {i : Nat} {m : Message} (h : Lag x code hw c ((i, .recv c m) :: evs) tk t s)
    (he : x.event i = some (.recv c m)) : Lag x code hw c evs tk t s := by
  have key : ∀ {k : Nat}, k = nextIndex x ((i, .recv c m) :: evs) ∨ ¬ AtTick x c k → ¬ AtTick x c k := by
    rintro k (rfl | h)
    · exact fun h => h m he
    · exact h
  cases h with
  | even h1 h2 h3 => exact .even h1 h2 h3
  | owing p p' h1 h2 h3 h4 => exact .owing p p' h1 h2 h3 h4
  | ahead h1 h2 =>
    obtain ⟨s₀, k, ins, v, p, g1, g2, g3, g4, g5, g6, g7, g8⟩ := h2
    exact .ahead h1 ⟨s₀, k, ins, v, p, g1, g2, g3, g4, g5, g6, .inr (key g7), g8⟩
  | behind h1 h2 =>
    obtain ⟨s₀, k, ins, v, p, g1, g2, g3, g4, g5, g6, g7, g8⟩ := h2
    exact .behind h1 ⟨s₀, k, ins, v, p, g1, g2, g3, g4, g5, g6, .inr (key g7), g8⟩

/-- An instruction without an event that ran where the next event was `k` does the same later. -/
theorem Ahead.meets {P : Instr → TCtl → TCtl → Prop} (hc : code.WritesFirst) (hirr : ∀ j, ¬ Hb x j j)
    (h : Ahead x code hw c evs P t s) {ins : Instr} (hi : code.instr t.pc = some ins)
    (h₁ : Silent x hw.hash c (nextIndex x evs) (t.atJoin code.joinAt) ins t') (p : Pending) (hp : p.ticked = false) :
    ∃ p', s.owed = some p' ∧ p'.ticked = false ∧ Abreast code { t' with owed := some p } s := by
  obtain ⟨s₀, k, ins', v, p', g1, g2, g3, g4, rfl, g6, g7, -⟩ := h
  rw [← g1.pc, hi] at g3
  cases g3
  have h2 : Silent x hw.hash c (nextIndex x evs) (s₀.atJoin code.joinAt) ins v := by
    rcases g7 with rfl | h
    · exact g4
    · exact g4.move h _
  exact ⟨p', rfl, g6, (g1.silent hc hirr hi h₁ h2).owing _ _⟩

/-- The thread runs an instruction without an event. -/
theorem Lag.silent (hc : code.WritesFirst) (hirr : ∀ j, ¬ Hb x j j) (h : Lag x code hw c evs tk t s) {ins : Instr}
    (hn : s.owed = none) (hi : code.instr s.pc = some ins)
    (h₁ : Silent x hw.hash c (nextIndex x evs) (s.atJoin code.joinAt) ins s') (p : Pending) (hp : p.ticked = false)
    (hk : takenStepB x tk ins s s' = tk₁) : Lag x code hw c evs tk₁ t { s' with owed := some p } := by
  cases h with
  | even h1 h2 h3 =>
    refine .ahead h2 ⟨s, _, ins, s', p, h1, h3, hi, h₁, rfl, hp, .inl rfl, fun m z h => ?_⟩
    subst h
    rw [← hk]
    exact ite_eq_left rfl
  | owing p p' h1 h2 h3 => rw [hn] at h3; cases h3
  | ahead h1 h2 =>
    obtain ⟨s₀, k, ins, v, p, g1, g2, g3, g4, rfl, g6⟩ := h2
    cases hn
  | behind h1 h2 =>
    obtain ⟨p', h3, h4, h5⟩ := h2.meets hc hirr hi h₁ p hp
    exact .owing p' p h5.symm h3 rfl (h4.trans hp.symm)

/-- The other way comes to its next event. -/
theorem Lag.settle (hc : code.WritesFirst) (hirr : ∀ j, ¬ Hb x j j) (h : Lag x code hw c (pre ++ l) tk t s)
    (W : Walks x code hw c (some t₁) (.run t) pre) (h1 : t₁.owed = none) :
    (pre = [] ∧ t = t₁) ∨ ∃ i e pre' t' st, pre = (i, e) :: pre' ∧ Moves x code hw c i (.run t') e st ∧
      Walks x code hw c (some t₁) st pre' ∧ Lag x code hw c (pre ++ l) tk t' s := by
  cases W with
  | done _ hd => cases hd _ rfl; exact .inl ⟨rfl, rfl⟩
  | go _ _ i e pre' h2 h3 => exact .inr ⟨i, e, pre', t, _, rfl, h2, h3, h⟩
  | ran _ t₂ _ h2 h3 =>
    obtain ⟨ho, ins, t', dm, hi, hs, hd, rfl⟩ := h2
    cases h3 with
    | done _ hd => cases hd _ rfl; cases h1
    | ran _ _ _ h => cases h.1
    | go _ _ i e pre' h2 h3 =>
      refine .inr ⟨i, e, pre', _, _, rfl, h2, h3, ?_⟩
      cases h with
      | even g1 _ g3 => exact .behind g3 ⟨t, _, ins, t', _, g1.symm, ho, hi, hs, rfl, rfl, .inl rfl, trivial⟩
      | owing p p' _ g2 => rw [ho] at g2; cases g2
      | ahead _ g2 =>
        obtain ⟨p', g3, g4, g5⟩ := g2.meets hc hirr hi hs ⟨ins, t.view x i ins, t.touchOf x i t' ins, hw.timingCell dm,
          x.uarchAt i (hw.timingCell dm), false⟩ rfl
        exact .owing _ p' g5 rfl g3 g4.symm
      | behind _ g2 =>
        obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ := g2
        cases ho

/-- Which events come after an instruction without one that waits for its tick. -/
theorem TakenVisitsB.waits {u : TCtl} {tk' : Nat → Option Nat} {i : Nat} {p : Pending} {rest : List (Nat × Ev)}
    (h : TakenVisitsB x code hw c t tk ((i, e) :: evs) u tk' rest) (hp : t.owed = some p) (ht : p.ticked = false)
    (he : x.event i = some e) (hS : e.Shared) (ha : AtTick x c i) : (∃ d a, e = .tick c d a) ∨ e = .crash := by
  have no : ∀ {A : Prop}, t.owed = none → A := fun h => by rw [hp] at h; cases h
  have no' : ∀ {A : Prop} {p' : Pending}, t.owed = some p' → p'.ticked = true → A := fun h h' => by
    rw [hp] at h; cases h; rw [ht] at h'; cases h'
  cases h with
  | here h =>
    cases h with
    | tick => exact .inl ⟨_, _, rfl⟩
    | crash => exact .inr rfl
    | answer => exact (ha _ he).elim
    | touch h1 h2 => exact no' h1 h2
    | crashWarm | resetDev => exact hS.elim
    | silent _ _ h | emit _ _ h | spec _ h | stop _ h | stopCrash _ h | stopCrashWarm _ h | glitch _ h | glitchPc _ h
      | undSet _ h | stopResetDev _ h => exact no h
  | tick => exact .inl ⟨_, _, rfl⟩
  | crash h =>
    rcases h with rfl | rfl
    · exact .inr rfl
    · exact hS.elim
  | answer => exact (ha _ he).elim
  | touch h1 h2 => exact no' h1 h2
  | silent _ _ h | emit _ _ h | spec _ h | stopCrash _ h | ended _ h | glitch _ h | glitchPc _ h => exact no h

/-- The context at `t` looks for the answer to the question `q` and finds `j`, before the events `l`. -/
structure Finds (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (q j : Nat) (t : TCtl) (l : List (Nat × Ev)) :
    Prop where
  owed : t.owed = none
  look : ∃ m z v, code.instr t.pc = some (.take m z) ∧ t.reg z = q ∧
    Silent x hw.hash c (nextIndex x l) (t.atJoin code.joinAt) (.take m z) v ∧ (v.msg m).map Prod.fst = some j
  dom : ∃ dm, x.DomainAt c (nextIndex x l) dm
  head : ∀ i e l', l = (i, e) :: l' → (∃ d a, e = .tick c d a) ∨ e = .crash

/-- The thread finds it too. -/
theorem Lag.look (hc : code.WritesFirst) (hirr : ∀ j, ¬ Hb x j j) (hth : ∀ pc i, code.instr pc = some i → i.Threaded)
    (hst : hw.stableHw = true) (h : Lag x code hw c l tk t s) (F : Finds x code hw c q j t l)
    (hT : Thread x code hw c s l) (hU : Unasked x code hw c s tk l) (hs : l.Pairwise fun p q => p.1 < q.1)
    (hS : ∀ p ∈ l, p.2.Shared) (hn : ∀ p ∈ l, p.1 < n → p.2 ≠ .crash) : KeepsAnswer x code hw c q j n s tk l := by
  obtain ⟨m, z, v, h1, h2, h3, h4⟩ := F.look
  cases h with
  | owing p p' _ g => rw [F.owed] at g; cases g
  | behind _ g =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ := g
    cases F.owed
  | ahead _ g =>
    obtain ⟨s₀, k, ins, v', p, g1, g2, g3, g4, rfl, g6, g7, g8⟩ := g
    have g9 := g3
    rw [← g1.pc, h1] at g3
    cases g3
    have hk : k = nextIndex x l := g7.resolve_right fun h => h (by cases g4 <;> assumption)
    subst hk
    refine hT.stay hth hst hU ?_ hs hS hn
    obtain ⟨_, _, -, g10⟩ := g1.silent hc hirr h1 h3 g4
    rw [← h2, g1.reads hc h1 z List.mem_cons_self, g8 m z rfl, ← g10.msg]
    exact h4
  | even g _ hs0 =>
    have hi : code.instr s.pc = some (.take m z) := g.pc ▸ h1
    have go : ∀ v' dm, Silent x hw.hash c (nextIndex x l) (s.atJoin code.joinAt) (.take m z) v' →
        x.DomainAt c (nextIndex x l) dm →
        (Thread x code hw c { v' with owed := some ⟨.take m z, s.view x (nextIndex x l) (.take m z), s.touchOf x
          (nextIndex x l) v' (.take m z), hw.timingCell dm, x.uarchAt (nextIndex x l) (hw.timingCell dm), false⟩ } l) →
        KeepsAnswer x code hw c q j n s tk l := by
      intro v' dm g1 g2 g3
      obtain ⟨_, _, -, g4⟩ := g.silent hc hirr h1 h3 g1
      obtain ⟨w, tk', r, g5, g6⟩ := g3.stay (tk := takenStepB x tk (.take m z) s v') (q := q) (j := j) (n := n) hth hst
        (fun v tk' r m' z' g => hU v tk' r m' z' (.silent dm _ hs0 hi g1 g2 rfl rfl g)) (by
          refine (ite_eq_left (h2.symm.trans (g.reads hc h1 z List.mem_cons_self))).trans ?_
          rw [← g4.msg]
          exact h4) hs hS hn
      exact ⟨w, tk', r, .silent dm _ hs0 hi g1 g2 rfl rfl g5, g6⟩
    have no : ∀ {i e l'} {A : Prop}, l = (i, e) :: l' → ¬ (∃ d a, e = .tick c d a) → e ≠ .crash → A :=
      fun h g1 g2 => ((F.head _ _ _ h).elim g1 g2).elim
    obtain ⟨v', g1⟩ := g.runs hc h1 h3
    obtain ⟨dm, g2⟩ := F.dom
    cases hT with
    | done => exact go v' dm g1 g2 (.done _)
    | silent dm' w k1 k2 k3 k4 k5 k6 k7 =>
      cases hi.symm.trans k2
      subst k5
      exact go _ dm' k3 k4 k7
    | crash k1 k2 => exact go v' dm g1 g2 (.crash k1 k2)
    | tick k1 => rw [hs0] at k1; cases k1
    | touch k1 => rw [hs0] at k1; cases k1
    | emit dm' w k1 k2 k3 =>
      refine no rfl ?_ ?_
      · rintro ⟨d, a, rfl⟩; cases k3
      · rintro rfl; cases k3
    | spec | stop | stopCrash | stopCrashWarm | answer | glitch | glitchPc | undSet | crashWarm | stopResetDev
      | resetDev =>
      exact no rfl (fun ⟨_, _, h⟩ => by cases h) nofun

/-- A way past its end comes to a control only over a crash. -/
theorem Walks.stopped {a b : Nat} {d : Touch} {st : ThreadStage} (h : Walks x code hw c (some t) st pre)
    (hst : st = .over a b d) (hS : ∀ p ∈ pre, p.2.Shared) : ∃ p ∈ pre, p.2 = .crash := by
  induction h with
  | done _ h => subst hst; cases h _ rfl
  | ran => cases hst
  | go _ s' i e evs h1 _ ih =>
    subst hst
    by_cases he : e = .crash
    · exact ⟨_, List.mem_cons_self, he⟩
    · have h2 : s' = .over a b d := by
        cases h1.go he with
        | crash => exact (he rfl).elim
        | crashWarm | resetDev => exact (hS _ List.mem_cons_self).elim
        | _ => rfl
      obtain ⟨p, hp, h3⟩ := ih h2 fun p hp => hS p (List.mem_cons_of_mem _ hp)
      exact ⟨p, List.mem_cons_of_mem _ hp, h3⟩

/-- What a context restarts with at a crash. -/
theorem Moves.restart {i : Nat} {s s' : ThreadStage} (h : Moves x code hw c i s .crash s') :
    ∃ t, RestartTCtlOk code c t ∧ s' = .run t := by
  rcases h with h | ⟨_, h⟩
  · cases h with
    | crash _ t' h => exact ⟨t', h.1, rfl⟩
    | emit _ _ _ _ _ _ _ h0 => cases h0
  · exact h

/-- And where it restarts. -/
theorem Walks.restarts {a b k : Nat} {d : Touch} {rest : List (Nat × Ev)} : ∀ {E pre : List (Nat × Ev)},
    Walks x code hw c (some t) (.over a b d) pre → pre ++ l = E ++ (k, .crash) :: rest →
      (∀ p ∈ E, p.2 ≠ .crash ∧ p.2.Shared) →
        ∃ t' pre', RestartTCtlOk code c t' ∧ pre = E ++ (k, .crash) :: pre' ∧ Walks x code hw c (some t) (.run t') pre'
  | E, pre, h, hE, hn => by
    cases h with
    | done _ h => cases h _ rfl
    | go _ s' i e evs h1 h2 =>
      cases E with
      | nil =>
        cases hE
        obtain ⟨t', h3, rfl⟩ := h1.restart
        exact ⟨t', evs, h3, rfl, h2⟩
      | cons p E =>
        obtain ⟨rfl, hE₂⟩ := List.cons.inj hE
        obtain ⟨h3, h4⟩ := hn _ List.mem_cons_self
        have h5 : s' = .over a b d := by
          cases h1.go h3 with
          | crash => exact (h3 rfl).elim
          | crashWarm | resetDev => exact h4.elim
          | _ => rfl
        subst h5
        obtain ⟨t', pre', g1, rfl, g3⟩ := Walks.restarts h2 (E := E) hE₂ fun p hp =>
          hn p (List.mem_cons_of_mem _ hp)
        exact ⟨t', pre', g1, rfl, g3⟩

end Gabbro.Core.Axiomatic
