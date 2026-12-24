module

public import Core.Lang.M0a.Proofs.Live.Short
public import Core.Lang.M0a.Proofs.B.Walked
public import Core.Trusted.Proofs.Solo.Next.Ends
public import Core.Trusted.Proofs.Solo.Next.Work

/-
  What the program context has done since the last crash in an execution of B is at most three events for each step of
  the machine of registers (`Ran.paced`): an instruction, its tick and its touch.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

/-- The events a pending instruction still owes. -/
def dueEvents : Option Pending → Nat
  | none => 0
  | some p => if p.ticked then 1 else 2

variable {x : Execution} {hw : Hw} {p : Prog} {t0 : Ctx → TCtl} {n m : Nat}

/-- The control stands on a path of the machine of registers, with at most three events of the context a step. -/
def Paced (p : Prog) (x : Execution) (n : Nat) (t : TCtl) : Prop :=
  ∃ z len M0 M tr, Joined p x n t z len M0 M tr ∧ x.work z n + dueEvents t.owed ≤ 3 * len

/-- The stage of the program context before event `n`, with its pace. -/
def Stage (p : Prog) (x : Execution) (n : Nat) (s : ThreadStage) : Prop :=
  Sound p x n s ∧ ∀ t, s = .run t → Paced p x n t

theorem works_not {i : Nat} {e : Ev} (he : x.event i = some e) (h1 : e.acts = false) (h2 : ∀ c w, e ≠ .touch 0 c w) :
    ¬ x.Works i := by
  rintro ⟨e', h, -, h3 | ⟨c, w, rfl⟩⟩
  · cases he.symm.trans h; cases h1.symm.trans h3
  · exact h2 _ _ (Option.some.inj (he.symm.trans h))

variable (hp : p.Accepted) (hs : Selected p.text hw)
include hp hs

theorem Stage.idle (S : Solo x hw) {s : ThreadStage} (hn : n ≤ m)
    (h : ∀ k e, n ≤ k → k < m → x.event k = some e → ¬ e.Of 0) (A : Stage p x n s) : Stage p x m s := by
  refine ⟨A.1.idle hp hs S hn h, fun t ht => ?_⟩
  obtain ⟨z, len, M0, M, tr, J, h1⟩ := A.2 t ht
  refine ⟨z, len, M0, M, tr, J.still S hn fun k h1 h2 => ?_, ?_⟩
  · cases he : x.event k with
    | none => exact ⟨.of_none he, fun _ h => by cases h⟩
    | some e =>
      exact ⟨.of_other he (h k e h1 h2 he), fun q h' => h k e h1 h2 he (by cases h'; exact .inl ⟨rfl, rfl⟩)⟩
  · rw [work_idle hn fun k h2 h3 h4 => by
      obtain ⟨e, h5, h6⟩ := h4.of
      exact h k e h2 h3 h5 h6]
    exact h1

theorem Stage.ran (R : Ran p hw t0 x) {t t' : TCtl} (A : Stage p x n (.run t))
    (h : ThreadRan x (elaborateText p.text) hw 0 n t t') : Stage p x n (.run t') := by
  refine ⟨A.1.ran hp hs R h, ?_⟩
  rintro _ ⟨⟩
  obtain ⟨z, len, M0, M, tr, J, h1⟩ := A.2 t rfl
  obtain ⟨M', ev, J'⟩ := J.ran hp R h
  obtain ⟨h2, _, _, _, _, _, _, rfl⟩ := h
  refine ⟨z, _, M0, M', _, J', ?_⟩
  rw [h2] at h1
  show _ + 2 ≤ 3 * (len + 1)
  rw [Nat.mul_succ]
  exact Nat.add_le_add h1 (Nat.le_succ 2)

theorem Stage.go (R : Ran p hw t0 x) (S : Solo x hw) {s s' : ThreadStage} {e : Ev} (he : x.event n = some e)
    (A : Stage p x n s) (h : ThreadGo x (elaborateText p.text) hw 0 n s e s') : Stage p x (n + 1) s' := by
  have A' := (A.1.go hp hs R S he h).1
  refine ⟨A', ?_⟩
  have rest : ∀ {t t' : TCtl}, s = .run t → Ev.Calm e → (∀ q, e ≠ .ask 0 q) → t'.pc = t.pc → t'.reg = t.reg →
      t'.msg = t.msg → t'.cap = t.cap → (∀ z, x.work z (n + 1) + dueEvents t'.owed ≤ x.work z n + dueEvents t.owed) →
      Paced p x (n + 1) t' := fun h1 h2 h3 h4 h5 h6 h7 h8 => by
    obtain ⟨z, len, M0, M, tr, J, h9⟩ := A.2 _ h1
    exact ⟨z, len, M0, M, tr, (J.calm S he h2 h3).same h4 h5 h6 h7, Nat.le_trans (h8 z) h9⟩
  have anew : ∀ {t' : TCtl}, x.Down n → RestartTCtlOk (elaborateText p.text) 0 t' → Paced p x (n + 1) t' :=
    fun h1 h2 => by
      obtain ⟨M0, J⟩ := Joined.fresh hp h2 (.inr h1) A'.tidy
      refine ⟨_, 0, M0, M0, [], J, ?_⟩
      rw [work_before (Nat.le_refl _), show _ = none from h2.elim (fun h => h.2.2.2) fun h => by rw [h]; rfl]
      exact Nat.le_refl 0
  cases h with
  | answer _ m =>
    rintro t ⟨⟩
    exact rest rfl trivial (fun _ h => by cases h) rfl rfl rfl rfl fun z => by
      rw [work_rest (works_not he rfl nofun)]
  | crash _ t' h1 => rintro _ ⟨⟩; exact anew (.inl he) h1.1
  | crashWarm _ t' h1 => rintro _ ⟨⟩; exact anew (.inr he) h1.1
  | tick t q h1 h2 =>
    rintro _ ⟨⟩
    refine rest rfl trivial (fun _ h => by cases h) rfl rfl rfl rfl fun z => ?_
    rw [h1, dueEvents, dueEvents, h2]
    exact Nat.add_le_add_right work_succ_le 1
  | touch t q h1 h2 =>
    rintro _ ⟨⟩
    refine rest rfl trivial (fun _ h => by cases h) rfl rfl rfl rfl fun z => ?_
    rw [h1, dueEvents, dueEvents, h2]
    exact work_succ_le
  | spec t =>
    rintro _ ⟨⟩
    exact rest rfl trivial (fun _ h => by cases h) rfl rfl rfl rfl fun z => by
      rw [work_rest (works_not he rfl nofun)]
  | overTick => exact fun _ h => by cases h
  | overTouch => exact fun _ h => by cases h
  | stop => exact fun _ h => by cases h
  | emit t u ins e dm h1 h2 h3 h4 =>
    rintro _ ⟨⟩
    obtain ⟨z, len, M0, M, tr, J, h5⟩ := A.2 t rfl
    obtain ⟨⟨M', ev', J'⟩, -⟩ := J.emit hp S he h2 h3
    refine ⟨z, _, M0, M', _, J'.same rfl rfl rfl rfl, ?_⟩
    rw [h1] at h5
    replace h5 : x.work z n ≤ 3 * len := h5
    show _ + 2 ≤ 3 * (len + 1)
    rw [Nat.mul_succ]
    show _ ≤ 3 * len + 1 + 2
    exact Nat.add_le_add_right (Nat.le_trans work_succ_le (Nat.add_le_add_right h5 1)) 2
  | resetDev | glitch | glitchPc | undSet => rcases S.ev _ _ he with h | h | h <;> cases h

/-- Where the program context stands at the end of an execution in which it has not ended. -/
theorem Ran.paced (R : Ran p hw t0 x) (hn : x.NotEnded 0) : ∃ evs u, x.EventsOf 0 evs ∧ Paced p x x.size u ∧
    ∀ {y : Execution}, Axiomatic.Carries x y x.size → ∀ rest, Thread y (elaborateText p.text) hw 0 u rest →
      Thread y (elaborateText p.text) hw 0 (t0 0) (evs ++ rest) := by
  have S := R.solo hp hs
  obtain ⟨evs, h1, h2, -⟩ := R.thread (hp.calm hs).main
  obtain ⟨u, h3, h4⟩ := h2.comes (P := Stage p x) R.wf (fun n m s h1 _ h2 h3 => h3.idle hp hs S h1 h2)
    (fun m t t₁ _ h3 h4 => h3.ran hp hs R h4) (fun i e s s' h1 _ h2 h3 => h2.go hp hs R S h1 h3) h1 hn
    ⟨⟨fun f hf => absurd hf (Nat.not_lt_zero f), rfl, ⟨0, Nat.le_refl 0, .inl rfl, fun k _ h =>
      absurd h (Nat.not_lt_zero k)⟩, fun t ht => by
        cases ht; exact Joined.new hp (R.start 0) (.inl rfl) fun f hf => absurd hf (Nat.not_lt_zero f),
      fun t ht => by cases ht; exact Open.new (R.start 0)⟩, fun t ht => by
        cases ht
        obtain ⟨M0, J⟩ := Joined.fresh hp (R.start 0) (.inl rfl) fun f hf => absurd hf (Nat.not_lt_zero f)
        refine ⟨0, 0, M0, M0, [], J, ?_⟩
        rw [show (t0 0).owed = none from (R.start 0).elim (fun h => h.2.2.2) fun h => by rw [h]; rfl]
        exact Nat.le_refl 0⟩
  exact ⟨evs, u, h1, h3.2 u rfl, h4⟩

end Gabbro.Core.Lang.M0a
