module

public import Core.Trusted.Proofs.Ideal.Later.Carry
public import Core.Trusted.Proofs.Ideal.Settles
public import Core.Trusted.Proofs.Runs.Flow.Same.Steps

/-
  A context of an execution of B follows the code in every execution that agrees with it below its end, and there it
  can go on from the control it has come to (`Thread.pays`), which it reaches by its events (`Passes`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx}

/-- A context comes from a stage over its events to a control. -/
inductive Passes (x : Execution) (code : Code) (hw : Hw) (c : Ctx) : ThreadStage → List (Nat × Ev) → TCtl → Prop where
  | here (t : TCtl) : Passes x code hw c (.run t) [] t
  | ran (t t₁ u : TCtl) (evs : List (Nat × Ev)) : ThreadRan x code hw c (nextIndex x evs) t t₁ →
      Passes x code hw c (.run t₁) evs u → Passes x code hw c (.run t) evs u
  | go (s s' : ThreadStage) (i : Nat) (e : Ev) (evs : List (Nat × Ev)) (u : TCtl) : ThreadGo x code hw c i s e s' →
      Passes x code hw c s' evs u → Passes x code hw c s ((i, e) :: evs) u

/-- What follows the end of a context before it restarts, one event at a time. -/
theorem Passes.over {cell d : Nat} {tk : Touch} {evs rest : List (Nat × Ev)} {u : TCtl}
    (h : ∀ p ∈ evs, (∃ m, p.2 = .recv c m) ∨ p.2 = .tick c d false ∨
      p.2 = .touch c cell (hw.touch (x.uarchAt p.1 cell) .stop tk))
    (hr : Passes x code hw c (.over cell d tk) rest u) : Passes x code hw c (.over cell d tk) (evs ++ rest) u := by
  induction evs with
  | nil => exact hr
  | cons p evs ih =>
    refine .go _ _ p.1 p.2 _ _ ?_ (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
    rcases h p List.mem_cons_self with ⟨m, h1⟩ | h1 | h1 <;> rw [h1]
    · exact .answer _ m
    · exact .overTick _ _ _
    · exact .overTouch _ _ _

/-- In every execution that agrees with `x` below its end the context follows the code as in `x`; and it has ended, or
    it has come to a control from which it can go on there. -/
def Pays (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (t : TCtl) (evs : List (Nat × Ev)) : Prop :=
  (∀ {y : Execution}, Carries x y x.size → Thread y code hw c t evs) ∧ (StoppedIn c evs ∨
    ∃ t', Passes x code hw c (.run t) evs t' ∧ ∀ {y : Execution}, Carries x y x.size → ∀ rest,
      Thread y code hw c t' rest → Thread y code hw c t (evs ++ rest))

theorem Pays.before {t t1 : TCtl} {evs : List (Nat × Ev)} (pre : List (Nat × Ev))
    (h : ∀ {y : Execution}, Carries x y x.size → ∀ rest, Thread y code hw c t1 rest →
      Thread y code hw c t (pre ++ rest))
    (hp : ∀ u, Passes x code hw c (.run t1) evs u → Passes x code hw c (.run t) (pre ++ evs) u)
    (h1 : Pays x code hw c t1 evs) : Pays x code hw c t (pre ++ evs) := by
  refine ⟨fun L => h L _ (h1.1 L), ?_⟩
  rcases h1.2 with h2 | ⟨t', h3, h2⟩
  · exact Or.inl (h2.append pre)
  · exact Or.inr ⟨t', hp _ h3, fun L rest h3 => by rw [List.append_assoc]; exact h L _ (h2 L rest h3)⟩

theorem Ended.quiet {dm n : Nat} {t : TCtl} {evs : List (Nat × Ev)} (h : Ended x hw c dm n t evs) :
    ∀ p ∈ evs, p.2 ≠ .crash ∧ p.2 ≠ .crashWarm ∧ ∀ d, p.2 ≠ .resetDev d := by
  intro p hp
  rcases h.1 p hp with ⟨m, h1⟩ | h1 | h1 <;> rw [h1] <;>
    exact ⟨fun h2 => (by cases h2), fun h2 => (by cases h2), fun d h2 => (by cases h2)⟩

theorem Thread.pays {t : TCtl} {evs : List (Nat × Ev)} (h : Thread x code hw c t evs)
    (hn : ∀ p ∈ evs, p.1 < x.size) : Pays x code hw c t evs := by
  have cut : ∀ {i k : Nat} {e e' : Ev} {a b : List (Nat × Ev)}, (∀ p ∈ (i, e) :: (a ++ (k, e') :: b), p.1 < x.size) →
      i < x.size ∧ (∀ p ∈ a, p.1 < x.size) ∧ ∀ p ∈ b, p.1 < x.size := fun h =>
    ⟨h _ List.mem_cons_self, fun p hp => h p (List.mem_cons_of_mem _ (List.mem_append_left _ hp)),
      fun p hp => h p (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hp)))⟩
  have join : ∀ (e e' : Nat × Ev) (a b : List (Nat × Ev)), e :: (a ++ e' :: b) = (e :: (a ++ [e'])) ++ b := by
    intro e e' a b
    rw [List.cons_append, List.append_assoc]
    rfl
  have rest : ∀ {p : Nat × Ev} {evs : List (Nat × Ev)} {P : Prop}, ((∀ q ∈ evs, q.1 < x.size) → P) →
      (∀ q ∈ p :: evs, q.1 < x.size) → P := fun ih hn => ih fun p hp => hn p (List.mem_cons_of_mem _ hp)
  induction h with
  | done t => exact ⟨fun _ => .done t, Or.inr ⟨t, .here t, fun _ _ h => h⟩⟩
  | silent dm w h1 h2 h3 h4 h5 hl h6 ih =>
      rename_i t0 t1 ins evs0
      cases evs0 with
      | nil => exact ⟨fun _ => .done _, Or.inr ⟨t0, .here t0, fun _ _ h => h⟩⟩
      | cons e es =>
          have he : e.1 < x.size := hn _ List.mem_cons_self
          have step : ∀ {y : Execution}, Carries x y x.size → ∀ rest, Thread y code hw c
              { t1 with owed := some ⟨ins, t0.view x e.1 ins, t0.touchOf x e.1 t1 ins, hw.timingCell dm, w, false⟩ }
                (e :: rest) →
              Thread y code hw c t0 (e :: rest) := fun L rest h => by
            rw [← L.view _ (Nat.le_of_lt he), ← L.touchOf _ _ (Nat.le_of_lt he)] at h
            exact .silent dm w h1 h2 (L.silent he h3) (L.domainAt he h4)
              ((L.uarchAt (Nat.le_of_lt he) _).trans h5) (L.lateAt _) h
          obtain ⟨ih1, ih2⟩ := ih hn
          refine ⟨fun L => step L es (ih1 L), ?_⟩
          rcases ih2 with ih | ⟨t', ho, ih⟩
          · exact Or.inl ih
          · exact Or.inr ⟨t', .ran _ _ _ _ ⟨h1, _, _, dm, h2, h3, h4, by rw [h5]⟩ ho,
              fun L rest h => step L _ (ih L rest h)⟩
  | emit dm w h1 h2 h3 h4 h5 _ ih =>
      subst h5
      have hi := hn _ List.mem_cons_self
      exact (rest ih hn).before [_] (fun L _ h => by
        simp only [← L.view _ (Nat.le_of_lt hi), ← L.touchOf _ _ (Nat.le_of_lt hi)] at h3 h
        exact .emit dm _ h1 h2 (L.emits hi h3) (L.domainAt hi h4) (L.uarchAt (Nat.le_of_lt hi) _) h)
        fun _ => .go _ _ _ _ _ _ (.emit _ _ _ _ dm h1 h2 h3 h4)
  | tick h1 h2 _ ih =>
      exact (rest ih hn).before [_] (fun _ _ h => .tick h1 h2 h) fun _ => .go _ _ _ _ _ _ (.tick _ _ h1 h2)
  | touch h1 h2 _ ih =>
      have hi := hn _ List.mem_cons_self
      exact (rest ih hn).before [_] (fun L _ h => by
        rw [← L.uarchAt (Nat.le_of_lt hi)]; exact .touch h1 h2 h) fun _ => .go _ _ _ _ _ _ (.touch _ _ h1 h2)
  | spec dm h1 h2 h3 h4 h5 _ ih =>
      have hi := hn _ List.mem_cons_self
      exact (rest ih hn).before [_] (fun L _ h => .spec dm h1 (L.domainAt hi h2) h3 h4
        (by rw [L.uarchAt (Nat.le_of_lt hi)]
            exact h5.imp (L.transient hi) fun h => ⟨h.1, L.transient hi h.2⟩) h)
        fun _ => .go _ _ _ _ _ _ (.spec _ _ _ _ _ _ dm h1 h2 h3 (h5.imp_right fun h => h.1))
  | stop dm h1 h2 h3 h4 =>
      have hi := hn _ List.mem_cons_self
      exact ⟨fun L => .stop dm h1 h2 (L.domainAt hi h3) (L.ended h4 (Nat.le_of_lt hi) fun p hp =>
        hn p (List.mem_cons_of_mem _ hp)), Or.inl ⟨[], _, _, _, rfl, h4.quiet⟩⟩
  | stopCrash dm h1 h2 h3 h4 h5 _ ih =>
      obtain ⟨hi, ha, hb⟩ := cut hn
      rw [join]
      refine (ih hb).before _ (fun L _ h => ?_) fun _ h => ?_ <;> rw [← join]
      · exact .stopCrash dm h1 h2 (L.domainAt hi h3) (L.ended h4 (Nat.le_of_lt hi) ha) (L.restartsAt h5) h
      · exact .go _ _ _ _ _ _ (.stop _ dm h1 h2 h3) (.over h4.1 (.go _ _ _ _ _ _ (.crash _ _ h5) h))
  | answer _ ih =>
      exact (rest ih hn).before [_] (fun _ _ h => .answer h) fun _ => .go _ _ _ _ _ _ (.answer _ _)
  | crash h1 _ ih =>
      exact (rest ih hn).before [_] (fun L _ h => .crash (L.restartsAt h1) h)
        fun _ => .go _ _ _ _ _ _ (.crash _ _ h1)
  | glitch h1 h2 _ ih =>
      exact (rest ih hn).before [_] (fun _ _ h => .glitch h1 h2 h) fun _ => .go _ _ _ _ _ _ (.glitch _ _ _ _ h2)
  | undSet h1 h2 _ ih =>
      exact (rest ih hn).before [_] (fun _ _ h => .undSet h1 h2 h) fun _ => .go _ _ _ _ _ _ (.undSet _ _ _ _ _ h2)
  | stopResetDev dm h1 h2 h3 h4 _ ih =>
      obtain ⟨hi, ha, hb⟩ := cut hn
      rw [join]
      refine (ih hb).before _ (fun L _ h => ?_) fun _ h => ?_ <;> rw [← join]
      · exact .stopResetDev dm h1 h2 (L.domainAt hi h3) (L.ended h4 (Nat.le_of_lt hi) ha) h
      · exact .go _ _ _ _ _ _ (.stop _ dm h1 h2 h3) (.over h4.1 (.go _ _ _ _ _ _ (.resetDev _) h))
  | resetDev _ ih => exact (rest ih hn).before [_] (fun _ _ h => .resetDev h) fun _ => .go _ _ _ _ _ _ (.resetDev _)
  | crashWarm h1 _ ih =>
      exact (rest ih hn).before [_] (fun L _ h => .crashWarm (L.restartsAt h1) h)
        fun _ => .go _ _ _ _ _ _ (.crashWarm _ _ h1)
  | stopCrashWarm dm h1 h2 h3 h4 h5 _ ih =>
      obtain ⟨hi, ha, hb⟩ := cut hn
      rw [join]
      refine (ih hb).before _ (fun L _ h => ?_) fun _ h => ?_ <;> rw [← join]
      · exact .stopCrashWarm dm h1 h2 (L.domainAt hi h3) (L.ended h4 (Nat.le_of_lt hi) ha) (L.restartsAt h5) h
      · exact .go _ _ _ _ _ _ (.stop _ dm h1 h2 h3) (.over h4.1 (.go _ _ _ _ _ _ (.crashWarm _ _ h5) h))
  | glitchPc h1 h2 h3 _ ih =>
      exact (rest ih hn).before [_] (fun _ _ h => .glitchPc h1 h2 h3 h)
        fun _ => .go _ _ _ _ _ _ (.glitchPc _ _ _ _ _ h2)

end Gabbro.Core.Axiomatic
