module

public import Core.Lang.M0a.Proofs.B.Open

/-
  `Ran.deeds`: every event of the program context in an execution of its text in B, from any start and with crashes,
  keeps what `Deed` and `Shown` say.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

/-- What holds of the stage of the program context before event `n`. -/
structure Sound (p : Prog) (x : Execution) (n : Nat) (s : ThreadStage) : Prop where
  tidy : x.Tidy n
  flat : x.shapeAt n = 0
  since : ∃ z, Since x z n
  at_ : ∀ t, s = .run t → At p x n t
  open_ : ∀ t, s = .run t → ∃ D K, Open (elaborateText p.text) t D K

variable {x : Execution} {hw : Hw} {p : Prog} {t0 : Ctx → TCtl} {n m z : Nat}

theorem Joined.since {t : TCtl} {len : Nat} {M0 M : Regs} {tr : List Exchange} (J : Joined p x n t z len M0 M tr) :
    Since x z n := ⟨J.cells.start, J.first, J.cells.up⟩

theorem flat_succ (S : Solo x hw) (h : x.shapeAt n = 0) (h' : ∀ e, x.event n = some e → Main x e → Shown e) :
    x.shapeAt (n + 1) = 0 := by
  rw [Execution.shapeAt]
  cases he : x.event n with
  | none => exact h
  | some e =>
    rcases S.ev _ _ he with h1 | h1 | h1
    · have h2 := h' e he h1
      cases h1 with
      | alloc | free | stop =>
        cases h2
        show joinLabel (x.shapeAt n) 0 = 0
        rw [h]; rfl
      | _ => exact h
    · cases h1 with
      | alloc | grant | share =>
        show joinLabel (x.shapeAt n) 0 = 0
        rw [h]; rfl
      | _ => exact h
    · cases h1 <;> exact h

theorem tidy_mono (ht : x.Tidy n) (h : ∀ k, n ≤ k → k < m → ∀ h d sh, x.event k ≠ some (.free 0 h d sh)) : x.Tidy m :=
  fun f h1 h' d sh h2 => by
    rcases Nat.lt_or_ge f n with h3 | h3
    · exact ht f h3 h' d sh h2
    · exact (h f h3 h1 _ _ _ h2).elim

variable (hp : p.Ok) (hs : Selected p.text hw)
include hp hs

theorem Sound.idle (S : Solo x hw) {s : ThreadStage} (hn : n ≤ m)
    (h : ∀ k e, n ≤ k → k < m → x.event k = some e → ¬ e.Of 0) (A : Sound p x n s) : Sound p x m s := by
  have other : ∀ k, n ≤ k → k < m → x.Still k ∧ ∀ q, x.event k ≠ some (.ask 0 q) := fun k h1 h2 => by
    cases he : x.event k with
    | none => exact ⟨.of_none he, fun _ h => by cases h⟩
    | some e => exact ⟨.of_other he (h k e h1 h2 he), fun q h' => h k e h1 h2 he (by cases h'; exact .inl ⟨rfl, rfl⟩)⟩
  refine ⟨tidy_mono A.tidy fun k h1 h2 => (other k h1 h2).1.free, ?_, ?_, fun t ht => ?_, A.open_⟩
  · clear other
    induction m with
    | zero => cases Nat.le_zero.mp hn; exact A.flat
    | succ m ih =>
      rcases Nat.lt_or_eq_of_le hn with h1 | rfl
      · refine flat_succ S (ih (Nat.le_of_lt_succ h1) fun k e h2 h3 => h k e h2 (Nat.lt_succ_of_lt h3)) fun e he h2 =>
          ?_
        refine (h m e (Nat.le_of_lt_succ h1) (Nat.lt_succ_self m) he (.inl ?_)).elim
        cases h2 <;> exact ⟨rfl, rfl⟩
      · exact A.flat
  · obtain ⟨z, h1, h2, h3⟩ := A.since
    refine ⟨z, Nat.le_trans h1 hn, h2, fun k h4 h5 => ?_⟩
    rcases Nat.lt_or_ge k n with h6 | h6
    · exact h3 k h4 h6
    · exact (other k h6 h5).1.up
  · obtain ⟨z, len, M0, M, tr, J⟩ := A.at_ t ht
    exact ⟨z, len, M0, M, tr, J.still S hn other⟩

theorem Sound.ran (R : Ran p hw t0 x) {t t' : TCtl} (A : Sound p x n (.run t))
    (h : ThreadRan x (elaborateText p.text) hw 0 n t t') : Sound p x n (.run t') := by
  refine ⟨A.tidy, A.flat, A.since, ?_, ?_⟩
  · rintro _ ⟨⟩
    obtain ⟨z, len, M0, M, tr, J⟩ := A.at_ t rfl
    obtain ⟨M', ev, h⟩ := J.ran hp R h
    exact ⟨_, _, _, _, _, h⟩
  · rintro _ ⟨⟩
    obtain ⟨D, K, O⟩ := A.open_ t rfl
    exact O.ran hp (fun i c m h => (R.msgs i c m h).1) h

/-- An event keeps the stage sound, and is as `Deed` and `Shown` say. -/
theorem Sound.go (R : Ran p hw t0 x) (S : Solo x hw) {s s' : ThreadStage} {e : Ev} (he : x.event n = some e)
    (A : Sound p x n s) (h : ThreadGo x (elaborateText p.text) hw 0 n s e s') :
    Sound p x (n + 1) s' ∧ (¬ x.Down n → Shown e ∧ ∃ z, Since x z n ∧ Deed p x z n e) := by
  obtain ⟨z0, Z⟩ := A.since
  have since : ¬ x.Down n → ∃ z, Since x z (n + 1) := fun h' =>
    ⟨z0, Nat.le_succ_of_le Z.le, Z.first, fun k h1 h2 => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | rfl
      · exact Z.up k h1 h3
      · exact h'⟩
  have tidy : (∀ h d sh, e ≠ .free 0 h d sh) → x.Tidy (n + 1) := fun h' =>
    tidy_mono A.tidy fun k h1 h2 h d sh h3 => by
      cases Nat.le_antisymm h1 (Nat.le_of_lt_succ h2)
      exact h' h d sh (Option.some.inj (he.symm.trans h3))
  have flat : (Main x e → Shown e) → x.shapeAt (n + 1) = 0 := fun h => flat_succ S A.flat fun e' h1 h2 => by
    cases he.symm.trans h1; exact h h2
  -- an event that leaves the control as it is
  have plain : ∀ {t t' : TCtl}, s = .run t → Ev.Calm e → (∀ q, e ≠ .ask 0 q) → (∀ h d sh, e ≠ .free 0 h d sh) →
      Shown e → (∀ z, Deed p x z n e) → t'.pc = t.pc → t'.reg = t.reg → t'.msg = t.msg → t'.cap = t.cap →
      t'.lab = t.lab → t'.capLab = t.capLab → t'.msgLab = t.msgLab → t'.ctl = t.ctl →
      Sound p x (n + 1) (.run t') ∧ (¬ x.Down n → Shown e ∧ ∃ z, Since x z n ∧ Deed p x z n e) := by
    intro t t' hst h1 h2 h3 h4 h5 e1 e2 e3 e4 e5 e6 e7 e8
    refine ⟨⟨tidy h3, flat fun _ => h4, since (still_calm he h1).up, ?_, ?_⟩, fun _ => ⟨h4, z0, Z, h5 z0⟩⟩
    · rintro _ ⟨⟩
      obtain ⟨z, len, M0, M, tr, J⟩ := A.at_ t hst
      exact ⟨z, len, M0, M, tr, (J.calm S he h1 h2).same e1 e2 e3 e4⟩
    · rintro _ ⟨⟩
      obtain ⟨D, K, O⟩ := A.open_ t hst
      exact ⟨D, K, O.same e1 e5 e6 e7 e3 e8⟩
  -- a new start
  have anew : ∀ {t' : TCtl}, x.Down n → (∀ h d sh, e ≠ .free 0 h d sh) → (Main x e → Shown e) →
      RestartTCtlOk (elaborateText p.text) 0 t' → Sound p x (n + 1) (.run t') ∧
        (¬ x.Down n → Shown e ∧ ∃ z, Since x z n ∧ Deed p x z n e) := fun h1 h2 h3 h4 => by
    refine ⟨⟨tidy h2, flat h3, ⟨n + 1, Nat.le_refl _, .inr h1, fun k h5 h6 => absurd h6 (Nat.not_lt.mpr h5)⟩, ?_, ?_⟩,
      fun h => absurd h1 h⟩
    · rintro _ ⟨⟩; exact Joined.new hp h4 (.inr h1) (tidy h2)
    · rintro _ ⟨⟩; exact Open.new h4
  -- an event after the end
  have after : ∀ {c d : Nat} {tk : Touch}, s' = .over c d tk → ¬ x.Down n → (∀ h d sh, e ≠ .free 0 h d sh) → Shown e →
      (∃ z, Since x z n ∧ Deed p x z n e) → Sound p x (n + 1) s' ∧
        (¬ x.Down n → Shown e ∧ ∃ z, Since x z n ∧ Deed p x z n e) := fun h1 h2 h3 h4 h5 => by
    subst h1
    exact ⟨⟨tidy h3, flat fun _ => h4, since h2, fun _ h => (by cases h), fun _ h => (by cases h)⟩, fun _ => ⟨h4, h5⟩⟩
  cases h with
  | answer _ m =>
    cases s with
    | run t =>
      exact plain rfl trivial (fun _ h => by cases h) (fun _ _ _ h => by cases h) trivial (fun _ => trivial) rfl rfl rfl
        rfl rfl rfl rfl rfl
    | over c d tk =>
      exact after rfl (S.not_down he rfl) (fun _ _ _ h => by cases h) trivial ⟨z0, Z, trivial⟩
  | crash _ t' h1 =>
    exact anew (.inl he) (fun _ _ _ h => by cases h) (fun h => by cases h) h1.1
  | crashWarm _ t' h1 =>
    exact anew (.inr he) (fun _ _ _ h => by cases h) (fun h => by cases h) h1.1
  | tick t q h1 h2 =>
    exact plain rfl trivial (fun _ h => by cases h) (fun _ _ _ h => by cases h) trivial (fun _ => trivial) rfl rfl rfl
      rfl rfl rfl rfl rfl
  | touch t q h1 h2 =>
    exact plain rfl trivial (fun _ h => by cases h) (fun _ _ _ h => by cases h) trivial (fun _ => trivial) rfl rfl rfl
      rfl rfl rfl rfl rfl
  | spec t =>
    exact plain rfl trivial (fun _ h => by cases h) (fun _ _ _ h => by cases h) trivial (fun _ => trivial) rfl rfl rfl
      rfl rfl rfl rfl rfl
  | overTick => exact after rfl (S.not_down he rfl) (fun _ _ _ h => by cases h) trivial ⟨z0, Z, trivial⟩
  | overTouch => exact after rfl (S.not_down he rfl) (fun _ _ _ h => by cases h) trivial ⟨z0, Z, trivial⟩
  | stop t dm h1 h2 h3 =>
    obtain ⟨z, len, M0, M, tr, J⟩ := A.at_ t rfl
    obtain ⟨D, K, O⟩ := A.open_ t rfl
    obtain ⟨h4, -⟩ := J.stand hp (s := .stop) h2
    exact after rfl (S.not_down he rfl) (fun _ _ _ h => by cases h) O.join.zero ⟨z, J.since, fun a b m g h5 h6 h7 =>
      J.cells.ended S h4.2 h5 h6 h7⟩
  | emit t u ins e dm h1 h2 h3 h4 =>
    obtain ⟨z, len, M0, M, tr, J⟩ := A.at_ t rfl
    obtain ⟨D, K, O⟩ := A.open_ t rfl
    obtain ⟨⟨len', M', ev', J'⟩, h6⟩ := J.emit hp S he h2 h3
    obtain ⟨O', h7⟩ := O.emit hp S he h2 h3 h6 A.tidy A.flat
    refine ⟨⟨J'.cells.tidy, flat fun _ => h7, ⟨z, J'.since⟩, ?_, ?_⟩, fun _ => ⟨h7, z, J.since, h6⟩⟩
    · rintro _ ⟨⟩; exact ⟨z, len', M0, M', _, J'.same rfl rfl rfl rfl⟩
    · rintro _ ⟨⟩; exact ⟨_, _, O'.same rfl rfl rfl rfl rfl rfl⟩
  | resetDev | glitch | glitchPc | undSet => rcases S.ev _ _ he with h | h | h <;> cases h

/-- Every event of the program context, in the start it belongs to, reaches only cells of the context in use, asks for
    no more memory than the program declares, speaks as the program does, holds its clause, ends without a cell, and
    shows nothing but public data. -/
theorem Ran.deeds (R : Ran p hw t0 x) {i : Nat} {e : Ev} (he : x.event i = some e) (hc : e.ctx = 0)
    (hh : e.ofHw = false) : Shown e ∧ (∃ z, Since x z i ∧ Deed p x z i e) ∧ x.Tidy (i + 1) := by
  have S := R.solo hp hs
  obtain ⟨evs, h1, h2, -⟩ := R.thread (hp.calm hs).main
  obtain ⟨s, s', h3, h4⟩ := h2.walk (P := Sound p x) R.wf (fun n m s h1 _ h2 h3 => h3.idle hp hs S h1 h2)
    (fun m t t₁ _ h3 h4 => h3.ran hp hs R h4) (fun i e s s' h1 _ h2 h3 => (h2.go hp hs R S h1 h3).1) h1
    ⟨fun f hf => absurd hf (Nat.not_lt_zero f), rfl, ⟨0, Nat.le_refl 0, .inl rfl, fun k _ h =>
      absurd h (Nat.not_lt_zero k)⟩, fun t ht => by
        cases ht; exact Joined.new hp (R.start 0) (.inl rfl) fun f hf => absurd hf (Nat.not_lt_zero f),
      fun t ht => by cases ht; exact Open.new (R.start 0)⟩ he (.inl ⟨hc, hh⟩)
  obtain ⟨h5, h6⟩ := h3.go hp hs R S he h4
  obtain ⟨h7, h8⟩ := h6 (S.not_down he hh)
  exact ⟨h7, h8, h5.tidy⟩

end Gabbro.Core.Lang.M0a
