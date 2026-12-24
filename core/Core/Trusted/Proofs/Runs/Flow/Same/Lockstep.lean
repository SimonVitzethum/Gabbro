module

public import Core.Trusted.Proofs.Runs.Flow.Same.Steps

/-
  Two threads of one context in executions that are the same below its last event stand at the same control there, and
  the last event is the same where the two show the same choices of the environment (`Ev.Alike`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x y : Execution} {code : Code} {hw : Hw} {c : Ctx} {i : Nat}

/-- Two events of the context `c` show the same choices of the environment: whether the context acts, a transient run's
    script, a register fault but for the address it strikes at, an event the context has no part in, and of what an
    instruction does the outcome and the base of an allocation, how stale each word it reads is, what a comparison
    tells, and whether a lock is waited for. -/
structure Ev.Alike (c : Ctx) (e e' : Ev) : Prop where
  acts : e.acts = e'.acts
  touch : ∀ cell w, e = .touch c cell w → ∃ cell' w', e' = .touch c cell' w'
  spec : ∀ pc n cell w sc ds, e = .spec c pc n cell w sc ds → ∃ pc' n' cell' w' ds', e' = .spec c pc' n' cell' w' sc ds'
  glitch : ∀ pc r v h, e = .glitch c pc r v h → ∃ pc', e' = .glitch c pc' r v h
  glitchPc : ∀ pc r v h npc, e = .glitchPc c pc r v h npc → ∃ pc', e' = .glitchPc c pc' r v h npc
  other : e.acts = false → e.timing = false → (∀ pc r v h, e ≠ .glitch c pc r v h) →
    (∀ pc r v h npc, e ≠ .glitchPc c pc r v h npc) → e' = e
  outcome : ∀ p q, allocOutcomeB e = some p → allocOutcomeB e' = some q → p = q
  base : ∀ p q, allocBaseB e = some p → allocBaseB e' = some q → p = q
  reads : ∀ (j : Nat) (p q : (Nat × Bytes) × Option Nat), e.reads[j]? = some p → e'.reads[j]? = some q →
    p.1 = q.1 → p.2 = q.2
  told : ∀ p q, e.told = some p → e'.told = some q → p = q
  taken : ∀ l r, e = .lockAcquire c l r → e' ≠ .lockWait c l
  waited : ∀ l r, e' = .lockAcquire c l r → e ≠ .lockWait c l

theorem Ev.Alike.rfl {e : Ev} : Ev.Alike c e e where
  acts := Eq.refl _
  touch cell w h := ⟨cell, w, h⟩
  spec pc n cell w _ ds h := ⟨pc, n, cell, w, ds, h⟩
  glitch pc _ _ _ h := ⟨pc, h⟩
  glitchPc pc _ _ _ _ h := ⟨pc, h⟩
  other _ _ _ _ := Eq.refl _
  outcome _ _ h h' := Option.some.inj (h.symm.trans h')
  base _ _ h h' := Option.some.inj (h.symm.trans h')
  reads _ _ _ h h' _ := congrArg Prod.snd (Option.some.inj (h.symm.trans h'))
  told _ _ h h' := Option.some.inj (h.symm.trans h')
  taken _ _ h h' := nomatch h.symm.trans h'
  waited _ _ h h' := nomatch h.symm.trans h'

/-- The event of an instruction is an act of its context. -/
theorem Emits.acts {dur : Instr → Nat} {t t' : TCtl} {ins : Instr} {e : Ev} (h : Emits x hw dur c i t ins e t') :
    e.acts = true := by
  cases h <;> exact rfl

/-- One event from one stage does one thing in both. -/
theorem ThreadGo.determined (R : Into x y c i) (hst : hw.stableHw = true) (hfr : (x.free i).isSome = true)
    {s s₁ s₂ : ThreadStage} {e e' : Ev} (he : x.event i = some e) (he' : y.event i = some e') (A : Ev.Alike c e e')
    (h : ThreadGo x code hw c i s e s₁) (h' : ThreadGo y code hw c i s e' s₂) : e = e' ∧ s₁ = s₂ := by
  have hown : e.ofHw = false := by
    obtain ⟨e₀, h1, -, h2⟩ := R.ox
    cases h1.symm.trans he
    exact h2
  have vw := fun (t : TCtl) ins => R.view t (Nat.le_refl i) ins
  have tc := fun (t t' : TCtl) ins => R.touchOf t t' (Nat.le_refl i) ins
  have ua := fun cell => R.uarchAt (Nat.le_refl i) cell
  cases h with
  | answer _ m =>
    cases A.other rfl rfl (fun _ _ _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
    cases h' with
    | answer => exact ⟨rfl, rfl⟩
    | emit _ _ _ _ _ _ _ h => cases h
  | crash => cases hown
  | crashWarm => cases hown
  | resetDev =>
    cases A.other rfl rfl (fun _ _ _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
    cases h' with
    | resetDev => exact ⟨rfl, rfl⟩
    | emit _ _ _ _ _ _ _ h => cases h
  | emit t t' ins e dm h1 h2 h3 h4 =>
    have ha := A.acts
    rw [h3.acts] at ha
    cases h' with
    | emit _ _ _ _ _ _ h2' h3' h4' =>
      cases h2.symm.trans h2'
      cases R.domain h4 h4'
      simp only [vw, ua] at h3'
      obtain ⟨rfl, rfl⟩ := Emits.determined R he he' h3 h3' A.outcome A.base A.reads A.told A.taken A.waited
      refine ⟨rfl, ?_⟩
      simp only [vw, ua, tc]
    | tick _ p h1' => cases h1.symm.trans h1'
    | stop _ _ _ h2' => cases h2.symm.trans h2'; cases h3
    | _ => cases ha
  | tick t p h1 h2 =>
    have ha := A.acts
    cases h' with
    | emit _ _ _ _ _ h1' => cases h1.symm.trans h1'
    | stop _ _ h1' => cases h1.symm.trans h1'
    | tick _ p' h1' => cases h1.symm.trans h1'; exact ⟨rfl, rfl⟩
    | _ => cases ha
  | touch t p h1 h2 =>
    obtain ⟨cell', w', rfl⟩ := A.touch _ _ rfl
    generalize hg : Ev.touch c cell' w' = e' at h'
    cases h' with
    | touch _ p' h1' => cases hg; cases h1.symm.trans h1'; rw [ua]; exact ⟨rfl, rfl⟩
    | emit _ _ _ _ _ _ _ h => subst hg; cases h
    | _ => cases hg
  | spec t pc n w ds sc dm h1 h2 h3 h4 =>
    obtain ⟨pc', n', cell', w', ds', rfl⟩ := A.spec _ _ _ _ _ _ rfl
    generalize hg : Ev.spec c pc' n' cell' w' sc ds' = e' at h'
    cases h' with
    | spec _ _ _ _ _ _ dm' h1' h2' h3' h4' =>
      cases hg
      cases R.domain h2 h2'
      subst h3 h3'
      rcases h4 with h4 | h4
      · rcases h4' with h4' | h4'
        · rw [ua] at h4'
          obtain ⟨rfl, rfl, rfl⟩ := TransientB.determined R hfr h4 ⟨rfl, rfl, rfl, rfl⟩ h4'
          exact ⟨rfl, rfl⟩
        · rw [hst] at h4'; cases h4'
      · rw [hst] at h4; cases h4
    | emit _ _ _ _ _ _ _ h => subst hg; cases h
    | _ => cases hg
  | stop t dm h1 h2 h3 =>
    have ha := A.acts
    cases h' with
    | emit _ _ _ _ _ _ h2' h3' => cases h2.symm.trans h2'; cases h3'
    | tick _ p h1' => cases h1.symm.trans h1'
    | stop _ dm' _ _ h3' => cases R.domain h3 h3'; rw [vw, ua, tc]; exact ⟨rfl, rfl⟩
    | _ => cases ha
  | glitch t r v h h1 =>
    obtain ⟨pc', rfl⟩ := A.glitch _ _ _ _ rfl
    generalize hg : Ev.glitch c pc' r v h = e' at h'
    cases h' with
    | glitch => cases hg; exact ⟨rfl, rfl⟩
    | emit _ _ _ _ _ _ _ h => subst hg; cases h
    | _ => cases hg
  | glitchPc t r v h npc h1 =>
    obtain ⟨pc', rfl⟩ := A.glitchPc _ _ _ _ _ rfl
    generalize hg : Ev.glitchPc c pc' r v h npc = e' at h'
    cases h' with
    | glitchPc => cases hg; exact ⟨rfl, rfl⟩
    | emit _ _ _ _ _ _ _ h => subst hg; cases h
    | _ => cases hg
  | undSet t r v h npc h1 =>
    have hg := A.other rfl rfl (fun _ _ _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
    cases h' with
    | undSet => cases hg; exact ⟨rfl, rfl⟩
    | emit _ _ _ _ _ _ _ h => subst hg; cases h
    | _ => cases hg
  | overTick cell d tk =>
    have ha := A.acts
    cases h' with
    | overTick => exact ⟨rfl, rfl⟩
    | _ => cases ha
  | overTouch cell d tk =>
    obtain ⟨cell', w', rfl⟩ := A.touch _ _ rfl
    generalize hg : Ev.touch c cell' w' = e' at h'
    cases h' with
    | overTouch => cases hg; rw [ua]; exact ⟨rfl, rfl⟩
    | _ => cases hg

/-- An instruction without an event does one thing in both. -/
theorem ThreadRan.determined (R : Into x y c i) {t t₁ t₂ : TCtl} (h : ThreadRan x code hw c i t t₁)
    (h' : ThreadRan y code hw c i t t₂) : t₁ = t₂ := by
  obtain ⟨-, ins, u, dm, h1, h2, h3, rfl⟩ := h
  obtain ⟨-, ins', u', dm', h1', h2', h3', rfl⟩ := h'
  cases h1.symm.trans h1'
  cases R.domain h3 h3'
  cases h2.determined R.sx.irr (R.symm.silent h2' h2.atTick)
  rw [R.view t (Nat.le_refl i), R.touchOf t u (Nat.le_refl i), R.uarchAt (Nat.le_refl i)]

/-- The event starts its context again: a crash, a warm restart or a partial reset. -/
def Ev.isRestart (c : Ctx) (e : Ev) : Prop := e = .crash ∨ e = .crashWarm ∨ e = .resetDev c

/-- After an instruction without an event, an event that is no answer and no restart is its tick. -/
theorem ThreadRan.tick {m j : Nat} {t t₁ : TCtl} {h : Ev} {s : ThreadStage} (hh : ¬ h.isAnswer) (hr : ¬ h.isRestart c)
    (H : ThreadRan x code hw c m t t₁) (H' : ThreadGo x code hw c j (.run t₁) h s) : ∃ d rd, h = .tick c d rd := by
  obtain ⟨-, ins, u, dm, -, -, -, rfl⟩ := H
  cases H' with
  | answer _ m => exact (hh ⟨_, _, rfl⟩).elim
  | crash => exact (hr (Or.inl rfl)).elim
  | crashWarm => exact (hr (Or.inr (Or.inl rfl))).elim
  | resetDev => exact (hr (Or.inr (Or.inr rfl))).elim
  | tick => exact ⟨_, _, rfl⟩
  | touch _ p h1 h2 => cases h1; cases h2
  | emit _ _ _ _ _ h1 => cases h1
  | spec _ _ _ _ _ _ _ h1 => cases h1
  | stop _ _ h1 => cases h1
  | glitch _ _ _ _ h1 => cases h1
  | glitchPc _ _ _ _ _ h1 => cases h1
  | undSet _ _ _ _ _ h1 => cases h1

/-- A context does not act by an event from a control from which it runs an instruction without one. -/
theorem ThreadRan.clash {m j : Nat} {t t₁ : TCtl} {h : Ev} {s : ThreadStage} (H : ThreadRan x code hw c m t t₁)
    (H' : ThreadGo y code hw c j (.run t) h s) : h.acts = false := by
  obtain ⟨h0, ins, u, dm, h1, h2, -, -⟩ := H
  cases H' with
  | emit _ _ _ _ _ _ h1' h3 => cases h1.symm.trans h1'; cases h2 <;> cases h3
  | stop _ _ _ h1' => cases h1.symm.trans h1'; cases h2
  | tick _ _ h1' => cases h0.symm.trans h1'
  | _ => exact rfl

end Gabbro.Core.Axiomatic
