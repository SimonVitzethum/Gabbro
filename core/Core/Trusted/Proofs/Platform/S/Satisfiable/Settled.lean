module

public import Core.Trusted.Proofs.Platform.S.Stalls

/-
  A run of machine S whose one thread has ended goes on for ever, fairly: its buffer empties, and then nothing happens
  (`ends_for_ever`).
-/

@[expose] public section

namespace Gabbro.Core.S

variable {img : SImage} {os : Os} {hw : SHw} {s s' : SState} {t : Thread} {k : Nat} {tr : STrace}

/-- The state has the one thread `t`. -/
def SState.Only (s : SState) (t : Thread) : Prop := s.threads = fun j => if j = 0 then some t else none

/-- A thread that has ended has no step. -/
theorem ended_not_enabled (ht : s.threads k = some t) (hd : t.done = true) (hs : s.stopping = []) :
    ¬ Enabled img os hw s k := by
  rintro ⟨e, s', h, he⟩
  have one : ∀ u, s.threads k = some u → u.done = false → False := fun u hu h => by
    cases hu.symm.trans ht
    rw [hd] at h
    cases h
  cases h <;> first | (cases he; done) | (injection he with he; subst he)
  case exec h1 h2 _ _ _ _ _ _ _ _ => exact one _ h1 h2
  case call h1 h2 _ _ _ _ _ _ _ _ _ _ => exact one _ h1 h2
  case flush h1 h2 _ _ _ _ => exact one _ h1 h2
  case trap h1 h2 _ _ _ _ => exact one _ h1 h2
  case wait h1 h2 _ _ _ _ => exact one _ h1 h2
  case splitTrap h1 h2 _ _ _ _ _ _ => exact one _ h1 h2
  case udTrap h1 h2 _ _ _ => exact one _ h1 h2
  case stopNow h1 _ _ => rw [hs] at h1; cases h1
  case memTrap h1 h2 _ _ _ _ _ => exact one _ h1 h2
  case miss h1 h2 _ _ _ => exact one _ h1 h2

/-- The buffer of the one thread empties. -/
theorem empties : ∀ (l : List Pending) {t : Thread} {s : SState}, t.buf = l → s.Only t →
    ∃ tr s' t', SRun img os hw s tr s' ∧ (∀ q ∈ tr, ∃ p, q.2 = .drain 0 p) ∧ s'.Only t' ∧ t'.buf = [] ∧
      t'.done = t.done ∧ s'.stopping = s.stopping ∧ s'.flushing = s.flushing
  | [], t, s, hb, h => ⟨[], s, t, .nil _, nofun, h, hb, rfl, rfl, rfl⟩
  | p :: rest, t, s, hb, h => by
    have ht : s.threads 0 = some t := by rw [h]; rfl
    obtain ⟨s₁, hs, h0, e1, e2⟩ : ∃ s₁, SStep img.code os hw s (.drain 0 p) s₁ ∧ s₁.Only { t with buf := rest } ∧
        s₁.stopping = s.stopping ∧ s₁.flushing = s.flushing := by
      refine ⟨_, .drain ht hb, funext fun j => ?_, rfl, rfl⟩
      by_cases hj : j = 0
      · exact (if_pos hj).trans (if_pos hj).symm
      · exact ((if_neg hj).trans ((congrFun h j).trans (if_neg hj))).trans (if_neg hj).symm
    obtain ⟨tr, s', t', h1, h2, h3, h4, h5, h6, h7⟩ := empties rest rfl h0
    exact ⟨_, s', t', .cons hs h1, List.forall_mem_cons.mpr ⟨⟨p, rfl⟩, h2⟩, h3, h4, h5, h6.trans e1, h7.trans e2⟩

/-- Where the one thread has ended with an empty buffer and no flush under way, the run goes on for ever, fairly, and
    nothing happens any more. -/
theorem ends_for_ever (hr : SRun img os hw (SState.start os) tr s) (hq : ∀ p ∈ tr, p.2.quiet) (h : s.Only t)
    (hd : t.done = true) (hbuf : t.buf = []) (hs : s.stopping = []) (hf : ∀ m, (idleState tr s m).flushing = []) :
    InfRun img os hw (idleState tr s) (idleEvent tr) ∧ Fair img os hw (idleState tr s) (idleEvent tr) := by
  have hafter := fun m (h : tr.length ≤ m) => idle_after tr s h
  refine ⟨⟨idleState_zero hr, idle_steps hr, fun n => ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩
  · intro i s' party a v h
    have h1 : SEv.outside party a v = idleEvent tr i := congrArg Prod.snd (prefixOf_getElem? h)
    have h2 := idle_quiet hq i
    rw [← h1] at h2
    exact absurd h2 id
  · intro i s' party a h
    have h1 : SEv.outsideRead party a = idleEvent tr i := congrArg Prod.snd (prefixOf_getElem? h)
    have h2 := idle_quiet hq i
    rw [← h1] at h2
    exact absurd h2 id
  · intro j hj
    obtain ⟨m, hm, he⟩ := hj tr.length
    rw [(hafter m hm).1] at he
    by_cases h0 : j = 0
    · exact absurd he (ended_not_enabled ((congrFun h j).trans (if_pos h0)) hd hs)
    · exact absurd he (absent_not_enabled ((congrFun h j).trans (if_neg h0)))
  · intro n j u hu hne
    refine ⟨n + tr.length, ⟨0, []⟩, Nat.le_add_right _ _, .inr (.inr (.inr fun t' ht' => ?_))⟩
    rw [(hafter (n + tr.length + 1) (Nat.le_succ_of_le (Nat.le_add_left _ _))).1] at ht'
    replace ht' := (congrFun h j).symm.trans ht'
    by_cases h0 : j = 0
    · cases (if_pos h0).symm.trans ht'
      exact hbuf
    · cases (if_neg h0).symm.trans ht'
  · intro n j a hja
    rw [hf n] at hja
    cases hja

/-- No flush is under way where none was issued and no old state came back. -/
theorem no_flushing {s₀ : SState} (hr : SRun img os hw s₀ tr s) (h0 : s₀.flushing = [])
    (h : ∀ q ∈ tr, (∀ k a, q.2 ≠ .flush k a) ∧ q.2 ≠ .restore) : s.flushing = [] ∧
        ∀ m, (idleState tr s m).flushing = [] := by
  induction hr with
  | nil s => exact ⟨h0, fun _ => h0⟩
  | @cons s₀ s₁ s e rest hs hr ih =>
    have h1 : s₁.flushing = [] := by
      have h2 := h (s₀, e) List.mem_cons_self
      cases hs <;> first
        | exact h0
        | rfl
        | exact absurd rfl (h2.1 _ _)
        | exact absurd rfl h2.2
        | (show List.filter _ _ = []; rw [h0]; rfl)
        | (show List.erase _ _ = []; rw [h0]; rfl)
        | (rename_i hm; rw [h0] at hm; cases hm)
    obtain ⟨h3, h4⟩ := ih h1 fun q hq => h q (List.mem_cons_of_mem _ hq)
    refine ⟨h3, fun m => ?_⟩
    cases m with
    | zero => exact h0
    | succ m =>
      have := h4 m
      unfold idleState at this ⊢
      rw [List.getElem?_cons_succ]
      exact this

end Gabbro.Core.S
