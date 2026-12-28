module

public import Core.Trusted.Proofs.Ideal.MoveB.Contexts
public import Core.Lang.M0a.Proofs.B.Alone
public import Core.Lang.M0a.Proofs.B.Kept
public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Both

/-
  The end of a context on B: what follows it before a crash is a tick, a touch and answers (`ThreadAny.past_end`), so
  after all three nothing of the context is left (`Ran.over`). An execution read from a list is a run of B as a
  machine through every beginning of the list (`listed`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

theorem TailAny.sub {hw : Hw} {c : Ctx} {E M : List (Nat × Ev)} (h : TailAny hw c E) (hs : ∀ q ∈ M, q ∈ E) :
    TailAny hw c M :=
  ⟨fun p hp => h.1 p (hs p hp), fun p hp q hq => h.2.1 p (hs p hp) q (hs q hq),
    fun p hp q hq => h.2.2 p (hs p hp) q (hs q hq)⟩

theorem TailAny.no_end {hw : Hw} {c : Ctx} {E : List (Nat × Ev)} (h : TailAny hw c E) {k l : Nat}
    (hm : (k, Ev.endCtx c l) ∈ E) : False := by
  rcases h.1 _ hm with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h

theorem past_cons {hw : Hw} {c : Ctx} {i k l : Nat} {e : Ev} {evs A M : List (Nat × Ev)} {P : Prop}
    (hL : (i, e) :: evs = A ++ (k, Ev.endCtx c l) :: M) (he : ∀ l, e ≠ .endCtx c l)
    (ih : ∀ A', evs = A' ++ (k, Ev.endCtx c l) :: M → P) : P := by
  cases A with
  | nil => cases hL; exact absurd rfl (he _)
  | cons a A => exact ih A (List.cons.inj hL).2

/-- **What follows the end of a context before a crash is a tick, a touch and answers.** -/
theorem ThreadAny.past_end {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {t : TCtl} {L : List (Nat × Ev)}
    (h : ThreadAny x code hw c t L) : ∀ (A : List (Nat × Ev)) {k l : Nat} {M₁ M₂ : List (Nat × Ev)},
      L = A ++ (k, .endCtx c l) :: (M₁ ++ M₂) →
      (∀ q ∈ M₁, q.2 ≠ .crash ∧ q.2 ≠ .crashWarm ∧ q.2 ≠ .resetDev c) → TailAny hw c M₁ := by
  induction h with
  | done => intro A _ _ _ _ hL; cases A <;> cases hL
  | silent _ _ _ _ _ _ _ _ ih => exact ih
  | emit _ _ _ _ _ hE _ _ _ ih =>
      intro A _ _ _ _ hL hM
      exact past_cons (hw := hw) hL (fun _ h => by subst h; cases hE) fun A' h => ih A' h hM
  | tick _ _ _ ih => intro A _ _ _ _ hL hM; exact past_cons (hw := hw) hL nofun fun A' h => ih A' h hM
  | touch _ _ _ _ ih => intro A _ _ _ _ hL hM; exact past_cons (hw := hw) hL nofun fun A' h => ih A' h hM
  | spec _ _ _ _ ih => intro A _ _ _ _ hL hM; exact past_cons (hw := hw) hL nofun fun A' h => ih A' h hM
  | stop _ _ hT =>
      intro A _ _ _ _ hL hM
      cases A with
      | nil => cases hL; exact hT.sub fun q hq => List.mem_append_left _ hq
      | cons a A =>
          exact (hT.no_end (by rw [(List.cons.inj hL).2]; exact List.mem_append_right _ (.head _))).elim
  | stopAgain _ _ hT hr _ ih =>
      intro A k l M₁ M₂ hL hM
      cases A with
      | nil =>
          have hL := (List.cons.inj hL).2
          rcases List.append_eq_append_iff.mp hL with ⟨B, h1, h2⟩ | ⟨B, h1, h2⟩
          · cases B with
            | nil => rw [List.append_nil] at h1; rw [h1]; exact hT
            | cons b B =>
                have h3 := (List.cons.inj h2).1
                have h4 := hM b (by rw [h1]; exact List.mem_append_right _ (.head _))
                rw [← h3] at h4
                rcases hr with ⟨h | h, -⟩ | ⟨h, -⟩
                · exact absurd h h4.1
                · exact absurd h h4.2.1
                · exact absurd h h4.2.2
          · exact hT.sub fun q hq => by rw [h1]; exact List.mem_append_left _ hq
      | cons a A =>
          have hL := (List.cons.inj hL).2
          rcases List.append_eq_append_iff.mp hL with ⟨B, h1, h2⟩ | ⟨B, h1, h2⟩
          · exact past_cons (hw := hw) h2 (fun _ h => by
              rcases hr with ⟨h' | h', -⟩ | ⟨h', -⟩ <;> rw [h'] at h <;> cases h) fun A' h => ih A' h hM
          · cases B with
            | nil =>
                exact past_cons (hw := hw) (A := []) h2.symm (fun _ h => by
                  rcases hr with ⟨h' | h', -⟩ | ⟨h', -⟩ <;> rw [h'] at h <;> cases h) fun A' h => ih A' h hM
            | cons b B =>
                have h3 := (List.cons.inj h2).1
                exact (hT.no_end (by rw [h1, h3]; exact List.mem_append_right _ (.head _))).elim
  | answer _ ih => intro A _ _ _ _ hL hM; exact past_cons (hw := hw) hL nofun fun A' h => ih A' h hM
  | again hr _ ih =>
      intro A _ _ _ _ hL hM
      exact past_cons (hw := hw) hL (fun _ h => by
        rcases hr with ⟨h' | h', -⟩ | ⟨h', -⟩ <;> rw [h'] at h <;> cases h) fun A' h => ih A' h hM
  | glitch _ _ _ ih => intro A _ _ _ _ hL hM; exact past_cons (hw := hw) hL nofun fun A' h => ih A' h hM
  | glitchPc _ _ _ _ ih => intro A _ _ _ _ hL hM; exact past_cons (hw := hw) hL nofun fun A' h => ih A' h hM
  | undSet _ _ _ ih => intro A _ _ _ _ hL hM; exact past_cons (hw := hw) hL nofun fun A' h => ih A' h hM

theorem path_append {M : IdealRun.Impl} {s t v : M.State} {tr tr' : List (M.State × Option M.Label)}
    (h : IdealRun.Path M s tr t) (h' : IdealRun.Path M t tr' v) : IdealRun.Path M s (tr ++ tr') v := by
  induction h with
  | nil => exact h'
  | cons h1 _ ih => exact .cons h1 (ih h')

/-- An execution read from a list is a run of B through every beginning of the list. -/
theorem listed {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)} {x : Execution} (hx : E x) :
    ∀ (L₂ L₁ : List Ev), (∀ i, i < (L₁ ++ L₂).length → x.event i = (L₁ ++ L₂)[i]?) →
      ∃ tr, IdealRun.Path (implB E out dur) L₁ tr (L₁ ++ L₂)
  | [], L₁, _ => ⟨[], by rw [List.append_nil]; exact .nil _⟩
  | e :: L₂, L₁, h => by
      have h' : L₁ ++ e :: L₂ = (L₁ ++ [e]) ++ L₂ := by rw [List.append_assoc]; rfl
      obtain ⟨tr, h1⟩ := listed (out := out) (dur := dur) hx L₂ (L₁ ++ [e]) (by rw [← h']; exact h)
      refine ⟨(L₁, some (e, e.shown out dur L₁)) :: tr, ?_⟩
      rw [h']
      refine .cons ⟨e, x, hx, fun i hi => ?_, rfl, rfl⟩ h1
      rw [h i (by rw [h', List.length_append]; exact Nat.lt_add_right _ hi), h', List.getElem?_append_left hi]

end Gabbro.Core.Axiomatic

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Axiomatic

variable {p : Prog} {hw : Hw} {t0 : Ctx → TCtl} {x : Execution}

/-- **After the end of the one context of a text, its tick and its touch nothing of a context follows.** -/
theorem Ran.over (hp : p.Lone) (hs : Selected p.text hw) (R : Ran p hw t0 x) {k sh cell w d : Nat} {r : Bool}
    (h1 : x.event k = some (.endCtx 0 sh)) (h2 : x.event (k + 1) = some (.tick 0 d r))
    (h3 : x.event (k + 1 + 1) = some (.touch 0 cell w)) {e : Axiomatic.Ev} (h4 : x.event (k + 1 + 1 + 1) = some e) :
    e.ofEnv (Decl.ofText p.text).outside = true := by
  cases hv : e.ofEnv (Decl.ofText p.text).outside with
  | true => rfl
  | false =>
    have hh : e.ofHw = false ∧ (Decl.ofText p.text).outside e.ctx = false := by
      unfold Ev.ofEnv at hv
      split at hv
      all_goals first | cases hv | exact Bool.or_eq_false_iff.mp hv
    have hc : e.ctx = 0 := Classical.byContradiction fun hc => by
      rw [Ran.others hp hs R h4 hh.1 hc] at hh; cases hh.2
    obtain ⟨evs, ⟨g1, g2, g3⟩, hT, -⟩ := R.thread (c := 0) (by rw [← hc]; exact hh.2)
    have lt := fun {i j} (h : Hb x i j) => R.wf.hbForward i j h
    obtain ⟨A, B, rfl⟩ := List.append_of_mem (g1 _ _ h1 (.inl ⟨rfl, rfl⟩))
    have hA := (List.pairwise_append.mp g3).2.2
    have hB := (List.pairwise_cons.mp (List.pairwise_append.mp g3).2.1).1
    have later : ∀ i e', x.event i = some e' → k < i → e'.ctx = 0 → e'.ofHw = false → (i, e') ∈ B := by
      intro i e' h5 h6 h7 h8
      rcases List.mem_append.mp (g1 _ _ h5 (.inl ⟨h7, h8⟩)) with h | h
      · exact absurd (lt (hA _ h _ (.head _))) (Nat.lt_asymm h6)
      · rcases List.mem_cons.mp h with h | h
        · cases h; exact absurd h6 (Nat.lt_irrefl _)
        · exact h
    have hS := (List.pairwise_cons.mp (List.pairwise_append.mp g3).2.1).2
    have m1 := later _ _ h2 (by omega) rfl rfl
    have m2 := later _ _ h3 (by omega) rfl rfl
    obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem (later _ _ h4 (by omega) hc hh.1)
    have early : ∀ i e', (i, e') ∈ B₁ ++ (k + 1 + 1 + 1, e) :: B₂ → i < k + 1 + 1 + 1 → (i, e') ∈ B₁ := by
      intro i e' h5 h6
      rcases List.mem_append.mp h5 with h | h
      · exact h
      · rcases List.mem_cons.mp h with h | h
        · cases h; exact absurd h6 (Nat.lt_irrefl _)
        · exact absurd (lt ((List.pairwise_cons.mp (List.pairwise_append.mp hS).2.1).1 _ h)) (Nat.lt_asymm h6)
    have hM : ∀ q ∈ B₁ ++ [(k + 1 + 1 + 1, e)], q.2 ≠ .crash ∧ q.2 ≠ .crashWarm ∧ q.2 ≠ .resetDev 0 := by
      intro q hq
      rcases List.mem_append.mp hq with h | h
      · have h5 := lt (hB q (List.mem_append_left _ h))
        have h6 := lt ((List.pairwise_append.mp hS).2.2 q h _ (.head _))
        have h7 := (g2 q (List.mem_append_right _ (.tail _ (List.mem_append_left _ h)))).1
        have h8 : q.1 = k + 1 ∨ q.1 = k + 1 + 1 := by
          have h9 : k < q.1 := h5
          have h10 : q.1 < k + 1 + 1 + 1 := h6
          omega
        rcases h8 with h8 | h8 <;> rw [h8] at h7
        · rw [← Option.some.inj (h2.symm.trans h7)]; exact ⟨nofun, nofun, nofun⟩
        · rw [← Option.some.inj (h3.symm.trans h7)]; exact ⟨nofun, nofun, nofun⟩
      · rw [List.mem_singleton.mp h]
        refine ⟨?_, ?_, ?_⟩ <;> intro h9 <;> (change e = _ at h9; subst h9; cases hv)
    have hE := hT.any.past_end A (M₁ := B₁ ++ [(k + 1 + 1 + 1, e)]) (M₂ := B₂)
      (by rw [List.append_assoc]; rfl) hM
    have mE : (k + 1 + 1 + 1, e) ∈ B₁ ++ [(k + 1 + 1 + 1, e)] := List.mem_append_right _ (.head _)
    rcases hE.1 _ mE with ⟨m, h5⟩ | ⟨_, _, h5⟩ | ⟨_, _, _, h5⟩
    · change e = _ at h5
      subst h5
      cases hv
    · have := hE.2.1 _ mE _ (List.mem_append_left _ (early _ _ m1 (by omega))) ⟨_, _, h5⟩ ⟨_, _, rfl⟩
      exact absurd this (Nat.ne_of_gt (by show k + 1 < k + 1 + 1 + 1; omega))
    · have := hE.2.2 _ mE _ (List.mem_append_left _ (early _ _ m2 (by omega))) ⟨_, _, h5⟩ ⟨_, _, rfl⟩
      exact absurd this (Nat.ne_of_gt (by show k + 1 + 1 < k + 1 + 1 + 1; omega))

end Gabbro.Core.Lang.M0a
