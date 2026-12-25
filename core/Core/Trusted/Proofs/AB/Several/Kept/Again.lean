module

public import Core.Trusted.Proofs.AB.Several.Kept.Drift
public import Core.Trusted.Proofs.AB.Several.Kept.Asked

/-
  The last answer a context of the program took to a question stays the last one up to the next crash
  (`Watch.remains`): what a way through its code found, its thread finds too (`Thread.reach`), and after a look that
  found an answer the text asks the question no more.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

section ways

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {t t₁ s : TCtl} {evs l : List (Nat × Ev)} {q j n : Nat}
  {e : Ev}

theorem Lag.free {tk : Nat → Option Nat} (h : Lag x code hw c evs tk t s) (h1 : t.owed = none) (h2 : s.owed = none) :
    Abreast code t s := by
  cases h with
  | even h => exact h
  | owing _ _ _ h => rw [h1] at h; cases h
  | ahead _ h => obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ := h; cases h2
  | behind _ h => obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ := h; cases h1

theorem Lag.owe {tk : Nat → Option Nat} {p p' : Pending} (h : Lag x code hw c evs tk t s) (h1 : t.owed = some p)
    (h2 : s.owed = some p') : Abreast code t s ∧ p.ticked = p'.ticked := by
  cases h with
  | even _ h => rw [h1] at h; cases h
  | owing _ _ h g1 g2 g3 =>
    cases h1.symm.trans g1
    cases h2.symm.trans g2
    exact ⟨h, g3⟩
  | ahead h => rw [h1] at h; cases h
  | behind h => rw [h2] at h; cases h

/-- **What a way through the code from one start found, the thread of the context finds from another.** -/
theorem Thread.reach (hc : code.WritesFirst) (hirr : ∀ j, ¬ Hb x j j)
    (hth : ∀ pc i, code.instr pc = some i → i.Threaded) (hst : hw.stableHw = true) (F : Finds x code hw c q j t₁ l)
    (hn : ∀ p ∈ l, p.1 < n → p.2 ≠ .crash) (h : Thread x code hw c s evs) :
    ∀ {tk : Nat → Option Nat} {t : TCtl} {pre : List (Nat × Ev)}, evs = pre ++ l →
      Walks x code hw c (some t₁) (.run t) pre → Lag x code hw c evs tk t s → Unasked x code hw c s tk evs →
        evs.Pairwise (fun p q => p.1 < q.1) → (∀ p ∈ evs, x.event p.1 = some p.2 ∧ p.2.Shared) → (∀ p ∈ pre, p.1 < n) →
          KeepsAnswer x code hw c q j n s tk evs := by
  induction h with
  | done s =>
    intro tk t pre hE W g hU hs hS hp
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hE.symm
    rcases g.settle (l := []) hc hirr W F.owed with ⟨-, rfl⟩ | ⟨_, _, _, _, _, h, _⟩
    · exact g.look hc hirr hth hst F (.done s) hU hs nofun hn
    · cases h
  | silent dm w h1 h2 h3 h4 h5 h6 h7 ih =>
    intro tk t pre hE W g hU hs hS hp
    obtain ⟨v, tk', r, g1, g'⟩ := ih hE W (g.silent hc hirr h1 h2 h3 _ rfl rfl)
      (fun v tk' r m z g => hU v tk' r m z (.silent dm w h1 h2 h3 h4 h5 rfl g)) hs hS hp
    exact ⟨v, tk', r, .silent dm w h1 h2 h3 h4 h5 rfl g1, g'⟩
  | @emit s s' ins i e evs dm w h1 h2 h3 h4 h5 h6 ih =>
    intro tk t pre hE W g hU hs hS hp
    rw [hE] at g
    rcases g.settle hc hirr W F.owed with ⟨rfl, rfl⟩ | ⟨i', e', pre', t', st, rfl, g1, g2, g3⟩
    · subst hE
      exact g.look hc hirr hth hst F (.emit dm w h1 h2 h3 h4 h5 h6) hU hs (fun p h => (hS p h).2) hn
    cases hE
    obtain ⟨k1, ins', t₂, dur', p, k2, k3, rfl, k4⟩ := (g1.go fun h => by subst h; cases h3).emits h3
    have L := g3.free k1 h1
    have k5 := h2
    rw [← L.pc, k2] at k5
    cases k5
    have h7 : takenStepB x tk ins s s' = tk := by
      have h9 := hth _ _ h2
      cases h3 <;> first | rfl | exact h9.elim
    have h8 := ih (tk := takenStepB x tk ins s s') rfl g2
      (.owing _ _ ((L.emit hc (hth _ _ h2) k2 k3 h3).owing _ _) rfl rfl k4)
      (fun v tk' r m z g => hU v tk' r m z (.emit dm w h1 h2 h3 h4 h5 rfl g)) (List.pairwise_cons.mp hs).2
      (fun p h => hS p (List.mem_cons_of_mem _ h)) fun p h => hp p (List.mem_cons_of_mem _ h)
    exact h8.cons (hp _ List.mem_cons_self) fun _ _ _ g => .emit dm w h1 h2 h3 h4 h5 rfl g
  | @tick s p i evs h1 h2 h3 ih =>
    intro tk t pre hE W g hU hs hS hp
    rw [hE] at g
    rcases g.settle hc hirr W F.owed with ⟨rfl, rfl⟩ | ⟨i', e', pre', t', st, rfl, g1, g2, g3⟩
    · subst hE
      exact g.look hc hirr hth hst F (.tick h1 h2 h3) hU hs (fun p h => (hS p h).2) hn
    cases hE
    obtain ⟨p', k1, k2, rfl⟩ := (g1.go nofun).ticks rfl
    exact (ih rfl g2 (.owing _ _ ((g3.owe k1 h1).1.owing _ _) rfl rfl rfl)
      (fun v tk' r m z g => hU v tk' r m z (.tick h1 h2 g)) (List.pairwise_cons.mp hs).2
      (fun p h => hS p (List.mem_cons_of_mem _ h)) fun p h => hp p (List.mem_cons_of_mem _ h)).cons
        (hp _ List.mem_cons_self) fun _ _ _ g => .tick h1 h2 g
  | @touch s p i evs h1 h2 h3 ih =>
    intro tk t pre hE W g hU hs hS hp
    rw [hE] at g
    rcases g.settle hc hirr W F.owed with ⟨rfl, rfl⟩ | ⟨i', e', pre', t', st, rfl, g1, g2, g3⟩
    · subst hE
      exact g.look hc hirr hth hst F (.touch h1 h2 h3) hU hs (fun p h => (hS p h).2) hn
    cases hE
    obtain ⟨p', k1, k2, rfl⟩ := (g1.go nofun).touches rfl
    exact (ih rfl g2 (.even ((g3.owe k1 h1).1.owing _ _) rfl rfl)
      (fun v tk' r m z g => hU v tk' r m z (.touch h1 h2 g)) (List.pairwise_cons.mp hs).2
      (fun p h => hS p (List.mem_cons_of_mem _ h)) fun p h => hp p (List.mem_cons_of_mem _ h)).cons
        (hp _ List.mem_cons_self) fun _ _ _ g => .touch h1 h2 g
  | @spec s i pc k w ds sc evs dm h1 h2 h3 h4 h5 h6 ih =>
    intro tk t pre hE W g hU hs hS hp
    rw [hE] at g
    rcases g.settle hc hirr W F.owed with ⟨rfl, rfl⟩ | ⟨i', e', pre', t', st, rfl, g1, g2, g3⟩
    · subst hE
      exact g.look hc hirr hth hst F (.spec dm h1 h2 h3 h4 h5 h6) hU hs (fun p h => (hS p h).2) hn
    cases hE
    obtain ⟨k1, rfl⟩ := (g1.go nofun).specs rfl
    have h7 := h5.resolve_right fun h => by rw [hst] at h; cases h.1
    exact (ih rfl g2 (.even (g3.free k1 h1) k1 h1)
      (fun v tk' r m z g => hU v tk' r m z (.spec dm h1 h2 h3 h7 g)) (List.pairwise_cons.mp hs).2
      (fun p h => hS p (List.mem_cons_of_mem _ h)) fun p h => hp p (List.mem_cons_of_mem _ h)).cons
        (hp _ List.mem_cons_self) fun _ _ _ g => .spec dm h1 h2 h3 h7 g
  | @answer s i m evs h1 ih =>
    intro tk t pre hE W g hU hs hS hp
    rw [hE] at g
    rcases g.settle hc hirr W F.owed with ⟨rfl, rfl⟩ | ⟨i', e', pre', t', st, rfl, g1, g2, g3⟩
    · subst hE
      exact g.look hc hirr hth hst F (.answer h1) hU hs (fun p h => (hS p h).2) hn
    cases hE
    obtain rfl := g1.answer ⟨_, _, rfl⟩
    exact (ih rfl g2 (g3.answer (hS _ List.mem_cons_self).1)
      (fun v tk' r m z g => hU v tk' r m z (.answer g)) (List.pairwise_cons.mp hs).2
      (fun p h => hS p (List.mem_cons_of_mem _ h)) fun p h => hp p (List.mem_cons_of_mem _ h)).cons
        (hp _ List.mem_cons_self) fun _ _ _ g => .answer g
  | @crash s s' i evs h1 h2 ih =>
    intro tk t pre hE W g hU hs hS hp
    rw [hE] at g
    rcases g.settle hc hirr W F.owed with ⟨rfl, rfl⟩ | ⟨i', e', pre', t', st, rfl, g1, g2, g3⟩
    · subst hE
      exact g.look hc hirr hth hst F (.crash h1 h2) hU hs (fun p h => (hS p h).2) hn
    cases hE
    obtain ⟨t₂, k1, rfl⟩ := g1.restart
    obtain ⟨k2, k3, k4⟩ := Abreast.start k1 h1.1
    exact (ih rfl g2 (.even k2 k3 k4)
      (fun v tk' r m z g => hU v tk' r m z (.crash (.inl rfl) h1.1 g)) (List.pairwise_cons.mp hs).2
      (fun p h => hS p (List.mem_cons_of_mem _ h)) fun p h => hp p (List.mem_cons_of_mem _ h)).cons
        (hp _ List.mem_cons_self) fun _ _ _ g => .crash (.inl rfl) h1.1 g
  | @stop s i evs dm h1 h2 h3 h4 =>
    intro tk t pre hE W g hU hs hS hp
    rw [hE] at g
    rcases g.settle hc hirr W F.owed with ⟨rfl, rfl⟩ | ⟨i', e', pre', t', st, rfl, g1, g2, g3⟩
    · subst hE
      exact g.look hc hirr hth hst F (.stop dm h1 h2 h3 h4) hU hs (fun p h => (hS p h).2) hn
    cases hE
    obtain ⟨k1, _, _, _, rfl⟩ := (g1.go nofun).ends rfl
    obtain ⟨p, k2, k3⟩ := g2.stopped rfl fun p h => (hS p (List.mem_cons_of_mem _ (List.mem_append_left _ h))).2
    rcases h4.1 p (List.mem_append_left _ k2) with ⟨_, h⟩ | h | h <;> rw [k3] at h <;> cases h
  | @stopCrash s s' i k E rest dm h1 h2 h3 h4 h5 h6 ih =>
    intro tk t pre hE W g hU hs hS hp
    rw [hE] at g
    rcases g.settle hc hirr W F.owed with ⟨rfl, rfl⟩ | ⟨i', e', pre', t', st, rfl, g1, g2, g3⟩
    · subst hE
      exact g.look hc hirr hth hst F (.stopCrash dm h1 h2 h3 h4 h5 h6) hU hs (fun p h => (hS p h).2) hn
    obtain ⟨hE₁, hE₂⟩ := List.cons.inj hE
    cases hE₁
    obtain ⟨k1, _, _, _, rfl⟩ := (g1.go nofun).ends rfl
    obtain ⟨t₂, pre₂, k2, rfl, k3⟩ := g2.restarts hE₂.symm fun p h => ⟨fun h' => (by
      rcases h4.1 p h with ⟨_, h⟩ | h | h <;> (rw [h'] at h; cases h)),
      (hS p (List.mem_cons_of_mem _ (List.mem_append_left _ h))).2⟩
    have hE₃ : rest = pre₂ ++ l := by
      have h : E ++ (k, .crash) :: rest = E ++ (k, .crash) :: (pre₂ ++ l) := hE₂.trans (List.append_assoc _ _ _)
      exact (List.cons.inj (List.append_cancel_left h)).2
    obtain ⟨k4, k5, k6⟩ := Abreast.start k2 h5.1
    have h8 := (List.pairwise_append.mp (List.pairwise_cons.mp hs).2).2.1
    obtain ⟨v, tk', r, g4, g5, g6, g7⟩ := ih (tk := fun _ => none) hE₃ k3 (.even k4 k5 k6)
      (fun v tk' r m z g => hU v tk' r m z (.stopCrash dm h1 h2 h3 h4 (.inl rfl) h5.1 g)) (List.pairwise_cons.mp h8).2
      (fun p h => hS p (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ h))))
      fun p h => hp p (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
    refine ⟨v, tk', r, .stopCrash dm h1 h2 h3 h4 (.inl rfl) h5.1 g4, g5, fun p hp' hr => ?_, g7⟩
    rcases List.mem_cons.mp hp' with rfl | h
    · exact hp _ List.mem_cons_self
    rcases List.mem_append.mp h with h | h
    · exact hp p (List.mem_cons_of_mem _ (List.mem_append_left _ h))
    rcases List.mem_cons.mp h with rfl | h
    · exact hp _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
    · exact g6 p h hr
  | glitch | glitchPc | undSet | crashWarm | resetDev => exact fun _ _ _ _ _ hS _ => (hS _ List.mem_cons_self).2.elim
  | stopResetDev | stopCrashWarm => exact fun _ _ _ _ _ hS _ => (hS _ (List.mem_cons_of_mem _ (List.mem_append_right _
      List.mem_cons_self))).2.elim

/-- Where the context found the answer a visit knows, if it did not know it before. -/
theorem TakenVisitsB.found {u : TCtl} {tk tk' : Nat → Option Nat} {rest : List (Nat × Ev)}
    (h : TakenVisitsB x code hw c t tk evs u tk' rest) (hc : ∀ pc ins, code.instr pc = some ins → ins.Threaded)
    (hq : tk' q = some j) : (∀ p ∈ evs, x.event p.1 = some p.2 ∧ p.2.Shared) → ∃ way, evs = way ++ rest ∧
      ((tk q = some j ∧ ∀ p ∈ way, p.2 ≠ .crash) ∨ ∃ t₁ pre mid, way = pre ++ mid ∧
        Walks x code hw c (some t₁) (.run t) pre ∧ Finds x code hw c q j t₁ (mid ++ rest) ∧
          ∀ p ∈ mid, p.2 ≠ .crash) := by
  -- some events first
  have first : ∀ {l₀ evs rest : List (Nat × Ev)} {t t' : TCtl} {tk tk₁ : Nat → Option Nat},
      (∀ t₁ l, Walks x code hw c (some t₁) (.run t') l → t₁.owed = none →
        Walks x code hw c (some t₁) (.run t) (l₀ ++ l)) →
      (tk₁ q = some j → tk q = some j ∧ ∀ p ∈ l₀, p.2 ≠ .crash) → (∃ way, evs = way ++ rest ∧
        ((tk₁ q = some j ∧ ∀ p ∈ way, p.2 ≠ .crash) ∨ ∃ t₁ pre mid, way = pre ++ mid ∧
          Walks x code hw c (some t₁) (.run t') pre ∧ Finds x code hw c q j t₁ (mid ++ rest) ∧
          ∀ p ∈ mid, p.2 ≠ .crash)) → ∃ way, l₀ ++ evs = way ++ rest ∧
        ((tk q = some j ∧ ∀ p ∈ way, p.2 ≠ .crash) ∨ ∃ t₁ pre mid, way = pre ++ mid ∧
          Walks x code hw c (some t₁) (.run t) pre ∧ Finds x code hw c q j t₁ (mid ++ rest) ∧
          ∀ p ∈ mid, p.2 ≠ .crash) := by
    rintro l₀ evs rest t t' tk tk₁ h1 h2 ⟨way, rfl, h3⟩
    refine ⟨l₀ ++ way, (List.append_assoc _ _ _).symm, ?_⟩
    rcases h3 with ⟨h3, h4⟩ | ⟨t₁, pre, mid, rfl, h3, h4, h5⟩
    · refine .inl ⟨(h2 h3).1, fun p hp => ?_⟩
      rcases List.mem_append.mp hp with hp | hp
      · exact (h2 h3).2 p hp
      · exact h4 p hp
    · exact .inr ⟨t₁, l₀ ++ pre, mid, (List.append_assoc _ _ _).symm, h1 _ _ h3 h4.owed, h4, h5⟩
  have one : ∀ {i : Nat} {e : Ev} {evs rest : List (Nat × Ev)} {t t' : TCtl} {tk : Nat → Option Nat},
      ThreadGo x code hw c i (.run t) e (.run t') → e ≠ .crash → (∃ way, evs = way ++ rest ∧
        ((tk q = some j ∧ ∀ p ∈ way, p.2 ≠ .crash) ∨ ∃ t₁ pre mid, way = pre ++ mid ∧
          Walks x code hw c (some t₁) (.run t') pre ∧ Finds x code hw c q j t₁ (mid ++ rest) ∧
          ∀ p ∈ mid, p.2 ≠ .crash)) → ∃ way, (i, e) :: evs = way ++ rest ∧
        ((tk q = some j ∧ ∀ p ∈ way, p.2 ≠ .crash) ∨ ∃ t₁ pre mid, way = pre ++ mid ∧
          Walks x code hw c (some t₁) (.run t) pre ∧ Finds x code hw c q j t₁ (mid ++ rest) ∧
          ∀ p ∈ mid, p.2 ≠ .crash) := fun h1 h2 h3 =>
    first (l₀ := [(_, _)]) (fun _ _ h _ => .go _ _ _ _ _ (.inl h1) h)
      (fun h => ⟨h, fun p hp => by rw [List.mem_singleton.mp hp]; exact h2⟩) h3
  induction h with
  | here => exact fun _ => ⟨[], rfl, .inl ⟨hq, nofun⟩⟩
  | @silent t t' u tk tk₁ tk' ins evs rest dm w ho hi h1 h2 h3 h4 hv ih =>
    intro hev
    subst h3
    obtain ⟨way, hw₁, h5⟩ := ih hq hev
    refine ⟨way, hw₁, ?_⟩
    rcases h5 with ⟨h5, h6⟩ | ⟨t₁, pre, mid, rfl, h5, h6, h7⟩
    · by_cases ht : ∃ m z, ins = .take m z ∧ t.reg z = q
      · obtain ⟨m, z, rfl, rfl⟩ := ht
        refine .inr ⟨t, [], way, rfl, .done _ fun v h => by cases h; rfl, ?_, h6⟩
        rw [← hw₁]
        refine ⟨ho, ⟨m, z, t', hi, rfl, h1, ?_⟩, ⟨dm, h2⟩, fun i e l' hl => ?_⟩
        · rw [h4] at h5
          exact (ite_eq_left rfl).symm.trans h5
        · subst hl
          obtain ⟨g1, g2⟩ := hev _ List.mem_cons_self
          exact hv.waits rfl rfl g1 g2 (by cases h1 <;> assumption)
      · refine .inl ⟨?_, h6⟩
        rw [h4] at h5
        have h9 := hc _ _ hi
        cases ins <;> first | exact h5 | exact h9.elim | skip
        exact (ite_eq_right fun h => ht ⟨_, _, rfl, h.symm⟩).symm.trans h5
    · refine .inr ⟨t₁, pre, mid, rfl, ?_, h6, h7⟩
      obtain ⟨p, l₁, rfl⟩ := h5.owes nofun h6.owed
      refine .ran _ _ _ ?_ h5
      rw [show nextIndex x (p :: l₁) = nextIndex x evs by rw [hw₁]; rfl]
      exact ⟨ho, ins, t', dm, hi, h1, h2, rfl⟩
  | @emit t t' u tk tk₁ tk' ins i e evs rest dm w ho hi h1 h2 h3 h4 _ ih =>
    intro hev
    subst h3
    have h5 : tk₁ = tk := by
      rw [h4]
      have h9 := hc _ _ hi
      cases h1 <;> first | rfl | exact h9.elim
    rw [h5] at ih
    exact one (.emit _ _ _ _ dm ho hi h1 h2) (fun h => by subst h; cases h1)
      (ih hq fun p hp => hev p (List.mem_cons_of_mem _ hp))
  | tick h1 h2 _ ih =>
    exact fun hev => one (.tick _ _ h1 h2) nofun (ih hq fun p hp => hev p (List.mem_cons_of_mem _ hp))
  | touch h1 h2 _ ih =>
    exact fun hev => one (.touch _ _ h1 h2) nofun (ih hq fun p hp => hev p (List.mem_cons_of_mem _ hp))
  | spec dm h1 h2 h3 h4 _ ih =>
    exact fun hev => one (.spec _ _ _ _ _ _ dm h1 h2 h3 (.inl h4)) nofun
      (ih hq fun p hp => hev p (List.mem_cons_of_mem _ hp))
  | answer _ ih => exact fun hev => one (.answer _ _) nofun (ih hq fun p hp => hev p (List.mem_cons_of_mem _ hp))
  | glitch | glitchPc => exact fun hev => (hev _ List.mem_cons_self).2.elim
  | crash h1 h2 _ ih =>
    intro hev
    rcases h1 with rfl | rfl
    swap
    · exact (hev _ List.mem_cons_self).2.elim
    exact first (l₀ := [_]) (tk₁ := fun _ => none) (fun _ _ h _ => .go _ _ _ _ _ (.inr ⟨rfl, _, h2, rfl⟩) h)
      (fun h => by cases h) (ih hq fun p hp => hev p (List.mem_cons_of_mem _ hp))
  | @stopCrash t t0 u tk tk' i k e evs rest rest' dm h1 h2 h3 h4 h5 h6 _ ih =>
    intro hev
    rcases h5 with rfl | rfl
    swap
    · exact (hev _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))).2.elim
    have := first (l₀ := (i, .endCtx c (t.atJoin code.joinAt).ctlLab) :: (evs ++ [(k, .crash)])) (t := t) (tk := tk)
      (tk₁ := fun _ => none) (fun _ l h _ => by
        rw [List.cons_append, List.append_assoc]
        exact .go _ _ _ _ _ (.inl (.stop _ dm h1 h2 h3)) (.over h4.1 (.go _ _ _ _ _ (.inr ⟨rfl, _, h6, rfl⟩) h)))
      (fun h => by cases h)
      (ih hq fun p hp => hev p (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hp))))
    rwa [List.cons_append, List.append_assoc] at this
  | @ended t tk i evs rest dm _ _ _ h4 =>
    refine fun _ => ⟨_ :: evs, rfl, .inl ⟨hq, fun p hp h => ?_⟩⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · cases h
    · rcases h4.1 p hp with ⟨_, h'⟩ | h' | h' <;> rw [h] at h' <;> cases h'

end ways

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {t0 : Ctx → TCtl}
  {img ua : Nat → Nat} {d : Ctx}

/-- An answer a way through its code finds is the last one the context took to its question, up to the next crash. -/
theorem Watch.found (W : Watch code decl hw dom t0 img ua x) (hd : decl.outside d = false) {Told : Nat → CSys → Prop}
    (T : Recalls code decl hw dom d Told) (hc : code.WritesFirst) (hst : hw.stableHw = true) {q j n : Nat} {t t₁ : TCtl}
    {pre l : List (Nat × Ev)} (h1 : x.EventsOf d (pre ++ l)) (h2 : RestartTCtlOk code d t)
    (h3 : Walks x code hw d (some t₁) (.run t) pre) (F : Finds x code hw d q j t₁ l) (h4 : ∀ p ∈ pre, p.1 < n)
    (h5 : ∀ p ∈ l, p.1 < n → p.2 ≠ .crash) (hj : j < n) : TakenByB x code hw decl.outside d q j n := by
  have S := W.several
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hT, -⟩ := W.exec
  obtain ⟨evs, g1, g2, -⟩ := hT d
  have hs := h1.sorted S.wf
  obtain rfl : pre ++ l = evs := sorted_unique hs (g1.sorted S.wf) fun p =>
    ⟨fun h => g1.1 _ _ (h1.2.1 p h).1 (h1.2.1 p h).2, fun h => h1.1 _ _ (g1.2.1 p h).1 (g1.2.1 p h).2⟩
  obtain ⟨k1, k2, k3⟩ := Abreast.start h2 (W.start d)
  obtain ⟨v, tk, r, g3, g4, g5, g6⟩ := (g2 hd).1.reach (n := n) hc (fun j h => Nat.lt_irrefl _ (S.wf.hbForward _ _ h))
    S.threaded hst F h5 (tk := fun _ => none) rfl h3 (.even k1 k2 k3)
    (fun v tk r m z g ho hi' => W.unasked hd T h1 (W.start d) g ho hi') hs
    (fun p hp => ⟨(h1.2.1 p hp).1, S.plain _ _ (h1.2.1 p hp).1⟩) h4
  exact .inr ⟨hd, hj, _, _, _, r, tk, h1, W.start d, g3, g4, g5, g6⟩

/-- **The last answer a context of the program took to a question stays the last one** up to the next crash. -/
theorem Watch.remains (W : Watch code decl hw dom t0 img ua x) (hd : decl.outside d = false) {Told : Nat → CSys → Prop}
    (T : Recalls code decl hw dom d Told) (hc : code.WritesFirst) (hst : hw.stableHw = true) {q j i n : Nat}
    (h : TakenByB x code hw decl.outside d q j i) (hi : i ≤ n)
    (hn : ∀ k, i ≤ k → k < n → x.event k ≠ some .crash) : TakenByB x code hw decl.outside d q j n := by
  have S := W.several
  rcases h with ⟨h, -⟩ | ⟨-, h1, evs, t, u, rest, tk, h2, h3, h4, h5, h6, h7⟩
  · rw [hd] at h; cases h
  have hs := h2.sorted S.wf
  obtain ⟨way, rfl, h8 | ⟨t₁, pre, mid, rfl, h8, h9, h10⟩⟩ := h4.found S.threaded h7 fun p hp =>
    ⟨(h2.2.1 p hp).1, S.plain _ _ (h2.2.1 p hp).1⟩
  · cases h8.1
  have hlt : ∀ p ∈ pre ++ mid, p.1 < i := fun p hp => h6 p (List.mem_append_left _ hp) fun h =>
    Nat.lt_irrefl _ ((List.pairwise_append.mp hs).2.2 p hp p h)
  refine W.found hd T hc hst (by rw [← List.append_assoc]; exact h2) h3 h8 h9
    (fun p hp => Nat.lt_of_lt_of_le (hlt p (List.mem_append_left _ hp)) hi) (fun p hp hp' h => ?_)
    (Nat.lt_of_lt_of_le h1 hi)
  rcases List.mem_append.mp hp with hp | hp
  · exact h10 p hp h
  · exact hn p.1 (h5 p hp) hp' (h ▸ (h2.2.1 p (List.mem_append_right _ hp)).1)

end Gabbro.Core.Axiomatic
