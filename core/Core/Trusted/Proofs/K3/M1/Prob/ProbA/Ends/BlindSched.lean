module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Ends.ViewCount
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The blind schedule-adversary scaffold over machine A: the invariant,
  validity and once-per-ask lemmas for `schedAdv` in a form that also allows
  private receives (a receive whose question has no random weights: the
  template message itself is the step, and nothing is drawn), and the
  blindness lemma: when the adversary's view determines the current address,
  the started and ended flags and the due receive at two reached histories,
  the schedule adversary is blind there.
-/

/-- With no draw, the filled choice is the choice itself. -/
theorem withDraw_of_none {decl : Decl} {u : CSys} {ch : Choice} {d : Nat}
    (h : randomDraw decl ch.1 = none) : withDraw decl u ch d = ch := by
  simp only [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, withDraw, h]

/-- Every value is drawable where nothing is drawn. -/
theorem drawable_none {decl : Decl} {ch : Choice}
    (h : randomDraw decl ch.1 = none) (d : Nat) :
    Drawable ((randomDraw decl ch.1).map (fun r => r.2.2)) d := by
  intro ws hw
  rw [h] at hw
  simp only [Option.map_none] at hw
  cases hw

/-- Every state reached under a schedule adversary keeps the invariant, when
    its acting steps do, its drawn receives do, and its private receives
    (template message, nothing drawn) do. -/
theorem schedAdv_inv_of_reached_gen {code : Code} {decl : Decl} {hw : Hw} {u0 : CSys}
    {c : Ctx} {recvAt : CSys → Option Msg} {Inv : CSys → Prop}
    (hInit : Inv u0)
    (hact : ∀ u, Inv u → u.ref.started c = true → u.ref.ended c = false →
      recvAt u = none →
      CStep code decl hw u (actChoice code hw u c).1 (actChoice code hw u c).2 ∧
      Inv (actChoice code hw u c).2)
    (hrecv : ∀ u m d, Inv u → u.ref.started c = true → recvAt u = some m →
      Drawable ((randomDraw decl (recvChoice u c m).1).map (fun r => r.2.2)) d →
      Inv (withDraw decl u (recvChoice u c m) d).2)
    (hrecvN : ∀ u m, Inv u → u.ref.started c = true → recvAt u = some m →
      decl.random m.qid = [] → Inv (recvChoice u c m).2)
    {h : List Choice}
    (hr : ReachedF true decl u0 (schedAdv code hw u0 c recvAt) h) :
    Inv (lastState u0 h) := by
  induction hr with
  | nil =>
    simp only [lastState, List.getLast?_nil, Option.map_none, Option.getD_none]
    exact hInit
  | @step h0 d hd hr ih =>
    cases hrnd : randomDraw decl (schedAdv code hw u0 c recvAt h0).1 with
    | none =>
      simp only [Gabbro.Core.Goal.M1.ProbFresh.rndF_true, hrnd, Option.map_none]
      have hlast : lastState u0 (h0 ++ [schedAdv code hw u0 c recvAt h0]) =
          (schedAdv code hw u0 c recvAt h0).2 := by
        simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.map_some, Option.getD_some]
      rw [hlast]
      by_cases hcond : (lastState u0 h0).ref.started c = true ∧
          (lastState u0 h0).ref.ended c = false
      · cases hrecvAt : recvAt (lastState u0 h0) with
        | none =>
          rw [schedAdv_act (code := code) (hw := hw) hcond hrecvAt]
          exact (hact _ ih hcond.1 hcond.2 hrecvAt).2
        | some m =>
          have hAdv := schedAdv_recv (code := code) (hw := hw) (m := m) hcond hrecvAt
          have hrnd2 : randomDraw decl (recvChoice (lastState u0 h0) c m).1 =
              if decl.random m.qid = [] then none
              else some (c, m, decl.random m.qid) := randomDraw_recvChoice decl _ c m
          rw [hAdv] at hrnd
          by_cases hrq : decl.random m.qid = []
          · rw [schedAdv_recv (code := code) (hw := hw) (m := m) hcond hrecvAt]
            exact hrecvN _ m ih hcond.1 hrecvAt hrq
          · rw [hrnd2, if_neg hrq] at hrnd
            cases hrnd
      · rw [schedAdv_wait hcond]
        exact ih
    | some ws =>
      have hex : ∃ m, recvAt (lastState u0 h0) = some m ∧
          (lastState u0 h0).ref.started c = true ∧
          (lastState u0 h0).ref.ended c = false := by
        by_cases hcond : (lastState u0 h0).ref.started c = true ∧
            (lastState u0 h0).ref.ended c = false
        · cases hrecvAt : recvAt (lastState u0 h0) with
          | none =>
            have hAdv := schedAdv_act (code := code) (hw := hw) hcond hrecvAt
            have hnone := randomDraw_actChoice decl code hw (lastState u0 h0) c
            rw [hAdv, hnone] at hrnd
            cases hrnd
          | some m => exact ⟨m, rfl, hcond.1, hcond.2⟩
        · have hAdv := schedAdv_wait (code := code) (hw := hw) (c := c) (recvAt := recvAt) hcond
          rw [hAdv] at hrnd
          cases hrnd
      obtain ⟨m, hm, hst, hend⟩ := hex
      have hAdv := schedAdv_recv (code := code) (hw := hw) (m := m) ⟨hst, hend⟩ hm
      simp only [Gabbro.Core.Goal.M1.ProbFresh.rndF_true, hrnd, Option.map_some, Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true]
      have hlast : lastState u0 (h0 ++ [withDraw decl (lastState u0 h0)
            (schedAdv code hw u0 c recvAt h0) d]) =
          (withDraw decl (lastState u0 h0) (schedAdv code hw u0 c recvAt h0) d).2 := by
        simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.map_some, Option.getD_some]
      rw [hlast, hAdv]
      have hd2 : Drawable ((randomDraw decl (recvChoice (lastState u0 h0) c m).1).map
          (fun r => r.2.2)) d := by
        rwa [hAdv] at hd
      exact hrecv _ m d ih hst hm hd2

/-- A schedule adversary whose acting steps are steps of A and keep the
    invariant, and whose receiving steps are steps of A or waiting and keep
    the invariant, is valid; private receives need no random weights. -/
theorem schedAdv_valid_gen {code : Code} {decl : Decl} {hw : Hw} {u0 : CSys}
    {c : Ctx} {recvAt : CSys → Option Msg} {Inv : CSys → Prop}
    (hInit : Inv u0)
    (hact : ∀ u, Inv u → u.ref.started c = true → u.ref.ended c = false →
      recvAt u = none →
      CStep code decl hw u (actChoice code hw u c).1 (actChoice code hw u c).2 ∧
      Inv (actChoice code hw u c).2)
    (hrecv : ∀ u m d, Inv u → u.ref.started c = true → recvAt u = some m →
      Drawable ((randomDraw decl (recvChoice u c m).1).map (fun r => r.2.2)) d →
      CStepOrWait code decl hw u (withDraw decl u (recvChoice u c m) d).1
        (withDraw decl u (recvChoice u c m) d).2 ∧
      Inv (withDraw decl u (recvChoice u c m) d).2) :
    Adversary.ValidF true code decl hw u0 (schedAdv code hw u0 c recvAt) := by
  have hrecvN : ∀ u m, Inv u → u.ref.started c = true → recvAt u = some m →
      decl.random m.qid = [] → Inv (recvChoice u c m).2 := by
    intro u m hu hst hm hrq
    have hrnd : randomDraw decl (recvChoice u c m).1 = none := by
      rw [randomDraw_recvChoice, if_pos hrq]
    have hd0 := hrecv u m 0 hu hst hm (drawable_none hrnd 0)
    have hwd : withDraw decl u (recvChoice u c m) 0 = recvChoice u c m :=
      withDraw_of_none hrnd
    rw [hwd] at hd0
    exact hd0.2
  intro h d hr hd
  have hinv := schedAdv_inv_of_reached_gen hInit hact
    (fun u m dd hu hst hm hdd => (hrecv u m dd hu hst hm hdd).2) hrecvN hr
  by_cases hcond : (lastState u0 h).ref.started c = true ∧
      (lastState u0 h).ref.ended c = false
  · cases hrecvAt : recvAt (lastState u0 h) with
    | none =>
      have hAdv := schedAdv_act (code := code) (hw := hw) hcond hrecvAt
      have hwd : withDraw decl (lastState u0 h) (schedAdv code hw u0 c recvAt h) d =
          actChoice code hw (lastState u0 h) c := by
        rw [hAdv]
        exact withDraw_actChoice decl code hw _ c d
      refine Or.inl ?_
      rw [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, hwd]
      exact (hact _ hinv hcond.1 hcond.2 hrecvAt).1
    | some m =>
      have hAdv := schedAdv_recv (code := code) (hw := hw) (m := m) hcond hrecvAt
      rw [hAdv]
      have hd2 : Drawable ((randomDraw decl (recvChoice (lastState u0 h) c m).1).map
          (fun r => r.2.2)) d := by
        rwa [hAdv] at hd
      exact (hrecv _ m d hinv hcond.1 hrecvAt hd2).1
  · have hAdv := schedAdv_wait (code := code) (hw := hw) (c := c) (recvAt := recvAt) hcond
    have hwd : withDraw decl (lastState u0 h) (schedAdv code hw u0 c recvAt h) d =
        (none, lastState u0 h) := by
      rw [hAdv]
      exact withDraw_wait decl _ d
    refine Or.inr ⟨?_, ?_⟩ <;> rw [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, hwd]

/-- A schedule adversary lets each random answer arrive once per ask when, at
    every reached receive state, fewer answers than asks are in the history;
    private receives draw nothing and never trigger the condition. -/
theorem schedAdv_once_gen {code : Code} {decl : Decl} {hw : Hw} {u0 : CSys}
    {c : Ctx} {recvAt : CSys → Option Msg}
    (hOnceCond : ∀ h, ReachedF true decl u0 (schedAdv code hw u0 c recvAt) h →
      ∀ m, recvAt (lastState u0 h) = some m → decl.random m.qid ≠ [] →
        recvsBy c m.qid h < asksBy c m.qid h) :
    Adversary.OncePerAskF true decl u0 (schedAdv code hw u0 c recvAt) := by
  intro h cc m ws hr hrnd
  have hex : ∃ mm, recvAt (lastState u0 h) = some mm ∧ cc = c ∧ m = mm ∧
      decl.random mm.qid ≠ [] := by
    by_cases hcond : (lastState u0 h).ref.started c = true ∧
        (lastState u0 h).ref.ended c = false
    · cases hrecvAt : recvAt (lastState u0 h) with
      | none =>
        have hAdv := schedAdv_act (code := code) (hw := hw) hcond hrecvAt
        have hnone := randomDraw_actChoice decl code hw (lastState u0 h) c
        rw [hAdv, hnone] at hrnd
        cases hrnd
      | some mm =>
        have hAdv := schedAdv_recv (code := code) (hw := hw) (m := mm) hcond hrecvAt
        by_cases hrq : decl.random mm.qid = []
        · have hrnd2 : randomDraw decl (recvChoice (lastState u0 h) c mm).1 = none := by
            rw [randomDraw_recvChoice, if_pos hrq]
          rw [hAdv, hrnd2] at hrnd
          cases hrnd
        · have hrnd2 : randomDraw decl (recvChoice (lastState u0 h) c mm).1 =
              some (c, mm, decl.random mm.qid) := by
            rw [randomDraw_recvChoice, if_neg hrq]
          rw [hAdv, hrnd2] at hrnd
          simp only [Option.some.injEq, Prod.mk.injEq] at hrnd
          exact ⟨mm, rfl, hrnd.1.symm, hrnd.2.1.symm, hrq⟩
    · have hAdv := schedAdv_wait (code := code) (hw := hw) (c := c) (recvAt := recvAt) hcond
      rw [hAdv] at hrnd
      cases hrnd
  obtain ⟨mm, hm, rfl, rfl, hrq⟩ := hex
  exact hOnceCond h hr m hm hrq

/-- The private payload an acting choice shows is none. -/
theorem privPayload_actChoice {code : Code} {decl : Decl} {hw : Hw} {u : CSys} {c : Ctx} :
    privPayload decl (actChoice code hw u c).1 = none := by
  cases hi : code.instr (u.ctl c).pc with
  | none => simp only [actChoice, hi, privPayload]
  | some i => cases i <;> simp only [actChoice, hi, privPayload]

/-- The view of a receive choice depends only on the context and message. -/
theorem viewOf_recvChoice {decl : Decl} {u u' : CSys} {c : Ctx} {m : Msg} :
    viewOf decl (recvChoice u c m) = viewOf decl (recvChoice u' c m) := by
  simp only [viewOf, recvChoice]

/-- The private payload of a receive choice depends only on the message. -/
theorem privPayload_recvChoice {decl : Decl} {u u' : CSys} {c : Ctx} {m : Msg} :
    privPayload decl (recvChoice u c m).1 = privPayload decl (recvChoice u' c m).1 := by
  simp only [privPayload, recvChoice]

/-- An acting choice never allocates, so it shows no allocation outcome. -/
theorem allocOutcome_actChoice {code : Code} {hw : Hw} {u : CSys} {c : Ctx} :
    allocOutcome (actChoice code hw u c).1 = none := by
  cases hi : code.instr (u.ctl c).pc with
  | none => simp only [actChoice, hi, allocOutcome]
  | some i => cases i <;> simp only [actChoice, hi, execStepOf, allocOutcome]

/-- A schedule adversary is blind when the view determines, at any two
    reached histories with equal views and equal enabled changes, the current
    address of the scheduled context, its started and ended flags and the due
    receive. -/
theorem schedAdv_blind_of_det {code : Code} {decl : Decl} {hw : Hw} {u0 : CSys}
    {c : Ctx} {recvAt : CSys → Option Msg} {ℓ : Nat}
    (hdet : ∀ h h', ReachedF true decl u0 (schedAdv code hw u0 c recvAt) h →
      ReachedF true decl u0 (schedAdv code hw u0 c recvAt) h' →
      advView decl hw h = advView decl hw h' →
      enabledChanges code decl hw u0 ℓ h = enabledChanges code decl hw u0 ℓ h' →
      ((lastState u0 h).ctl c).pc = ((lastState u0 h').ctl c).pc ∧
      (lastState u0 h).ref.started c = (lastState u0 h').ref.started c ∧
      (lastState u0 h).ref.ended c = (lastState u0 h').ref.ended c ∧
      recvAt (lastState u0 h) = recvAt (lastState u0 h')) :
    Adversary.BlindF true code decl hw u0 ℓ (schedAdv code hw u0 c recvAt) := by
  intro h h' hr hr' hview henc
  obtain ⟨hpc, hst, hend, hrecvAt⟩ := hdet h h' hr hr' hview henc
  by_cases hcond : (lastState u0 h).ref.started c = true ∧
      (lastState u0 h).ref.ended c = false
  · have hcond' : (lastState u0 h').ref.started c = true ∧
        (lastState u0 h').ref.ended c = false := by
      rw [← hst, ← hend]
      exact hcond
    cases hr1 : recvAt (lastState u0 h) with
    | none =>
      have hr2 : recvAt (lastState u0 h') = none := by rw [← hrecvAt, hr1]
      rw [schedAdv_act (code := code) (hw := hw) hcond hr1,
        schedAdv_act (code := code) (hw := hw) hcond' hr2]
      have hih : code.instr ((lastState u0 h).ctl c).pc =
          code.instr ((lastState u0 h').ctl c).pc := by rw [hpc]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · cases hi : code.instr ((lastState u0 h).ctl c).pc with
        | none =>
          have hi' : code.instr ((lastState u0 h').ctl c).pc = none := by rw [← hih, hi]
          simp only [actChoice, hi, hi', actOf]
        | some i =>
          have hi' : code.instr ((lastState u0 h').ctl c).pc = some i := by rw [← hih, hi]
          simp only [actChoice, hi, hi', actOf]
      · intro x y hx hy
        rw [allocBase_actChoice] at hx
        cases hx
      · rw [glitchOf_actChoice, glitchOf_actChoice]
      · intro hact _
        cases hi : code.instr ((lastState u0 h).ctl c).pc with
        | none =>
          have hi' : code.instr ((lastState u0 h').ctl c).pc = none := by rw [← hih, hi]
          simp only [actChoice, hi, hi', viewOf]
        | some i =>
          have hi' : code.instr ((lastState u0 h').ctl c).pc = some i := by rw [← hih, hi]
          simp only [actChoice, hi, hi', actOf] at hact
          cases hact
      · rw [privPayload_actChoice, privPayload_actChoice]
      · intro x y hx hy
        rw [allocOutcome_actChoice] at hx
        cases hx
    | some m =>
      have hr2 : recvAt (lastState u0 h') = some m := by rw [← hrecvAt, hr1]
      rw [schedAdv_recv (code := code) (hw := hw) (m := m) hcond hr1,
        schedAdv_recv (code := code) (hw := hw) (m := m) hcond' hr2]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [recvChoice, actOf]
      · intro x y hx hy
        have h0 : allocBase (recvChoice (lastState u0 h) c m).1 = none := by
          simp only [recvChoice, allocBase]
        rw [h0] at hx
        cases hx
      · simp only [recvChoice, glitchOf]
      · intro _ _
        exact viewOf_recvChoice
      · exact privPayload_recvChoice
      · intro x y hx hy
        have h0 : allocOutcome (recvChoice (lastState u0 h) c m).1 = none := by
          simp only [recvChoice, allocOutcome]
        rw [h0] at hx
        cases hx
  · have hcond' : ¬ ((lastState u0 h').ref.started c = true ∧
        (lastState u0 h').ref.ended c = false) := by
      rw [← hst, ← hend]
      exact hcond
    rw [schedAdv_wait (c := c) (recvAt := recvAt) hcond,
      schedAdv_wait (c := c) (recvAt := recvAt) hcond']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [actOf]
    · intro x y hx hy
      have h0 : allocBase ((none, lastState u0 h) : Choice).1 = none := rfl
      rw [h0] at hx
      cases hx
    · simp only [glitchOf]
    · intro _ _
      simp only [viewOf]
    · simp only [privPayload]
    · intro x y hx hy
      have h0 : allocOutcome ((none, lastState u0 h) : Choice).1 = none := rfl
      rw [h0] at hx
      cases hx

/-- A draw-free deterministic continuation of a reached history is reached. -/
theorem reached_iterHist_of_noDraw {decl : Decl} {u0 : CSys} {A : Adversary}
    (hnd : ∀ h, ReachedF true decl u0 A h → randomDraw decl (A h).1 = none) :
    ∀ n {h}, ReachedF true decl u0 A h → ReachedF true decl u0 A (iterHist A h n) := by
  intro n
  induction n with
  | zero => intro h hr; exact hr
  | succ n ih =>
    intro h hr
    have hstep : ReachedF true decl u0 A (h ++ [A h]) := by
      have hd0 : Drawable ((randomDraw decl (A h).1).map (fun r => r.2.2)) 0 :=
        drawable_none (hnd h hr) 0
      have hst := ReachedG.step 0 hd0 hr
      have hrnd2 : ((randomDraw decl (A h).1).map (fun r => r.2.2)) = none := by
        rw [hnd h hr]
        simp only [Option.map_none]
      simp only [Gabbro.Core.Goal.M1.ProbFresh.rndF_true, hrnd2] at hst
      exact hst
    exact ih hstep

/-- A draw-free deterministic segment of length `m` along the iterated
    history, predicated only along that orbit: the expectation after `n + m`
    steps is the expectation after `n` steps from the end of the segment. -/
theorem expOf_add_of_iterHist {decl : Decl} {u0 : CSys} {A : Adversary}
    {P : List Choice → Prop} {f : List Choice → ℚ} :
    ∀ m n {h}, P h →
      (∀ j, P (iterHist A h j) → randomDraw decl (A (iterHist A h j)).1 = none ∧
        P (iterHist A h (j + 1))) →
      expOf decl u0 A f (n + m) h = expOf decl u0 A f n (iterHist A h m) := by
  intro m
  induction m with
  | zero =>
    intro n h _ _
    rw [Nat.add_zero]
    rfl
  | succ m ih =>
    intro n h hP hstep
    have h1 := hstep 0 hP
    have hnd : randomDraw decl (A h).1 = none := h1.1
    have heq : n + (m + 1) = (n + m) + 1 := by omega
    rw [heq]
    simp only [expOf, expOfG, hnd, Option.map_none]
    refine ih n (h := h ++ [A h]) h1.2 ?_
    intro j hj
    have hj1 : P (iterHist A h (j + 1)) := hj
    exact hstep (j + 1) hj1

end Gabbro.Core.Goal.M1
