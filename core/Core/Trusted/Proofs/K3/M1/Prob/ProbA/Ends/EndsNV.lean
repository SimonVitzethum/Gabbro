module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsBound
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  A general schedule-adversary scaffold (the acting adversary, with a receive
  inserted at the states a given receiver function names) and its validity,
  once-per-ask and deterministic-expectation lemmas, factored once for all
  probabilistic programs; then the target adversary at `p_ends` and the
  non-vacuity witness NV:353 over A, with probability `1/2`.
-/

/-- The schedule adversary: act at a started, not ended context, receiving
    first at the states `recvAt` names, and wait otherwise. -/
noncomputable def schedAdv (code : Code) (hw : Hw) (u0 : CSys) (c : Ctx)
    (recvAt : CSys → Option Msg) (h : List Choice) : Choice :=
  let u := lastState u0 h
  if u.ref.started c = true ∧ u.ref.ended c = false then
    match recvAt u with
    | some m => recvChoice u c m
    | none => actChoice code hw u c
  else (none, u)

/-- The schedule adversary acts where no receive is due. -/
theorem schedAdv_act {code : Code} {hw : Hw} {u0 : CSys} {c : Ctx}
    {recvAt : CSys → Option Msg} {h : List Choice}
    (hcond : (lastState u0 h).ref.started c = true ∧
      (lastState u0 h).ref.ended c = false)
    (hr : recvAt (lastState u0 h) = none) :
    schedAdv code hw u0 c recvAt h = actChoice code hw (lastState u0 h) c := by
  show (if (lastState u0 h).ref.started c = true ∧ (lastState u0 h).ref.ended c = false
    then match recvAt (lastState u0 h) with
      | some m => recvChoice (lastState u0 h) c m
      | none => actChoice code hw (lastState u0 h) c
    else (none, lastState u0 h)) = actChoice code hw (lastState u0 h) c
  rw [if_pos hcond, hr]

/-- The schedule adversary receives where a receive is due. -/
theorem schedAdv_recv {code : Code} {hw : Hw} {u0 : CSys} {c : Ctx}
    {recvAt : CSys → Option Msg} {h : List Choice} {m : Msg}
    (hcond : (lastState u0 h).ref.started c = true ∧
      (lastState u0 h).ref.ended c = false)
    (hr : recvAt (lastState u0 h) = some m) :
    schedAdv code hw u0 c recvAt h = recvChoice (lastState u0 h) c m := by
  show (if (lastState u0 h).ref.started c = true ∧ (lastState u0 h).ref.ended c = false
    then match recvAt (lastState u0 h) with
      | some m => recvChoice (lastState u0 h) c m
      | none => actChoice code hw (lastState u0 h) c
    else (none, lastState u0 h)) = recvChoice (lastState u0 h) c m
  rw [if_pos hcond, hr]

/-- The schedule adversary waits at a context not started and not ended. -/
theorem schedAdv_wait {code : Code} {hw : Hw} {u0 : CSys} {c : Ctx}
    {recvAt : CSys → Option Msg} {h : List Choice}
    (hcond : ¬ ((lastState u0 h).ref.started c = true ∧
      (lastState u0 h).ref.ended c = false)) :
    schedAdv code hw u0 c recvAt h = (none, lastState u0 h) := by
  show (if (lastState u0 h).ref.started c = true ∧ (lastState u0 h).ref.ended c = false
    then match recvAt (lastState u0 h) with
      | some m => recvChoice (lastState u0 h) c m
      | none => actChoice code hw (lastState u0 h) c
    else (none, lastState u0 h)) = (none, lastState u0 h)
  rw [if_neg hcond]

/-- Every state reached under a schedule adversary keeps the invariant, when
    its acting and receiving steps do. -/
theorem schedAdv_inv_of_reached {code : Code} {decl : Decl} {hw : Hw} {u0 : CSys}
    {c : Ctx} {recvAt : CSys → Option Msg} {Inv : CSys → Prop}
    (hInit : Inv u0)
    (hrand : ∀ u m, recvAt u = some m → decl.random m.qid ≠ [])
    (hact : ∀ u, Inv u → u.ref.started c = true → u.ref.ended c = false →
      recvAt u = none →
      CStep code decl hw u (actChoice code hw u c).1 (actChoice code hw u c).2 ∧
      Inv (actChoice code hw u c).2)
    (hrecv : ∀ u m d, Inv u → u.ref.started c = true → recvAt u = some m →
      Drawable ((randomDraw decl (recvChoice u c m).1).map (fun r => r.2.2)) d →
      Inv (withDraw decl u (recvChoice u c m) d).2)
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
          rw [hrnd2, if_neg (hrand _ m hrecvAt)] at hrnd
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

/-- A schedule adversary whose acting and receiving steps are steps of A and
    keep the invariant is valid. -/
theorem schedAdv_valid {code : Code} {decl : Decl} {hw : Hw} {u0 : CSys}
    {c : Ctx} {recvAt : CSys → Option Msg} {Inv : CSys → Prop}
    (hInit : Inv u0)
    (hrand : ∀ u m, recvAt u = some m → decl.random m.qid ≠ [])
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
  intro h d hr hd
  have hinv := schedAdv_inv_of_reached hInit hrand hact
    (fun u m dd hu hst hm hdd => (hrecv u m dd hu hst hm hdd).2) hr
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
    every reached receive state, fewer answers than asks are in the history. -/
theorem schedAdv_once {code : Code} {decl : Decl} {hw : Hw} {u0 : CSys}
    {c : Ctx} {recvAt : CSys → Option Msg}
    (hrand : ∀ u m, recvAt u = some m → decl.random m.qid ≠ [])
    (hOnceCond : ∀ h, ReachedF true decl u0 (schedAdv code hw u0 c recvAt) h →
      ∀ m, recvAt (lastState u0 h) = some m →
        recvsBy c m.qid h < asksBy c m.qid h) :
    Adversary.OncePerAskF true decl u0 (schedAdv code hw u0 c recvAt) := by
  intro h cc m ws hr hrnd
  have hex : ∃ mm, recvAt (lastState u0 h) = some mm ∧ cc = c ∧ m = mm := by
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
        have hrnd2 : randomDraw decl (recvChoice (lastState u0 h) c mm).1 =
            some (c, mm, decl.random mm.qid) := by
          rw [randomDraw_recvChoice, if_neg (hrand _ mm hrecvAt)]
        rw [hAdv, hrnd2] at hrnd
        simp only [Option.some.injEq, Prod.mk.injEq] at hrnd
        exact ⟨mm, rfl, hrnd.1.symm, hrnd.2.1.symm⟩
    · have hAdv := schedAdv_wait (code := code) (hw := hw) (c := c) (recvAt := recvAt) hcond
      rw [hAdv] at hrnd
      cases hrnd
  obtain ⟨mm, hm, rfl, rfl⟩ := hex
  exact hOnceCond h hr m hm

/-- A finite sum of nonnegative rationals is nonnegative. -/
theorem sum_nonneg_rat : ∀ l : List ℚ, (∀ x ∈ l, 0 ≤ x) → 0 ≤ l.sum := by
  intro l
  induction l with
  | nil => intro _; exact le_rfl
  | cons x xs ih =>
    intro hx
    simp only [List.sum_cons]
    exact add_nonneg (hx x List.mem_cons_self)
      (ih (fun y hy => hx y (List.mem_cons_of_mem x hy)))

/-- The generic expectation of a nonnegative function is nonnegative. -/
theorem expOfG_nonneg_of_nonneg {X : Type} {rnd : List X → X → Option (List Nat)}
    {fill : List X → X → Nat → X} {A : List X → X} {f : List X → ℚ}
    (hf : ∀ h, 0 ≤ f h) :
    ∀ n h, 0 ≤ expOfG rnd fill A f n h := by
  intro n
  induction n with
  | zero => intro h; exact hf h
  | succ n ih =>
    intro h
    simp only [expOfG]
    cases rnd h (A h) with
    | none => exact ih _
    | some ws =>
      apply sum_nonneg_rat
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨d, -, rfl⟩ := hx
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (ih _)

/-- The history obtained by following an adversary's deterministic choices
    for `n` steps from `h`. -/
def iterHist (A : Adversary) (h : List Choice) : Nat → List Choice
  | 0 => h
  | n + 1 => iterHist A (h ++ [A h]) n

/-- The expectation along a draw-free deterministic continuation is the
    function value at the end of that continuation. -/
theorem expOf_iterHist_of_noDraw {decl : Decl} {u0 : CSys} {A : Adversary}
    {P : List Choice → Prop} {f : List Choice → ℚ}
    (hstep : ∀ h, P h → randomDraw decl (A h).1 = none ∧ P (h ++ [A h])) :
    ∀ n {h}, P h → expOf decl u0 A f n h = f (iterHist A h n) := by
  intro n
  induction n with
  | zero => intro h _; rfl
  | succ n ih =>
    intro h hP
    obtain ⟨hnd, hP'⟩ := hstep h hP
    simp only [expOf, expOfG, hnd, Option.map_none]
    exact ih hP'

/-- The one-step history of an adversary that draws nothing at the start is
    reached. -/
theorem reached_singleton_of_none {decl : Decl} {u0 : CSys} {A : Adversary}
    (hrnd : randomDraw decl (A []).1 = none) :
    ReachedF true decl u0 A [A []] := by
  have hd0 : Drawable ((randomDraw decl (A []).1).map (fun r => r.2.2)) 0 := by
    intro ws hw'
    simp only [hrnd, Option.map_none] at hw'
    cases hw'
  have hr0 : ReachedF true decl u0 A ([] : List Choice) := ReachedG.nil
  have hst := ReachedG.step 0 hd0 hr0
  have hrnd2 : ((randomDraw decl (A []).1).map (fun r => r.2.2)) = none := by
    simp only [hrnd, Option.map_none]
  simp only [List.nil_append, Gabbro.Core.Goal.M1.ProbFresh.rndF_true, hrnd2] at hst
  exact hst

end Gabbro.Core.Goal.M1
