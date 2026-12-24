module

public import Core.Trusted.Reading
public import Core.Trusted.Proofs.Ref.Given
public import Core.Trusted.Proofs.Code.Time

/-
  Facts about the reading of a run of A and about runs of A that the proof that A's runs are B's executions
  uses: the reading of a run is a prefix-stable list whose `k`-th event is the reading of the `k`-th step in
  the state before it; every step of a code run is a step of a running context of the program or a step of
  the outside; and which contexts started or ended and which questions were asked only grows.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem readRun_snoc (s : State) (acc : List Ev) (rs : Run) (r : Step) :
    readRun s acc (rs ++ [r]) = readRun s acc rs ++ [readStep (s.after rs) (readRun s acc rs) r] := by
  induction rs generalizing s acc with
  | nil => rfl
  | cons r' rs ih => exact ih (r'.apply s) (acc ++ [readStep s acc r'])

theorem readRun_length (s : State) (acc : List Ev) (rs : Run) :
    (readRun s acc rs).length = acc.length + rs.length := by
  induction rs generalizing s acc with
  | nil => rfl
  | cons r rs ih =>
    show (readRun (r.apply s) (acc ++ [readStep s acc r]) rs).length = _
    rw [ih, List.length_append, List.length_singleton, List.length_cons]
    omega

theorem readRun_prefix (s : State) (acc : List Ev) (rs : Run) : ∃ l, readRun s acc rs = acc ++ l := by
  induction rs generalizing s acc with
  | nil => exact ⟨[], (List.append_nil acc).symm⟩
  | cons r rs ih =>
    obtain ⟨l, hl⟩ := ih (r.apply s) (acc ++ [readStep s acc r])
    refine ⟨readStep s acc r :: l, ?_⟩
    show readRun (r.apply s) (acc ++ [readStep s acc r]) rs = _
    rw [hl, List.append_assoc, List.singleton_append]

theorem readRun_append (s : State) (acc : List Ev) (rs₁ rs₂ : Run) :
    readRun s acc (rs₁ ++ rs₂) = readRun (s.after rs₁) (readRun s acc rs₁) rs₂ := by
  induction rs₁ generalizing s acc with
  | nil => rfl
  | cons r rs ih => exact ih _ _

/-- The `k`-th event of the reading is the reading of the `k`-th step, in the state before it and after the
    events read before it. -/
theorem readRun_get (s : State) (run : Run) (k : Nat) (hk : k < run.length) :
    (readRun s [] run)[k]? = some (readStep (s.after (run.take k)) (readRun s [] (run.take k)) run[k]) := by
  obtain ⟨l, hl⟩ := readRun_prefix (s.after (run.take (k + 1))) (readRun s [] (run.take (k + 1)))
    (run.drop (k + 1))
  have h1 : readRun s [] run = readRun s [] (run.take (k + 1)) ++ l := by
    rw [← hl, ← readRun_append, List.take_append_drop]
  have h2 : run.take (k + 1) = run.take k ++ [run[k]] := by
    rw [List.take_succ, List.getElem?_eq_getElem hk]
    rfl
  have hlen : (readRun s [] (run.take k)).length = k := by
    rw [readRun_length, List.length_take]
    simp only [List.length_nil]
    omega
  rw [h1, h2, readRun_snoc, List.append_assoc, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

/-- An index of the reading beyond the run names no event. -/
theorem readRun_get_none (s : State) (run : Run) (k : Nat) (hk : run.length ≤ k) :
    (readRun s [] run)[k]? = none := by
  rw [List.getElem?_eq_none_iff, readRun_length]
  simp only [List.length_nil]
  omega

/-- A list of steps all of which have a property, read from its head. -/
theorem allSteps_cons {P : State → Step → Prop} (s : State) (r : Step) (rs : Run) :
    AllSteps s (r :: rs) P ↔ P s r ∧ AllSteps (r.apply s) rs P := by
  constructor
  · intro h
    refine ⟨h 0 r rfl, fun k st hk => ?_⟩
    exact h (k + 1) st hk
  · rintro ⟨h0, h⟩ k st hk
    cases k with
    | zero =>
      cases hk
      exact h0
    | succ k => exact h k st hk

/-- What a step of a running context of the program may be, as the state before it determines: never an
    answer or a crash, a join only of an ended context, a forced exit only of an unended one, and a plain read
    returns the current word. -/
def ProgStep (s : State) : Step → Prop
  | .join _ c' => s.ended c' = true
  | .access _ _ ev _ _ => ev.kind = .read → ev.value = ev.part.keep (s.word ev.loc)
  | .recv .. => False
  | .crash => False
  | .crashWarm => False
  | .lockAcquire c l _ => s.ticket c l = some (s.serving l)
  | .lockWait c l => s.ticket c l = none
  | .noise .. => False
  | .writeBack .. => False
  | .drainDev .. => False
  | .devWrite .. => False
  | .drainDevTo .. => False
  | .preempt _ c' _ => s.ended c' = false
  | _ => True

/-- The step only charges or changes timing: a tick, a touch, a transient run or a touch of the outside. -/
def _root_.Gabbro.Core.Ref.Step.isTime : Step → Bool
  | .tick .. => true
  | .touch .. => true
  | .spec .. => true
  | .noise .. => true
  | .clockJump .. => true
  | _ => false

/-- The context whose timing a step charges or changes, if it is one of the program's. -/
def _root_.Gabbro.Core.Ref.Step.timedBy : Step → Option Ctx
  | .tick c _ _ => some c
  | .touch c .. => some c
  | .spec c .. => some c
  | _ => none

/-- Every step a code run emits is a step of a started, unended context of the program, of that context, a
    step of the outside, or a step of timing: the tick and the touch of an instruction of a started context of
    the program, which follow the instruction's step (after a stop, the context has ended), a transient run
    of such a context, or a touch of the outside; a context forced out has no timing step. -/
def Origin (decl : Decl) (hw : Hw) (s : State) (r : Step) : Prop :=
  (∃ c, s.started c = true ∧ s.ended c = false ∧ decl.outside c = false ∧ r.ctx = c ∧ ProgStep s r ∧
    ∀ l v, r ≠ .fault l v) ∨
  OutsideStep decl hw hw.confined hw.faults hw.crashes s r ∨
  (r.isTime = true ∧ (∀ c, r.timedBy = some c → s.started c = true ∧ decl.outside c = false) ∧
    (∀ c, r.timedBy = some c → c ∉ s.forced) ∧ ∀ cell w, r = .noise cell w →
      hw.outsideTouches cell = true ∨ (∃ d, hw.timingCell d = cell ∧ hw.memPartitioned d = false) ∨
        (∃ d, hw.timingCell d = cell ∧ hw.corePartitioned d = false) ∨ hw.stableHw = false)

theorem apply_started {s : State} {c : Ctx} (r : Step) (hr : r ≠ .crash) (hrw : r ≠ .crashWarm)
    (hres : ∀ snap : Snap, r ≠ .restore snap) (h : s.started c = true) :
    (Step.apply s r).started c = true := by
  cases r with
  | spawn a c' d =>
    show (if c = c' then true else s.started c) = true
    split
    · rfl
    · exact h
  | crash => exact absurd rfl hr
  | crashWarm => exact absurd rfl hrw
  | restore snap => exact absurd rfl (hres snap)
  | drainDev l =>
    cases hf : s.devPending.find? (fun p => p.2.2.loc = l) with
    | none =>
      simp only [Step.apply, hf]
      exact h
    | some p0 =>
      obtain ⟨c1, via1, e1⟩ := p0
      simp only [Step.apply, hf]
      exact h
  | _ => exact h


theorem exec_progStep {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Step} {l' : Ctl}
    (h : Exec hw s c l d tl i (some r) l') : ProgStep s r := by
  cases h with
  | join _ hj => exact hj
  | load | rmwFail => exact fun _ => rfl
  | rmw => exact fun hk => by cases hk
  | store => exact fun hk => by cases hk
  | lock _ _ _ ht => exact ht
  | lockWait _ _ ht => exact ht
  | preempt _ hp => exact hp.2.2.1
  | _ => exact True.intro

/-- An instruction makes no fault of the memory. -/
theorem exec_not_fault {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Step} {l' : Ctl}
    (h : Exec hw s c l d tl i (some r) l') : ∀ a v, r ≠ .fault a v := by
  intro a v hr
  subst hr
  cases h

/-- Every context forced out has ended: a forced exit ends the context, and only a crash, which forgets every
    forced exit, makes a context run again. -/
def ForcedEnded (s : State) : Prop := ∀ c ∈ s.forced, s.ended c = true

theorem apply_forcedEnded (s : State) (r : Step) (h : ForcedEnded s)
    (hres : ∀ snap : Snap, r ≠ .restore snap) : ForcedEnded (Step.apply s r) := by
  intro c hc
  cases r with
  | preempt c₀ c' =>
    show (if c = c' then true else s.ended c) = true
    rcases List.mem_cons.mp (show c ∈ c' :: s.forced from hc) with he | hm
    · rw [if_pos he]
    · split
      · rfl
      · exact h c hm
  | endCtx c' =>
    show (if c = c' then true else s.ended c) = true
    split
    · rfl
    · exact h c hc
  | crash => exact absurd (show c ∈ ([] : List Ctx) from hc) List.not_mem_nil
  | crashWarm => exact absurd (show c ∈ ([] : List Ctx) from hc) List.not_mem_nil
  | restore snap => exact absurd rfl (hres snap)
  | drainDev l =>
    cases hf : s.devPending.find? (fun p => p.2.2.loc = l) with
    | none =>
      simp only [Step.apply, hf] at hc ⊢
      exact h c hc
    | some p0 =>
      obtain ⟨c1, via1, e1⟩ := p0
      simp only [Step.apply, hf] at hc ⊢
      exact h c hc
  | _ => exact h c hc

theorem notForced_apply {s : State} {c : Ctx} (r : Step) (hr : ∀ c₀ shp, r ≠ .preempt c₀ c shp)
    (hc : c ∉ s.forced) (hres : ∀ snap : Snap, r ≠ .restore snap) :
    c ∉ (Step.apply s r).forced := by
  cases r with
  | preempt c₀ c' shp =>
    intro hm
    rcases List.mem_cons.mp (show c ∈ c' :: s.forced from hm) with he | hm
    · subst he
      exact hr c₀ shp rfl
    · exact hc hm
  | crash => exact List.not_mem_nil
  | crashWarm => exact List.not_mem_nil
  | restore snap => exact absurd rfl (hres snap)
  | drainDev l =>
    cases hf : s.devPending.find? (fun p => p.2.2.loc = l) with
    | none =>
      simp only [Step.apply, hf]
      exact hc
    | some p0 =>
      obtain ⟨c1, via1, e1⟩ := p0
      simp only [Step.apply, hf]
      exact hc
  | _ => exact hc

theorem exec_preempt_other {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Step} {l' : Ctl}
    (hx : Exec hw s c l d tl i (some r) l') : ∀ c₀ shp, r ≠ .preempt c₀ c shp := by
  intro c₀ shp he
  cases hx with
  | preempt q hne =>
    cases he
    exact hne.1 rfl
  | _ => cases he

theorem cstep_forcedEnded {code : Code} {decl : Decl} {hw : Hw} {u t : CSys} {e : Option CEv}
    (hst : CStep code decl hw u e t) (h : ForcedEnded u.ref)
    (hres : ∀ snap : Snap, e ≠ some (.restore snap)) :
    ForcedEnded t.ref := by
  cases hst with
  | @act c i r l _ _ _ _ _ hx =>
    apply apply_forcedEnded
    cases r with
    | none => exact h
    | some r => exact apply_forcedEnded _ r h (exec_ne_restore hx)
    exact fun snap heq => by cases heq
  | env hov =>
    refine apply_forcedEnded _ _ h (fun snap heq => by subst heq; exact (hov : False).elim)
  | spec => exact h
  | noise => exact h
  | glitch => exact h
  | glitchPc => exact h
  | clockJump => exact h
  | undSet _ _ _ _ _ _ _ => exact h
  | undRegRead => exact h
  | physObsCF => exact h
  | restore _ => exact absurd rfl (hres _)

/-- A code run reaches the reference state of the steps it emits, and each of them has its origin. -/
theorem reaches_origin {code : Code} {decl : Decl} {hw : Hw} {u₀ u : CSys} {es : List (Option CEv)}
    (h : ReachesBy (CStep code decl hw) u₀ es u) (hinv : ForcedEnded u₀.ref)
    (hres : ∀ snap : Snap, .restore snap ∉ emitted CEv.emit es) :
    u.ref = u₀.ref.after (emitted CEv.emit es) ∧ AllSteps u₀.ref (emitted CEv.emit es) (Origin decl hw) := by
  revert hres
  induction h with
  | refl s => intro _; exact ⟨rfl, fun k st hk => by cases hk⟩
  | @cons s t u e es hst _ ih =>
    intro hres
    have hres_tail : ∀ snap : Snap, .restore snap ∉ emitted CEv.emit es :=
      fun snap hmem => hres snap (by
        simp only [emitted, List.flatMap_cons, List.mem_append]
        exact Or.inr hmem)
    obtain ⟨hu, hall⟩ := ih (cstep_forcedEnded hst hinv (fun snap heq => hres snap (by
      rw [heq]
      exact List.mem_append_left _ List.mem_cons_self))) hres_tail
    have hnf : ∀ c, s.ref.ended c = false → c ∉ s.ref.forced := fun c hend hm => by
      rw [hinv c hm] at hend
      cases hend
    cases hst with
    | @act c i r l _ hout hs hend _ hx =>
      cases r with
      | none =>
        exact ⟨hu, (allSteps_cons _ _ _).mpr ⟨Or.inr (Or.inr ⟨rfl, fun c' hc' => by
          cases hc'
          exact ⟨hs, hout⟩, fun c' hc' => by
          cases hc'
          exact hnf c hend, fun _ _ h => by cases h⟩), (allSteps_cons _ _ _).mpr ⟨Or.inr (Or.inr ⟨rfl,
          fun c' hc' => by
            cases hc'
            exact ⟨apply_started _ (fun h => by cases h) (fun h => by cases h) (fun snap heq => by cases heq) hs, hout⟩, fun c' hc' => by
            cases hc'
            exact hnf c hend, fun _ _ h => by cases h⟩), hall⟩⟩⟩
      | some r =>
        have hs' := apply_started r (exec_ctx hx).2 (fun h => by subst h; cases hx) (exec_ne_restore hx) hs
        have hnf' : c ∉ (Step.apply s.ref r).forced :=
          notForced_apply r (exec_preempt_other hx) (hnf c hend) (exec_ne_restore hx)
        refine ⟨hu, (allSteps_cons _ _ _).mpr ⟨Or.inl ⟨c, hs, hend, hout, (exec_ctx hx).1, exec_progStep hx,
          exec_not_fault hx⟩, (allSteps_cons _ _ _).mpr ⟨Or.inr (Or.inr ⟨rfl, fun c' hc' => by
            cases hc'
            exact ⟨hs', hout⟩, fun c' hc' => by
            cases hc'
            exact hnf', fun _ _ h => by cases h⟩), (allSteps_cons _ _ _).mpr ⟨Or.inr (Or.inr ⟨rfl,
            fun c' hc' => by
              cases hc'
              exact ⟨apply_started _ (fun h => by cases h) (fun h => by cases h) (fun snap heq => by cases heq) hs', hout⟩, fun c' hc' => by
              cases hc'
              exact hnf', fun _ _ h => by cases h⟩), hall⟩⟩⟩⟩
    | @env r _ ho _ =>
      exact ⟨hu, (allSteps_cons _ _ _).mpr ⟨Or.inr (Or.inl ho), hall⟩⟩
    | @spec c _ _ _ _ _ _ hout hs hend _ _ =>
      exact ⟨hu, (allSteps_cons _ _ _).mpr ⟨Or.inr (Or.inr ⟨rfl, fun c' hc' => by
        cases hc'
        exact ⟨hs, hout⟩, fun c' hc' => by
        cases hc'
        exact hnf c hend, fun _ _ h => by cases h⟩), hall⟩⟩
    | @noise _ _ hn =>
      exact ⟨hu, (allSteps_cons _ _ _).mpr ⟨Or.inr (Or.inr ⟨rfl, (fun c' hc' => by cases hc'),
        (fun c' hc' => by cases hc'), fun _ _ h => by
        cases h
        exact hn⟩), hall⟩⟩
    | @glitch c _ _ _ _ _ hout hs hend =>
      exact ⟨hu, (allSteps_cons _ _ _).mpr ⟨Or.inl ⟨c, hs, hend, hout, rfl, True.intro, fun _ _ h => by cases h⟩,
        hall⟩⟩
    | @glitchPc c _ _ _ _ _ _ hout hs hend _ =>
      exact ⟨hu, (allSteps_cons _ _ _).mpr ⟨Or.inl ⟨c, hs, hend, hout, rfl, True.intro, fun _ _ h => by cases h⟩,
        hall⟩⟩
    | @clockJump c d _ =>
      exact ⟨hu, (allSteps_cons _ _ _).mpr ⟨Or.inr (Or.inr ⟨rfl, (fun c' hc' => by cases hc'),
        (fun c' hc' => by cases hc'), fun _ _ h => by cases h⟩), hall⟩⟩
    | @undSet c _ _ _ _ _ _ hout hs hend _ _ =>
      exact ⟨hu, (allSteps_cons _ _ _).mpr ⟨Or.inl ⟨c, hs, hend, hout, rfl, True.intro,
        fun _ _ h => by cases h⟩, hall⟩⟩
    | @undRegRead c g v hrow hv _ =>
      exact ⟨hu, (allSteps_cons _ _ _).mpr ⟨Or.inr (Or.inl ⟨hrow, hv⟩), hall⟩⟩
    | @physObsCF c pc nxt hrow _ hnxt =>
      exact ⟨hu, (allSteps_cons _ _ _).mpr ⟨Or.inr (Or.inl ⟨hrow, hnxt⟩), hall⟩⟩
    | @restore snap _ =>
      exact absurd (by
        simp only [emitted, List.flatMap_cons, CEv.emit]
        exact List.mem_append_left _ List.mem_cons_self) (hres snap)

/-- A property every step keeps holds after every list of steps. -/
theorem foldl_keeps {Q : State → Prop}
    (hQ : ∀ s r, (∀ snap : Snap, r ≠ .restore snap) → Q s → Q (Step.apply s r))
    (rest : Run) (hres : ∀ snap : Snap, .restore snap ∉ rest) (t : State)
    (ht : Q t) : Q (List.foldl Step.apply t rest) := by
  induction rest generalizing t with
  | nil => exact ht
  | cons r rest ih =>
    exact ih (fun snap hmem => hres snap (List.mem_cons_of_mem r hmem)) (Step.apply t r)
      (hQ t r (fun snap heq => hres snap (heq ▸ List.mem_cons_self)) ht)

/-- A property every step keeps holds after every longer prefix of a run. -/
theorem after_take_mono {Q : State → Prop}
    (hQ : ∀ s r, (∀ snap : Snap, r ≠ .restore snap) → Q s → Q (Step.apply s r))
    (s : State) (run : Run)
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    {i j : Nat} (hij : i ≤ j) (hi : Q (s.after (run.take i))) : Q (s.after (run.take j)) := by
  have hsplit : run.take j = run.take i ++ (run.take j).drop i := by
    have h := (List.take_append_drop i (run.take j)).symm
    rw [List.take_take, Nat.min_eq_left hij] at h
    exact h
  rw [hsplit]
  show Q (List.foldl Step.apply s (run.take i ++ (run.take j).drop i))
  rw [List.foldl_append]
  exact foldl_keeps hQ _ (fun snap hmem => hres snap (List.mem_of_mem_take (List.mem_of_mem_drop hmem))) _ hi

end Gabbro.Core.AB
