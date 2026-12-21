module

public import Core.Trusted.Proofs.AB.Agree.Simple

/-
  A and B agree on asking a question and spawning a context: in a run of A a started context stays started
  until a crash, and A spawns only a context not started, so between two spawns of one context of the
  reading lies a crash; A asks a question only when no question of the same context to the same question
  is still unanswered, so between two asks of one context to one question of the reading lies an answer
  to it or a crash. Context `0` is started at every point, so it is never spawned.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

theorem apply_asked_mono (s : State) (r : Step) (hr : r ≠ .crash ∧ r ≠ .crashWarm) {q : Nat} (h : q ∈ s.asked)
    (hres : ∀ snap : Snap, r ≠ .restore snap) :
    q ∈ (Step.apply s r).asked := by
  cases r with
  | restore snap => exact absurd rfl (hres snap)
  | _ => first | exact h | exact List.mem_append_left _ h | exact absurd rfl hr.1 | exact absurd rfl hr.2

/-- A property that every step but a crash keeps holds from `a` on while no crash comes. -/
theorem keeps_until_crash (s₀ : State) (run : Run) (hres : ∀ snap : Snap, Step.restore snap ∉ run) (P : State → Prop)
    (hP : ∀ s r, r ≠ .crash ∧ r ≠ .crashWarm → (∀ snap : Snap, r ≠ .restore snap) → P s → P (Step.apply s r)) {a : Nat} (h : P (s₀.after (run.take a))) :
    ∀ k, a + k ≤ run.length → (∀ m, a ≤ m → m < a + k → run[m]? ≠ some .crash ∧ run[m]? ≠ some .crashWarm) →
      P (s₀.after (run.take (a + k))) := by
  intro k
  induction k with
  | zero => exact fun _ _ => h
  | succ k ih =>
    intro hk hnc
    rw [← Nat.add_assoc, after_succ _ run (by omega)]
    refine hP _ _ ⟨fun hc => (hnc (a + k) (by omega) (by omega)).1
        (by rw [List.getElem?_eq_getElem (by omega), hc]),
      fun hc => (hnc (a + k) (by omega) (by omega)).2
        (by rw [List.getElem?_eq_getElem (by omega), hc])⟩
      (fun snap heq => hres snap (heq ▸ List.getElem_mem (by omega : a + k < run.length)))
      (ih (by omega) fun m h1 h2 => hnc m h1 (by omega))

/-- Two events of the reading that some steps of A between them cannot reach without a crash have a crash
    between them. -/
theorem crash_between_of {dom : Ctx → Domain} {run : Run} {i j : Nat} (hij : i < j)
    (hi : ((readRun (State.empty dom dR) [] run)[i]?).isSome = true)
    (hj : ((readRun (State.empty dom dR) [] run)[j]?).isSome = true)
    (hc : ∃ k, i < k ∧ k < j ∧ (run[k]? = some .crash ∨ run[k]? = some .crashWarm)) :
    (readX dom dR run).CrashBetween i j := by
  obtain ⟨k, h1, h2, h3⟩ := hc
  rcases h3 with h3 | h3
  · obtain ⟨hk, hrk⟩ := List.getElem?_eq_some_iff.mp h3
    have hk3 : (readRun (State.empty dom dR) [] run)[k]? = some .crash := by
      rw [readRun_get _ run k hk, hrk]
      rfl
    exact ⟨k, Or.inl hk3, hb_to_crash h1 hi hk3, hb_from_crash h2 hk3 hj⟩
  · obtain ⟨hk, hrk⟩ := List.getElem?_eq_some_iff.mp h3
    have hk3 : (readRun (State.empty dom dR) [] run)[k]? = some .crashWarm := by
      rw [readRun_get _ run k hk, hrk]
      rfl
    exact ⟨k, Or.inr hk3, hb_to_crashWarm h1 hi hk3, hb_from_crashWarm h2 hk3 hj⟩

/-- The step is an ask of context `c` to question `q`. -/
def askPred (c : Ctx) (q : Nat) : Step → Bool
  | .ask c' q' => c' == c && q' == q
  | _ => false

/-- The step is a receipt of context `c` to question `q`. -/
def recvPred (c : Ctx) (q : Nat) : Step → Bool
  | .recv c' m => c' == c && m.qid == q
  | _ => false

theorem askedBy_count_apply {s : State} {r : Step} (hr : r ≠ .crash ∧ r ≠ .crashWarm)
    (hres : ∀ snap : Snap, r ≠ .restore snap) (c : Ctx) (q : Nat) :
    ((Step.apply s r).askedBy).count (c, q) =
      s.askedBy.count (c, q) + (if askPred c q r then 1 else 0) := by
  cases r with
  | crash => exact absurd rfl hr.1
  | crashWarm => exact absurd rfl hr.2
  | restore snap => exact absurd rfl (hres snap)
  | ask c' q' =>
    by_cases h : c' = c ∧ q' = q
    · obtain ⟨rfl, rfl⟩ := h
      simp only [Step.apply, askPred, List.count_append, List.count_cons, List.count_nil,
        beq_self_eq_true, eq_self_iff_true, if_true, Bool.true_and, Nat.zero_add]
    · simp only [Step.apply, askPred, List.count_append, List.count_cons, List.count_nil,
        beq_iff_eq, Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq, h, if_false, Nat.add_zero]
  | _ => simp only [Step.apply, State.charge, askPred, Bool.false_eq_true, if_false, Nat.add_zero]

theorem received_countP_apply {s : State} {r : Step} (hr : r ≠ .crash ∧ r ≠ .crashWarm)
    (hres : ∀ snap : Snap, r ≠ .restore snap) (c : Ctx) (q : Nat) :
    ((Step.apply s r).received).countP (fun p => p.1 == c && p.2.qid == q) =
      s.received.countP (fun p => p.1 == c && p.2.qid == q) + (if recvPred c q r then 1 else 0) := by
  cases r with
  | crash => exact absurd rfl hr.1
  | crashWarm => exact absurd rfl hr.2
  | restore snap => exact absurd rfl (hres snap)
  | recv c' m =>
    by_cases h : c' == c && m.qid == q
    · simp only [Step.apply, recvPred, List.countP_append, List.countP_cons, List.countP_nil,
        Nat.zero_add, h, if_true]
    · simp only [Step.apply, recvPred, List.countP_append, List.countP_cons, List.countP_nil,
        Nat.zero_add, h, if_false]
  | _ => simp only [Step.apply, State.charge, recvPred, Bool.false_eq_true, if_false, Nat.add_zero]

theorem hb_lt_readX {dom : Ctx → Domain} {run : Run} {a b : Nat} (h : Hb (readX dom dR run) a b) :
    a < b := by
  induction h with
  | po hp => exact hp.1
  | sw hs =>
    rcases hs with h | hs | h | h | h | h | h | h | h | h
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt⟩ := h
      exact hlt
    · exact hs.1
    · obtain ⟨_, _, _, _, hlt, _, _, _, _⟩ := h
      exact hlt
    · obtain ⟨_, _, _, _, _, hlt⟩ := h
      exact hlt
    · exact h.1
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, -, hlt, _⟩ := h
      exact hlt
    · obtain ⟨_, _, _, _, _, _, _, _, -, hlt, _⟩ := h
      exact hlt
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, hlt, _, _, _⟩ := h
      exact hlt
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, -, hlt, _, _, _⟩ := h
      exact hlt
    · obtain ⟨_, _, _, hnew, _⟩ := h
      unfold newestDevWriteAt at hnew
      obtain ⟨_, _, _, hlt, _, _, _, _⟩ := hnew
      exact hlt
  | trans _ _ h1 h2 => omega

/-- A crash lies between two events of the reading exactly when a crash step of A lies between them. -/
theorem crashBetween_readX {dom : Ctx → Domain} {run : Run} {k j : Nat}
    (hk : k < run.length) (hj : j < run.length) :
    (readX dom dR run).CrashBetween k j ↔ ∃ m, k < m ∧ m < j ∧
      (run[m]? = some .crash ∨ run[m]? = some .crashWarm) := by
  constructor
  · rintro ⟨m, hm, h1, h2⟩
    rcases hm with hm | hm
    · exact ⟨m, hb_lt_readX h1, hb_lt_readX h2,
        Or.inl ((crash_reading (dom := dom) (run := run)).mpr hm)⟩
    · exact ⟨m, hb_lt_readX h1, hb_lt_readX h2,
        Or.inr ((crashWarm_reading (dom := dom) (run := run)).mpr hm)⟩
  · rintro ⟨m, h1, h2, hm⟩
    have hks : ((readRun (State.empty dom dR) [] run)[k]?).isSome = true :=
      isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
    have hjs : ((readRun (State.empty dom dR) [] run)[j]?).isSome = true :=
      isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
    exact crash_between_of (by omega) hks hjs ⟨m, h1, h2, hm⟩
open Classical in
/-- The ask count at `j + 1` is the count at `j` (with crashes read at `j + 1`) plus the contribution
    of event `j`, when crash-betweenness is the same at `j` and at `j + 1`. -/
theorem askCount_succ_eq {x : Execution} {j : Nat}
    (hCB : ∀ k, x.CrashBetween k (j + 1) ↔ x.CrashBetween k j) (c q : Nat) :
    x.askCount (j + 1) c q = x.askCount j c q +
      (if (match x.event j with
           | some (.ask c' q') => (c' == c && q' == q) && !(decide (x.CrashBetween j (j + 1)))
           | _ => false) then 1 else 0) := by
  classical
  unfold Execution.askCount
  rw [List.range_succ, List.countP_append, List.countP_singleton]
  congr 1
  first
    | (apply List.countP_congr; intro k _)
    | funext k
  cases hek : x.event k with
  | none => rfl
  | some e =>
    cases e with
    | ask c'' q'' =>
      by_cases h1 : x.CrashBetween k j
      · have h2 := (hCB k).mpr h1
        simp only [hek, decide_eq_true h1, decide_eq_true h2]
      · have h2 : ¬ x.CrashBetween k (j + 1) := fun h => h1 ((hCB k).mp h)
        simp only [hek, decide_eq_false h1, decide_eq_false h2]
    | _ => rfl

open Classical in
/-- The receipt count at `j + 1` is the count at `j` plus the contribution of event `j`, when
    crash-betweenness is the same at `j` and at `j + 1`. -/
theorem recvCount_succ_eq {x : Execution} {j : Nat}
    (hCB : ∀ k, x.CrashBetween k (j + 1) ↔ x.CrashBetween k j) (c q : Nat) :
    x.recvCount (j + 1) c q = x.recvCount j c q +
      (if (match x.event j with
           | some (.recv c' m) => (c' == c && m.qid == q) && !(decide (x.CrashBetween j (j + 1)))
           | _ => false) then 1 else 0) := by
  classical
  unfold Execution.recvCount
  rw [List.range_succ, List.countP_append, List.countP_singleton]
  congr 1
  first
    | (apply List.countP_congr; intro k _)
    | funext k
  cases hek : x.event k with
  | none => rfl
  | some e =>
    cases e with
    | recv c'' m =>
      by_cases h1 : x.CrashBetween k j
      · have h2 := (hCB k).mpr h1
        simp only [hek, decide_eq_true h1, decide_eq_true h2]
      · have h2 : ¬ x.CrashBetween k (j + 1) := fun h => h1 ((hCB k).mp h)
        simp only [hek, decide_eq_false h1, decide_eq_false h2]
    | _ => rfl
/-- With a crash at `j`, every earlier ask has a crash between it and `j + 1`: the count is zero. -/
theorem askCount_succ_of_crash {x : Execution} {j : Nat}
    (hj : x.event j = some .crash ∨ x.event j = some .crashWarm)
    (hCB : ∀ k, k < j → x.CrashBetween k (j + 1)) (c q : Nat) :
    x.askCount (j + 1) c q = 0 := by
  classical
  unfold Execution.askCount
  rw [List.countP_eq_zero]
  intro k hk htrue
  have hklt : k < j + 1 := List.mem_range.mp hk
  by_cases hkj : k = j
  · subst hkj
    rcases hj with hj | hj <;> simp only [hj, reduceCtorEq] at htrue
  · have hCBk : x.CrashBetween k (j + 1) := hCB k (by omega)
    cases hek : x.event k with
    | none => simp only [hek, reduceCtorEq] at htrue
    | some e =>
      cases e with
      | ask c' q' => simp only [hek, decide_eq_true hCBk, Bool.not_true, Bool.and_false,
          reduceCtorEq] at htrue
      | _ => simp only [hek, reduceCtorEq] at htrue
/-- With a crash at `j`, every earlier receipt has a crash between it and `j + 1`: the count is zero. -/
theorem recvCount_succ_of_crash {x : Execution} {j : Nat}
    (hj : x.event j = some .crash ∨ x.event j = some .crashWarm)
    (hCB : ∀ k, k < j → x.CrashBetween k (j + 1)) (c q : Nat) :
    x.recvCount (j + 1) c q = 0 := by
  classical
  unfold Execution.recvCount
  rw [List.countP_eq_zero]
  intro k hk htrue
  have hklt : k < j + 1 := List.mem_range.mp hk
  by_cases hkj : k = j
  · subst hkj
    rcases hj with hj | hj <;> simp only [hj, reduceCtorEq] at htrue
  · have hCBk : x.CrashBetween k (j + 1) := hCB k (by omega)
    cases hek : x.event k with
    | none => simp only [hek, reduceCtorEq] at htrue
    | some e =>
      cases e with
      | recv c' m => simp only [hek, decide_eq_true hCBk, Bool.not_true, Bool.and_false,
          reduceCtorEq] at htrue
      | _ => simp only [hek, reduceCtorEq] at htrue
/-- A step that is not an ask reads as no ask event. -/
theorem readStep_ne_ask {s : State} {evs : List Ev} {st : Step}
    (hst : ∀ c' q', st ≠ .ask c' q') : ∀ c' q', readStep s evs st ≠ .ask c' q' := by
  intro c' q' heq
  cases st <;> simp only [readStep] at heq <;> cases heq
  exact (hst _ _) rfl
/-- A step that is not a receipt reads as no receive event. -/
theorem readStep_ne_recv {s : State} {evs : List Ev} {st : Step}
    (hst : ∀ c' (m : Msg), st ≠ .recv c' m) : ∀ c' (m : Msg), readStep s evs st ≠ .recv c' (toMessage m) := by
  intro c' m heq
  cases st with
  | recv c0 m0 => exact (hst c0 m0) rfl
  | _ =>
    simp only [readStep] at heq
    cases heq
/-- The ask count does not change over a step that is not an ask, when no crash enters
between the endpoints. -/
theorem askCount_step_other {dom : Ctx → Domain} {run : Run} {j c q : Nat} {s : State} {evs : List Ev}
    {r : Step}
    (hevj : (readX dom dR run).event j = some (readStep s evs r))
    (hnotask : ∀ c' q', readStep s evs r ≠ .ask c' q')
    (hiff : ∀ k, (readX dom dR run).CrashBetween k (j + 1) ↔ (readX dom dR run).CrashBetween k j) :
    (readX dom dR run).askCount (j + 1) c q = (readX dom dR run).askCount j c q := by
  classical
  cases r with
  | ask c' q' => exact absurd rfl (hnotask c' q')
  | _ =>
    unfold Execution.askCount
    rw [List.range_succ, List.countP_append, List.countP_singleton]
    simp only [hevj, readStep, reduceCtorEq, Bool.false_eq_true, if_false, Nat.add_zero]
    congr 1
    first
      | (apply List.countP_congr; intro k _)
      | funext k
    cases hek : (readX dom dR run).event k with
    | none => rfl
    | some e =>
      cases e with
      | ask c'' q'' =>
        by_cases h1 : (readX dom dR run).CrashBetween k j
        · have h2 := (hiff k).mpr h1
          simp only [hek, decide_eq_true h1, decide_eq_true h2]
        · have h2 : ¬ (readX dom dR run).CrashBetween k (j + 1) :=
            fun h => h1 ((hiff k).mp h)
          simp only [hek, decide_eq_false h1, decide_eq_false h2]
      | _ => rfl

/-- The receive count does not change over a step that is not a receipt, when no crash enters
between the endpoints. -/
theorem recvCount_step_other {dom : Ctx → Domain} {run : Run} {j c q : Nat} {s : State} {evs : List Ev}
    {r : Step}
    (hevj : (readX dom dR run).event j = some (readStep s evs r))
    (hnotrecv : ∀ c' (m : Msg), readStep s evs r ≠ .recv c' (toMessage m))
    (hiff : ∀ k, (readX dom dR run).CrashBetween k (j + 1) ↔ (readX dom dR run).CrashBetween k j) :
    (readX dom dR run).recvCount (j + 1) c q = (readX dom dR run).recvCount j c q := by
  classical
  cases r with
  | recv c' m => exact absurd rfl (hnotrecv c' m)
  | _ =>
    unfold Execution.recvCount
    rw [List.range_succ, List.countP_append, List.countP_singleton]
    simp only [hevj, readStep, reduceCtorEq, Bool.false_eq_true, if_false, Nat.add_zero]
    congr 1
    first
      | (apply List.countP_congr; intro k _)
      | funext k
    cases hek : (readX dom dR run).event k with
    | none => rfl
    | some e =>
      cases e with
      | recv c'' m =>
        by_cases h1 : (readX dom dR run).CrashBetween k j
        · have h2 := (hiff k).mpr h1
          simp only [hek, decide_eq_true h1, decide_eq_true h2]
        · have h2 : ¬ (readX dom dR run).CrashBetween k (j + 1) :=
            fun h => h1 ((hiff k).mp h)
          simp only [hek, decide_eq_false h1, decide_eq_false h2]
      | _ => rfl
/-- The counts B makes at an event of the reading (asks and receipts of one context and question in
    this start) are the counts A keeps (`askedBy`, `received`). -/
theorem counts_agree {dom : Ctx → Domain} {run : Run} (c : Ctx) (q : Nat)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ j, j < run.length →
      (readX dom dR run).askCount j c q =
        (((State.empty dom dR).after (run.take j)).askedBy).count (c, q) ∧
      (readX dom dR run).recvCount j c q =
        (((State.empty dom dR).after (run.take j)).received).countP
          (fun p => p.1 == c && p.2.qid == q) := by
  classical
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Execution.askCount, Execution.recvCount, List.range_zero, List.countP_nil,
      List.take_zero, State.after, List.foldl_nil, State.empty, List.count_nil]
    exact ⟨True.intro, True.intro⟩
  | succ j ih =>
    intro hj
    have hj' : j < run.length := by omega
    obtain ⟨ihA, ihR⟩ := ih hj'
    have hstepEq : run[j]? = some run[j] := List.getElem?_eq_getElem hj'
    have hCB : ∀ k, k < j → ((readX dom dR run).CrashBetween k (j + 1) ↔
        (readX dom dR run).CrashBetween k j) ∨ (run[j] = .crash ∨ run[j] = .crashWarm) := by
      intro k hk
      by_cases hc : run[j] = .crash ∨ run[j] = .crashWarm
      · exact Or.inr hc
      · left
        rw [crashBetween_readX (by omega) hj, crashBetween_readX (by omega) hj']
        constructor
        · rintro ⟨m, hm1, hm2, hm3⟩
          by_cases hmj : m = j
          · subst hmj
            rcases hm3 with hm3 | hm3
            · exact (hc (Or.inl (Option.some.inj (hstepEq.symm.trans hm3)))).elim
            · exact (hc (Or.inr (Option.some.inj (hstepEq.symm.trans hm3)))).elim
          · exact ⟨m, hm1, by omega, hm3⟩
        · rintro ⟨m, hm1, hm2, hm3⟩
          exact ⟨m, hm1, by omega, hm3⟩
    by_cases hcrash : run[j] = .crash
    · have hevj : (readX dom dR run).event j = some .crash :=
        reading_at_step (s₀ := State.empty dom dR) (run := run) (k := j) (r := Step.crash)
          (by rw [hstepEq, hcrash])
      constructor
      · have hB : (readX dom dR run).askCount (j + 1) c q = 0 :=
          askCount_succ_of_crash (Or.inl hevj)
            (fun k hk => (crashBetween_readX (by omega) hj).mpr
              ⟨j, by omega, by omega, Or.inl (by rw [hstepEq, hcrash])⟩) c q
        have hA0 : (((State.empty dom dR).after (run.take (j + 1))).askedBy).count (c, q) = 0 := by
          rw [after_succ _ run hj', hcrash]
          rfl
        rw [hB, hA0]
      · have hB : (readX dom dR run).recvCount (j + 1) c q = 0 :=
          recvCount_succ_of_crash (Or.inl hevj)
            (fun k hk => (crashBetween_readX (by omega) hj).mpr
              ⟨j, by omega, by omega, Or.inl (by rw [hstepEq, hcrash])⟩) c q
        have hA0 : (((State.empty dom dR).after (run.take (j + 1))).received).countP
            (fun p => p.1 == c && p.2.qid == q) = 0 := by
          rw [after_succ _ run hj', hcrash]
          rfl
        rw [hB, hA0]
    by_cases hcrashWarm : run[j] = .crashWarm
    · have hevj : (readX dom dR run).event j = some .crashWarm :=
        reading_at_step (s₀ := State.empty dom dR) (run := run) (k := j) (r := Step.crashWarm)
          (by rw [hstepEq, hcrashWarm])
      constructor
      · have hB : (readX dom dR run).askCount (j + 1) c q = 0 :=
          askCount_succ_of_crash (Or.inr hevj)
            (fun k hk => (crashBetween_readX (by omega) hj).mpr
              ⟨j, by omega, by omega, Or.inr (by rw [hstepEq, hcrashWarm])⟩) c q
        have hA0 : (((State.empty dom dR).after (run.take (j + 1))).askedBy).count (c, q) = 0 := by
          rw [after_succ _ run hj', hcrashWarm]
          rfl
        rw [hB, hA0]
      · have hB : (readX dom dR run).recvCount (j + 1) c q = 0 :=
          recvCount_succ_of_crash (Or.inr hevj)
            (fun k hk => (crashBetween_readX (by omega) hj).mpr
              ⟨j, by omega, by omega, Or.inr (by rw [hstepEq, hcrashWarm])⟩) c q
        have hA0 : (((State.empty dom dR).after (run.take (j + 1))).received).countP
            (fun p => p.1 == c && p.2.qid == q) = 0 := by
          rw [after_succ _ run hj', hcrashWarm]
          rfl
        rw [hB, hA0]
    · have hCBiff : ∀ k, k < j → ((readX dom dR run).CrashBetween k (j + 1) ↔
          (readX dom dR run).CrashBetween k j) :=
        fun k hk => (hCB k hk).resolve_right (fun h => h.elim hcrash hcrashWarm)
      have hCBiffAll : ∀ k, (readX dom dR run).CrashBetween k (j + 1) ↔
          (readX dom dR run).CrashBetween k j := by
        intro k
        by_cases hk : k < j
        · exact hCBiff k hk
        · constructor
          · rintro ⟨m, hm, h1, h2⟩
            exfalso
            have h3 := hb_lt_readX h1
            have h4 := hb_lt_readX h2
            omega
          · rintro ⟨m, hm, h1, h2⟩
            exfalso
            have h3 := hb_lt_readX h1
            have h4 := hb_lt_readX h2
            omega
      cases hst : run[j] with
      | crash => exact absurd hst hcrash
      | ask c' q' =>
        have hevj : (readX dom dR run).event j = some (.ask c' q') :=
          reading_at_step (s₀ := State.empty dom dR) (run := run) (k := j) (r := Step.ask c' q')
            (by rw [hstepEq, hst])
        have hncj : ¬ (readX dom dR run).CrashBetween j (j + 1) := by
          rw [crashBetween_readX hj' hj]
          rintro ⟨m, hm1, hm2, _⟩
          omega
        constructor
        · have hstepA : (readX dom dR run).askCount (j + 1) c q =
              (readX dom dR run).askCount j c q + (if c' == c && q' == q then 1 else 0) := by
            rw [askCount_succ_eq hCBiffAll]
            simp only [hevj, decide_eq_false hncj, Bool.not_false, Bool.and_true]
          have hstepA' : (((State.empty dom dR).after (run.take (j + 1))).askedBy).count (c, q) =
              (((State.empty dom dR).after (run.take j)).askedBy).count (c, q) +
                (if c' == c && q' == q then 1 else 0) := by
            rw [after_succ _ run hj', askedBy_count_apply ⟨hcrash, hcrashWarm⟩ (fun snap heq => absurd (hst.symm.trans heq) (by simp only [reduceCtorEq, not_false_eq_true])) c q, hst]
            rfl
          rw [hstepA, ihA, hstepA']
        · have hstepR : (readX dom dR run).recvCount (j + 1) c q =
              (readX dom dR run).recvCount j c q := by
            rw [recvCount_succ_eq hCBiffAll]
            simp only [hevj, reduceCtorEq, Bool.false_eq_true, if_false, Nat.add_zero]
          have hstepR' : (((State.empty dom dR).after (run.take (j + 1))).received).countP
                (fun p => p.1 == c && p.2.qid == q) =
              (((State.empty dom dR).after (run.take j)).received).countP
                (fun p => p.1 == c && p.2.qid == q) := by
            rw [after_succ _ run hj', received_countP_apply ⟨hcrash, hcrashWarm⟩ (fun snap heq => absurd (hst.symm.trans heq) (by simp only [reduceCtorEq, not_false_eq_true])) c q, hst]
            simp only [recvPred, Bool.false_eq_true, if_false, Nat.add_zero]
          rw [hstepR, ihR, hstepR']
      | recv c' m =>
        have hevj : (readX dom dR run).event j = some (.recv c' (toMessage m)) :=
          reading_at_step (s₀ := State.empty dom dR) (run := run) (k := j) (r := Step.recv c' m)
            (by rw [hstepEq, hst])
        have hncj : ¬ (readX dom dR run).CrashBetween j (j + 1) := by
          rw [crashBetween_readX hj' hj]
          rintro ⟨m, hm1, hm2, _⟩
          omega
        constructor
        · have hstepA : (readX dom dR run).askCount (j + 1) c q =
              (readX dom dR run).askCount j c q := by
            rw [askCount_succ_eq hCBiffAll]
            simp only [hevj, reduceCtorEq, Bool.false_eq_true, if_false, Nat.add_zero]
          have hstepA' : (((State.empty dom dR).after (run.take (j + 1))).askedBy).count (c, q) =
              (((State.empty dom dR).after (run.take j)).askedBy).count (c, q) := by
            rw [after_succ _ run hj', askedBy_count_apply ⟨hcrash, hcrashWarm⟩ (fun snap heq => absurd (hst.symm.trans heq) (by simp only [reduceCtorEq, not_false_eq_true])) c q, hst]
            simp only [askPred, Bool.false_eq_true, if_false, Nat.add_zero]
          rw [hstepA, ihA, hstepA']
        · have hstepR : (readX dom dR run).recvCount (j + 1) c q =
              (readX dom dR run).recvCount j c q + (if c' == c && m.qid == q then 1 else 0) := by
            rw [recvCount_succ_eq hCBiffAll]
            simp only [hevj, toMessage, decide_eq_false hncj, Bool.not_false, Bool.and_true]
          have hstepR' : (((State.empty dom dR).after (run.take (j + 1))).received).countP
                (fun p => p.1 == c && p.2.qid == q) =
              (((State.empty dom dR).after (run.take j)).received).countP
                (fun p => p.1 == c && p.2.qid == q) +
                (if c' == c && m.qid == q then 1 else 0) := by
            rw [after_succ _ run hj', received_countP_apply
              ⟨hcrash, hcrashWarm⟩
              (fun snap heq => hres snap (List.mem_of_getElem? (by rw [List.getElem?_eq_getElem hj', heq]))) c q, hst]
            rfl
          rw [hstepR, ihR, hstepR']
      | _ =>
        have hevj : (readX dom dR run).event j =
            some (readStep ((State.empty dom dR).after (run.take j))
              (readRun (State.empty dom dR) [] (run.take j)) run[j]) :=
          reading_at_step (s₀ := State.empty dom dR) (run := run) (k := j) hstepEq
        constructor
        · have hstepA : (readX dom dR run).askCount (j + 1) c q =
              (readX dom dR run).askCount j c q := by
            rw [askCount_succ_eq hCBiffAll]
            simp only [hevj, hst, readStep, reduceCtorEq, Bool.false_eq_true, if_false, Nat.add_zero]
          have hstepA' : (((State.empty dom dR).after (run.take (j + 1))).askedBy).count (c, q) =
              (((State.empty dom dR).after (run.take j)).askedBy).count (c, q) := by
            rw [after_succ _ run hj', askedBy_count_apply
              ⟨hcrash, hcrashWarm⟩
              (fun snap heq => hres snap (List.mem_of_getElem? (by rw [List.getElem?_eq_getElem hj', heq]))) c q]
            simp only [hst, askPred, Bool.false_eq_true, if_false, Nat.add_zero]
          rw [hstepA, ihA, hstepA']
        · have hstepR : (readX dom dR run).recvCount (j + 1) c q =
              (readX dom dR run).recvCount j c q := by
            rw [recvCount_succ_eq hCBiffAll]
            simp only [hevj, hst, readStep, reduceCtorEq, Bool.false_eq_true, if_false, Nat.add_zero]
          have hstepR' : (((State.empty dom dR).after (run.take (j + 1))).received).countP
                (fun p => p.1 == c && p.2.qid == q) =
              (((State.empty dom dR).after (run.take j)).received).countP
                (fun p => p.1 == c && p.2.qid == q) := by
            rw [after_succ _ run hj', received_countP_apply
              ⟨hcrash, hcrashWarm⟩
              (fun snap heq => hres snap (List.mem_of_getElem? (by rw [List.getElem?_eq_getElem hj', heq]))) c q]
            simp only [hst, recvPred, Bool.false_eq_true, if_false, Nat.add_zero]
          rw [hstepR, ihR, hstepR']