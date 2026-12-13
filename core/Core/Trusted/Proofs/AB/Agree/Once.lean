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

theorem apply_asked_mono (s : State) (r : Step) (hr : r ≠ .crash) {q : Nat} (h : q ∈ s.asked) :
    q ∈ (Step.apply s r).asked := by
  cases r <;> first | exact h | exact List.mem_append_left _ h | exact absurd rfl hr

/-- A property that every step but a crash keeps holds from `a` on while no crash comes. -/
theorem keeps_until_crash (s₀ : State) (run : Run) (P : State → Prop)
    (hP : ∀ s r, r ≠ .crash → P s → P (Step.apply s r)) {a : Nat} (h : P (s₀.after (run.take a))) :
    ∀ k, a + k ≤ run.length → (∀ m, a ≤ m → m < a + k → run[m]? ≠ some .crash) →
      P (s₀.after (run.take (a + k))) := by
  intro k
  induction k with
  | zero => exact fun _ _ => h
  | succ k ih =>
    intro hk hnc
    rw [← Nat.add_assoc, after_succ _ run (by omega)]
    refine hP _ _ (fun hc => hnc (a + k) (by omega) (by omega) ?_) (ih (by omega) fun m h1 h2 => hnc m h1 (by omega))
    rw [List.getElem?_eq_getElem (by omega), hc]

/-- Two events of the reading that some steps of A between them cannot reach without a crash have a crash
    between them. -/
theorem crash_between_of {dom : Ctx → Domain} {run : Run} {i j : Nat} (hij : i < j)
    (hi : ((readRun (State.empty dom dR) [] run)[i]?).isSome = true)
    (hj : ((readRun (State.empty dom dR) [] run)[j]?).isSome = true)
    (hc : ∃ k, i < k ∧ k < j ∧ run[k]? = some .crash) : (readX dom dR run).CrashBetween i j := by
  obtain ⟨k, h1, h2, h3⟩ := hc
  obtain ⟨hk, hrk⟩ := List.getElem?_eq_some_iff.mp h3
  have hk3 : (readRun (State.empty dom dR) [] run)[k]? = some .crash := by
    rw [readRun_get _ run k hk, hrk]
    rfl
  exact ⟨k, hk3, hb_to_crash h1 hi hk3, hb_from_crash h2 hk3 hj⟩

/-- The step is an ask of context `c` to question `q`. -/
def askPred (c : Ctx) (q : Nat) : Step → Bool
  | .ask c' q' => c' == c && q' == q
  | _ => false

/-- The step is a receipt of context `c` to question `q`. -/
def recvPred (c : Ctx) (q : Nat) : Step → Bool
  | .recv c' m => c' == c && m.qid == q
  | _ => false

theorem askedBy_count_apply {s : State} {r : Step} (hr : r ≠ .crash) (c : Ctx) (q : Nat) :
    ((Step.apply s r).askedBy).count (c, q) =
      s.askedBy.count (c, q) + (if askPred c q r then 1 else 0) := by
  cases r with
  | crash => exact absurd rfl hr
  | ask c' q' =>
    by_cases h : c' = c ∧ q' = q
    · obtain ⟨rfl, rfl⟩ := h
      simp only [Step.apply, askPred, List.count_append, List.count_cons, List.count_nil,
        beq_self_eq_true, eq_self_iff_true, if_true, Bool.true_and, Nat.zero_add]
    · simp only [Step.apply, askPred, List.count_append, List.count_cons, List.count_nil,
        beq_iff_eq, Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq, h, if_false, Nat.add_zero]
  | _ => simp only [Step.apply, State.charge, askPred, Bool.false_eq_true, if_false, Nat.add_zero]

theorem received_countP_apply {s : State} {r : Step} (hr : r ≠ .crash) (c : Ctx) (q : Nat) :
    ((Step.apply s r).received).countP (fun p => p.1 == c && p.2.qid == q) =
      s.received.countP (fun p => p.1 == c && p.2.qid == q) + (if recvPred c q r then 1 else 0) := by
  cases r with
  | crash => exact absurd rfl hr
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
    rcases hs with h | hs | h | h | h
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt⟩ := h
      exact hlt
    · exact hs.1
    · obtain ⟨_, _, _, _, hlt, _, _, _, _⟩ := h
      exact hlt
    · obtain ⟨_, _, _, _, hlt⟩ := h
      exact hlt
    · exact h.1
  | trans _ _ h1 h2 => omega

/-- A crash lies between two events of the reading exactly when a crash step of A lies between them. -/
theorem crashBetween_readX {dom : Ctx → Domain} {run : Run} {k j : Nat}
    (hk : k < run.length) (hj : j < run.length) :
    (readX dom dR run).CrashBetween k j ↔ ∃ m, k < m ∧ m < j ∧ run[m]? = some .crash := by
  constructor
  · rintro ⟨m, hm, h1, h2⟩
    exact ⟨m, hb_lt_readX h1, hb_lt_readX h2, (crash_reading (dom := dom) (run := run)).mpr hm⟩
  · rintro ⟨m, h1, h2, hm⟩
    have hks : ((readRun (State.empty dom dR) [] run)[k]?).isSome = true :=
      isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
    have hjs : ((readRun (State.empty dom dR) [] run)[j]?).isSome = true :=
      isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
    exact crash_between_of (by omega) hks hjs ⟨m, h1, h2, hm⟩

/-- The counts B makes at an event of the reading (asks and receipts of one context and question in
    this start) are the counts A keeps (`askedBy`, `received`). -/
theorem counts_agree {dom : Ctx → Domain} {run : Run} (c : Ctx) (q : Nat) :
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
        (readX dom dR run).CrashBetween k j) ∨ run[j] = .crash := by
      intro k hk
      by_cases hc : run[j] = .crash
      · exact Or.inr hc
      · left
        rw [crashBetween_readX (by omega) hj, crashBetween_readX (by omega) hj']
        constructor
        · rintro ⟨m, hm1, hm2, hm3⟩
          by_cases hmj : m = j
          · subst hmj
            exact absurd (Option.some.inj (hstepEq.symm.trans hm3)) hc
          · exact ⟨m, hm1, by omega, hm3⟩
        · rintro ⟨m, hm1, hm2, hm3⟩
          exact ⟨m, hm1, by omega, hm3⟩
    by_cases hcrash : run[j] = .crash
    · have hevj : (readX dom dR run).event j = some .crash :=
        reading_at_step (s₀ := State.empty dom dR) (run := run) (k := j) (r := Step.crash)
          (by rw [hstepEq, hcrash])
      constructor
      · have hB : (readX dom dR run).askCount (j + 1) c q = 0 := by
          unfold Execution.askCount
          rw [List.countP_eq_zero]
          intro k hk htrue
          have hklt : k < j + 1 := List.mem_range.mp hk
          by_cases hkj : k = j
          · subst hkj
            simp only [hevj, reduceCtorEq] at htrue
          · have hCBk : (readX dom dR run).CrashBetween k (j + 1) :=
              (crashBetween_readX (by omega) hj).mpr ⟨j, by omega, by omega, by rw [hstepEq, hcrash]⟩
            cases hek : (readX dom dR run).event k with
            | none => simp only [hek, reduceCtorEq] at htrue
            | some e =>
              cases e with
              | ask c' q' => simp only [hek, decide_eq_true hCBk, Bool.not_true, Bool.and_false,
                  reduceCtorEq] at htrue
              | _ => simp only [hek, reduceCtorEq] at htrue
        have hA0 : (((State.empty dom dR).after (run.take (j + 1))).askedBy).count (c, q) = 0 := by
          rw [after_succ _ run hj', hcrash]
          rfl
        rw [hB, hA0]
      · have hB : (readX dom dR run).recvCount (j + 1) c q = 0 := by
          unfold Execution.recvCount
          rw [List.countP_eq_zero]
          intro k hk htrue
          have hklt : k < j + 1 := List.mem_range.mp hk
          by_cases hkj : k = j
          · subst hkj
            simp only [hevj, reduceCtorEq] at htrue
          · have hCBk : (readX dom dR run).CrashBetween k (j + 1) :=
              (crashBetween_readX (by omega) hj).mpr ⟨j, by omega, by omega, by rw [hstepEq, hcrash]⟩
            cases hek : (readX dom dR run).event k with
            | none => simp only [hek, reduceCtorEq] at htrue
            | some e =>
              cases e with
              | recv c' m => simp only [hek, decide_eq_true hCBk, Bool.not_true, Bool.and_false,
                  reduceCtorEq] at htrue
              | _ => simp only [hek, reduceCtorEq] at htrue
        have hA0 : (((State.empty dom dR).after (run.take (j + 1))).received).countP
            (fun p => p.1 == c && p.2.qid == q) = 0 := by
          rw [after_succ _ run hj', hcrash]
          rfl
        rw [hB, hA0]
    · have hCBiff : ∀ k, k < j → ((readX dom dR run).CrashBetween k (j + 1) ↔
          (readX dom dR run).CrashBetween k j) :=
        fun k hk => (hCB k hk).resolve_right hcrash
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
            unfold Execution.askCount
            rw [List.range_succ, List.countP_append, List.countP_singleton]
            simp only [hevj, decide_eq_false hncj, Bool.not_false, Bool.and_true]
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
                · have h2 := (hCBiffAll k).mpr h1
                  simp only [hek, decide_eq_true h1, decide_eq_true h2]
                · have h2 : ¬ (readX dom dR run).CrashBetween k (j + 1) :=
                    fun h => h1 ((hCBiffAll k).mp h)
                  simp only [hek, decide_eq_false h1, decide_eq_false h2]
              | _ => rfl
          have hstepA' : (((State.empty dom dR).after (run.take (j + 1))).askedBy).count (c, q) =
              (((State.empty dom dR).after (run.take j)).askedBy).count (c, q) +
                (if c' == c && q' == q then 1 else 0) := by
            rw [after_succ _ run hj', hst, askedBy_count_apply (by intro h; cases h) c q]
            rfl
          rw [hstepA, ihA, hstepA']
        · have hstepR : (readX dom dR run).recvCount (j + 1) c q =
              (readX dom dR run).recvCount j c q := by
            unfold Execution.recvCount
            rw [List.range_succ, List.countP_append, List.countP_singleton]
            simp only [hevj, reduceCtorEq, Bool.false_eq_true, if_false, Nat.add_zero]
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
                · have h2 := (hCBiffAll k).mpr h1
                  simp only [hek, decide_eq_true h1, decide_eq_true h2]
                · have h2 : ¬ (readX dom dR run).CrashBetween k (j + 1) :=
                    fun h => h1 ((hCBiffAll k).mp h)
                  simp only [hek, decide_eq_false h1, decide_eq_false h2]
              | _ => rfl
          have hstepR' : (((State.empty dom dR).after (run.take (j + 1))).received).countP
                (fun p => p.1 == c && p.2.qid == q) =
              (((State.empty dom dR).after (run.take j)).received).countP
                (fun p => p.1 == c && p.2.qid == q) := by
            rw [after_succ _ run hj', hst, received_countP_apply (by intro h; cases h) c q]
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
            unfold Execution.askCount
            rw [List.range_succ, List.countP_append, List.countP_singleton]
            simp only [hevj, reduceCtorEq, Bool.false_eq_true, if_false, Nat.add_zero]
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
                · have h2 := (hCBiffAll k).mpr h1
                  simp only [hek, decide_eq_true h1, decide_eq_true h2]
                · have h2 : ¬ (readX dom dR run).CrashBetween k (j + 1) :=
                    fun h => h1 ((hCBiffAll k).mp h)
                  simp only [hek, decide_eq_false h1, decide_eq_false h2]
              | _ => rfl
          have hstepA' : (((State.empty dom dR).after (run.take (j + 1))).askedBy).count (c, q) =
              (((State.empty dom dR).after (run.take j)).askedBy).count (c, q) := by
            rw [after_succ _ run hj', hst, askedBy_count_apply (by intro h; cases h) c q]
            simp only [askPred, Bool.false_eq_true, if_false, Nat.add_zero]
          rw [hstepA, ihA, hstepA']
        · have hstepR : (readX dom dR run).recvCount (j + 1) c q =
              (readX dom dR run).recvCount j c q + (if c' == c && m.qid == q then 1 else 0) := by
            unfold Execution.recvCount
            rw [List.range_succ, List.countP_append, List.countP_singleton]
            simp only [hevj, decide_eq_false hncj, Bool.not_false, Bool.and_true]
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
                · have h2 := (hCBiffAll k).mpr h1
                  simp only [hek, decide_eq_true h1, decide_eq_true h2]
                · have h2 : ¬ (readX dom dR run).CrashBetween k (j + 1) :=
                    fun h => h1 ((hCBiffAll k).mp h)
                  simp only [hek, decide_eq_false h1, decide_eq_false h2]
              | _ => rfl
          have hstepR' : (((State.empty dom dR).after (run.take (j + 1))).received).countP
                (fun p => p.1 == c && p.2.qid == q) =
              (((State.empty dom dR).after (run.take j)).received).countP
                (fun p => p.1 == c && p.2.qid == q) +
                (if c' == c && m.qid == q then 1 else 0) := by
            rw [after_succ _ run hj', hst, received_countP_apply (by intro h; cases h) c q]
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
            unfold Execution.askCount
            rw [List.range_succ, List.countP_append, List.countP_singleton]
            simp only [hevj, hst, readStep, reduceCtorEq, Bool.false_eq_true, if_false, Nat.add_zero]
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
                · have h2 := (hCBiffAll k).mpr h1
                  simp only [hek, decide_eq_true h1, decide_eq_true h2]
                · have h2 : ¬ (readX dom dR run).CrashBetween k (j + 1) :=
                    fun h => h1 ((hCBiffAll k).mp h)
                  simp only [hek, decide_eq_false h1, decide_eq_false h2]
              | _ => rfl
          have hstepA' : (((State.empty dom dR).after (run.take (j + 1))).askedBy).count (c, q) =
              (((State.empty dom dR).after (run.take j)).askedBy).count (c, q) := by
            rw [after_succ _ run hj', askedBy_count_apply
              (fun h => by rw [hst] at h; cases h) c q]
            simp only [hst, askPred, Bool.false_eq_true, if_false, Nat.add_zero]
          rw [hstepA, ihA, hstepA']
        · have hstepR : (readX dom dR run).recvCount (j + 1) c q =
              (readX dom dR run).recvCount j c q := by
            unfold Execution.recvCount
            rw [List.range_succ, List.countP_append, List.countP_singleton]
            simp only [hevj, hst, readStep, reduceCtorEq, Bool.false_eq_true, if_false, Nat.add_zero]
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
                · have h2 := (hCBiffAll k).mpr h1
                  simp only [hek, decide_eq_true h1, decide_eq_true h2]
                · have h2 : ¬ (readX dom dR run).CrashBetween k (j + 1) :=
                    fun h => h1 ((hCBiffAll k).mp h)
                  simp only [hek, decide_eq_false h1, decide_eq_false h2]
              | _ => rfl
          have hstepR' : (((State.empty dom dR).after (run.take (j + 1))).received).countP
                (fun p => p.1 == c && p.2.qid == q) =
              (((State.empty dom dR).after (run.take j)).received).countP
                (fun p => p.1 == c && p.2.qid == q) := by
            rw [after_succ _ run hj', received_countP_apply
              (fun h => by rw [hst] at h; cases h) c q]
            simp only [hst, recvPred, Bool.false_eq_true, if_false, Nat.add_zero]
          rw [hstepR, ihR, hstepR']

/-- A context of the reading of a run with answer provenance asks each question only when no question
    of the same context to the same question is still unanswered. -/
theorem agree_askOnce {dom : Ctx → Domain} {run : Run} (h : AskProvenance (State.empty dom dR) run) :
    AskOnce (readX dom dR run) := by
  intro j c q hj
  obtain ⟨hki, hsi⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hrj : run[j] = .ask c q := by
    revert hsi
    generalize run[j] = r
    intro hsi
    cases r <;> cases hsi
    rfl
  have hcnt := counts_agree (dR := dR) (c := c) (q := q) (dom := dom) (run := run) j hki
  rw [hcnt.1, hcnt.2]
  have hap := allSteps_at h hki
  rw [hrj] at hap
  exact hap

theorem started_zero (dom : Ctx → Domain) (run : Run) :
    ∀ n, n ≤ run.length → ((State.empty dom dR).after (run.take n)).started 0 = true := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [after_succ _ run (by omega)]
    by_cases hc : run[n] = .crash
    · rw [hc]
      rfl
    · exact apply_started _ hc (ih (by omega))

theorem spawn_crash {dom : Ctx → Domain} {run : Run} (h : Confinement (State.empty dom dR) run) {i j : Nat}
    {c₁ c₂ c' : Ctx} {d₁ d₂ : Nat} (hi : (readX dom dR run).event i = some (.spawn c₁ c' d₁))
    (hj : (readX dom dR run).event j = some (.spawn c₂ c' d₂)) (hij : i < j) : (readX dom dR run).CrashBetween i j := by
  obtain ⟨hki, hsi⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  obtain ⟨hkj, hsj⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hri : run[i] = .spawn c₁ c' d₁ := by
    revert hsi
    generalize run[i] = r
    intro hsi
    cases r <;> cases hsi
    rfl
  have hrj : run[j] = .spawn c₂ c' d₂ := by
    revert hsj
    generalize run[j] = r
    intro hsj
    cases r <;> cases hsj
    rfl
  have hiS : ((readRun (State.empty dom dR) [] run)[i]?).isSome = true := by
    rw [show (readRun (State.empty dom dR) [] run)[i]? = _ from hi]
    rfl
  have hjS : ((readRun (State.empty dom dR) [] run)[j]?).isSome = true := by
    rw [show (readRun (State.empty dom dR) [] run)[j]? = _ from hj]
    rfl
  by_cases hc : ∃ k, i < k ∧ k < j ∧ run[k]? = some .crash
  · exact crash_between_of hij hiS hjS hc
  · exfalso
    have hin : ((State.empty dom dR).after (run.take (i + 1))).started c' = true := by
      rw [after_succ _ run hki, hri]
      show (upd _ c' true) c' = true
      unfold upd
      rw [if_pos rfl]
    have hst := keeps_until_crash _ run (fun s => s.started c' = true) (fun s r hr h => apply_started r hr h) hin
      (j - (i + 1)) (by omega) (fun m h1 h2 h3 => hc ⟨m, by omega, by omega, h3⟩)
    rw [show i + 1 + (j - (i + 1)) = j by omega] at hst
    have hcf := allSteps_at h hkj
    rw [hrj] at hcf
    change ((State.empty dom dR).after (run.take j)).started c' = false at hcf
    rw [hst] at hcf
    cases hcf

/-- No context of the reading of a confined run is spawned twice in one start, and context `0` never. -/
theorem agree_spawnOnce {dom : Ctx → Domain} {run : Run} (h : Confinement (State.empty dom dR) run) :
    SpawnsConfined (readX dom dR run) (fun _ => false) := by
  refine ⟨fun i c d he => ?_, fun i j c₁ c₂ c' d₁ d₂ hi hj hne => ?_, fun j c c' hs he => ?_⟩
  · obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hr : run[i] = .spawn c 0 d := by
      revert hs
      generalize run[i] = r
      intro hs
      cases r <;> cases hs
      rfl
    have hcf := allSteps_at h hk
    rw [hr] at hcf
    change ((State.empty dom dR).after (run.take i)).started 0 = false at hcf
    rw [started_zero dom run i (Nat.le_of_lt hk)] at hcf
    cases hcf
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact Or.inl (spawn_crash h hi hj hlt)
    · exact Or.inr (spawn_crash h hj hi hlt)
  · obtain ⟨hk, hst⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[j]? = _)
    have hr : run[j] = .preempt c c' := by
      revert hst
      generalize run[j] = r
      intro hst
      cases r <;> cases hst
      rfl
    have hcf := allSteps_at h hk
    rw [hr] at hcf
    change ((State.empty dom dR).after (run.take j)).spawner c' = some c at hcf
    obtain ⟨k, d, hkj, hrk, hnk⟩ := spawner_origin dom run c c' j (Nat.le_of_lt hk) hcf
    refine ⟨rfl, k, d, reading_at_step hrk, hkj, fun m h1 h2 hm => ?_⟩
    obtain ⟨hml, hme⟩ := reading_at hm
    exact hnk m h1 h2 (by rw [List.getElem?_eq_getElem hml, readStep_crash_inv hme.symm])

/-- The reading of a confined run that keeps outside clearance forces out no context of a declared device. -/
theorem agree_spawnsConfined {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : Confinement (State.empty dom dR) run)
    (hoc : Gabbro.Core.Ref.OutsideCleared decl hw (State.empty dom dR) run) :
    SpawnsConfined (readX dom dR run) decl.device := by
  obtain ⟨h1, h2, h3⟩ := agree_spawnOnce h
  refine ⟨h1, h2, fun j c c' hs he => ⟨?_, (h3 j c c' hs he).2⟩⟩
  obtain ⟨hk, hst⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hr : run[j] = .preempt c c' := by
    revert hst
    generalize run[j] = r
    intro hst
    cases r <;> cases hst
    rfl
  have ho := allSteps_at hoc hk
  rw [hr] at ho
  exact ho

end Gabbro.Core.AB
