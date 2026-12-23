module

public import Core.Trusted.Proofs.AB.Agree.Simple.SimpleB
public import Core.Trusted.Proofs.AB.OnceCountsA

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

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}
/-- The counts B makes at an event of the reading (asks and receipts of one context and question in
    this start) are the counts A keeps (`askedBy`, `received`). -/
theorem counts_agree {dom : Ctx → Domain} {run : Run} (c : Ctx) (q : Nat)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ j, j < run.length →
      (readX dom dR ua run).askCount j c q =
        (((State.empty dom dR).after (run.take j)).askedBy).count (c, q) ∧
      (readX dom dR ua run).recvCount j c q =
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
    have hCB : ∀ k, k < j → ((readX dom dR ua run).CrashBetween k (j + 1) ↔
        (readX dom dR ua run).CrashBetween k j) ∨ (run[j] = .crash ∨ run[j] = .crashWarm) := by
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
    · have hevj : (readX dom dR ua run).event j = some .crash :=
        reading_at_step (s₀ := State.empty dom dR) (run := run) (k := j) (r := Step.crash)
          (by rw [hstepEq, hcrash])
      constructor
      · have hB : (readX dom dR ua run).askCount (j + 1) c q = 0 :=
          askCount_succ_of_crash (Or.inl hevj)
            (fun k hk => (crashBetween_readX (by omega) hj).mpr
              ⟨j, by omega, by omega, Or.inl (by rw [hstepEq, hcrash])⟩) c q
        have hA0 : (((State.empty dom dR).after (run.take (j + 1))).askedBy).count (c, q) = 0 := by
          rw [after_succ _ run hj', hcrash]
          rfl
        rw [hB, hA0]
      · have hB : (readX dom dR ua run).recvCount (j + 1) c q = 0 :=
          recvCount_succ_of_crash (Or.inl hevj)
            (fun k hk => (crashBetween_readX (by omega) hj).mpr
              ⟨j, by omega, by omega, Or.inl (by rw [hstepEq, hcrash])⟩) c q
        have hA0 : (((State.empty dom dR).after (run.take (j + 1))).received).countP
            (fun p => p.1 == c && p.2.qid == q) = 0 := by
          rw [after_succ _ run hj', hcrash]
          rfl
        rw [hB, hA0]
    by_cases hcrashWarm : run[j] = .crashWarm
    · have hevj : (readX dom dR ua run).event j = some .crashWarm :=
        reading_at_step (s₀ := State.empty dom dR) (run := run) (k := j) (r := Step.crashWarm)
          (by rw [hstepEq, hcrashWarm])
      constructor
      · have hB : (readX dom dR ua run).askCount (j + 1) c q = 0 :=
          askCount_succ_of_crash (Or.inr hevj)
            (fun k hk => (crashBetween_readX (by omega) hj).mpr
              ⟨j, by omega, by omega, Or.inr (by rw [hstepEq, hcrashWarm])⟩) c q
        have hA0 : (((State.empty dom dR).after (run.take (j + 1))).askedBy).count (c, q) = 0 := by
          rw [after_succ _ run hj', hcrashWarm]
          rfl
        rw [hB, hA0]
      · have hB : (readX dom dR ua run).recvCount (j + 1) c q = 0 :=
          recvCount_succ_of_crash (Or.inr hevj)
            (fun k hk => (crashBetween_readX (by omega) hj).mpr
              ⟨j, by omega, by omega, Or.inr (by rw [hstepEq, hcrashWarm])⟩) c q
        have hA0 : (((State.empty dom dR).after (run.take (j + 1))).received).countP
            (fun p => p.1 == c && p.2.qid == q) = 0 := by
          rw [after_succ _ run hj', hcrashWarm]
          rfl
        rw [hB, hA0]
    · have hCBiff : ∀ k, k < j → ((readX dom dR ua run).CrashBetween k (j + 1) ↔
          (readX dom dR ua run).CrashBetween k j) :=
        fun k hk => (hCB k hk).resolve_right (fun h => h.elim hcrash hcrashWarm)
      have hCBiffAll : ∀ k, (readX dom dR ua run).CrashBetween k (j + 1) ↔
          (readX dom dR ua run).CrashBetween k j := by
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
        have hevj : (readX dom dR ua run).event j = some (.ask c' q') :=
          reading_at_step (s₀ := State.empty dom dR) (run := run) (k := j) (r := Step.ask c' q')
            (by rw [hstepEq, hst])
        have hncj : ¬ (readX dom dR ua run).CrashBetween j (j + 1) := by
          rw [crashBetween_readX hj' hj]
          rintro ⟨m, hm1, hm2, _⟩
          omega
        constructor
        · have hstepA : (readX dom dR ua run).askCount (j + 1) c q =
              (readX dom dR ua run).askCount j c q + (if c' == c && q' == q then 1 else 0) := by
            rw [askCount_succ_eq hCBiffAll]
            simp only [hevj, decide_eq_false hncj, Bool.not_false, Bool.and_true]
          have hstepA' : (((State.empty dom dR).after (run.take (j + 1))).askedBy).count (c, q) =
              (((State.empty dom dR).after (run.take j)).askedBy).count (c, q) +
                (if c' == c && q' == q then 1 else 0) := by
            rw [after_succ _ run hj', askedBy_count_apply ⟨hcrash, hcrashWarm⟩ (fun snap heq => absurd (hst.symm.trans heq) (by simp only [reduceCtorEq, not_false_eq_true])) c q, hst]
            rfl
          rw [hstepA, ihA, hstepA']
        · have hstepR : (readX dom dR ua run).recvCount (j + 1) c q =
              (readX dom dR ua run).recvCount j c q := by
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
        have hevj : (readX dom dR ua run).event j = some (.recv c' (toMessage m)) :=
          reading_at_step (s₀ := State.empty dom dR) (run := run) (k := j) (r := Step.recv c' m)
            (by rw [hstepEq, hst])
        have hncj : ¬ (readX dom dR ua run).CrashBetween j (j + 1) := by
          rw [crashBetween_readX hj' hj]
          rintro ⟨m, hm1, hm2, _⟩
          omega
        constructor
        · have hstepA : (readX dom dR ua run).askCount (j + 1) c q =
              (readX dom dR ua run).askCount j c q := by
            rw [askCount_succ_eq hCBiffAll]
            simp only [hevj, reduceCtorEq, Bool.false_eq_true, if_false, Nat.add_zero]
          have hstepA' : (((State.empty dom dR).after (run.take (j + 1))).askedBy).count (c, q) =
              (((State.empty dom dR).after (run.take j)).askedBy).count (c, q) := by
            rw [after_succ _ run hj', askedBy_count_apply ⟨hcrash, hcrashWarm⟩ (fun snap heq => absurd (hst.symm.trans heq) (by simp only [reduceCtorEq, not_false_eq_true])) c q, hst]
            simp only [askPred, Bool.false_eq_true, if_false, Nat.add_zero]
          rw [hstepA, ihA, hstepA']
        · have hstepR : (readX dom dR ua run).recvCount (j + 1) c q =
              (readX dom dR ua run).recvCount j c q + (if c' == c && m.qid == q then 1 else 0) := by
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
        have hevj : (readX dom dR ua run).event j =
            some (readStep ((State.empty dom dR).after (run.take j))
              (readRun (State.empty dom dR) [] (run.take j)) run[j]) :=
          reading_at_step (s₀ := State.empty dom dR) (run := run) (k := j) hstepEq
        constructor
        · have hstepA : (readX dom dR ua run).askCount (j + 1) c q =
              (readX dom dR ua run).askCount j c q := by
            rw [askCount_succ_eq hCBiffAll]
            simp only [hevj, hst, readStep, reduceCtorEq, Bool.false_eq_true, if_false, Nat.add_zero]
          have hstepA' : (((State.empty dom dR).after (run.take (j + 1))).askedBy).count (c, q) =
              (((State.empty dom dR).after (run.take j)).askedBy).count (c, q) := by
            rw [after_succ _ run hj', askedBy_count_apply
              ⟨hcrash, hcrashWarm⟩
              (fun snap heq => hres snap (List.mem_of_getElem? (by rw [List.getElem?_eq_getElem hj', heq]))) c q]
            simp only [hst, askPred, Bool.false_eq_true, if_false, Nat.add_zero]
          rw [hstepA, ihA, hstepA']
        · have hstepR : (readX dom dR ua run).recvCount (j + 1) c q =
              (readX dom dR ua run).recvCount j c q := by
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
