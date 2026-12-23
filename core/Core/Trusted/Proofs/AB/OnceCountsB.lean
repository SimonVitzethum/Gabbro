module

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
/-- What B counts at a step of the reading is what A counts at the step. -/
theorem evAsks_readStep {s : State} {evs : List Ev} {r : Step} {c q : Nat} :
    evAsks c q (some (readStep s evs r)) = askPred c q r := by cases r <;> rfl

theorem evAnswers_readStep {s : State} {evs : List Ev} {r : Step} {c q : Nat} :
    evAnswers c q (some (readStep s evs r)) = recvPred c q r := by cases r <;> rfl

theorem readStep_crash {s : State} {evs : List Ev} {r : Step} (h : r ≠ .crash ∧ r ≠ .crashWarm) :
    ¬ (some (readStep s evs r) = some .crash ∨ some (readStep s evs r) = some .crashWarm) := by
  cases r <;> first
    | exact absurd rfl h.1
    | exact absurd rfl h.2
    | (rintro (h | h) <;> cases h)

/-- The counts B makes before an index of the reading, or at its end (asks and receipts of one context and question in
    this start), are the counts A keeps (`askedBy`, `received`). -/
theorem counts_agree {dom : Ctx → Domain} {run : Run} (c : Ctx) (q : Nat) (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ j, j ≤ run.length →
      (readX dom dR ua run).askCount j c q = ((State.empty dom dR).after (run.take j)).askedBy.count (c, q) ∧
      (readX dom dR ua run).recvCount j c q =
        ((State.empty dom dR).after (run.take j)).received.countP (fun p => p.1 == c && p.2.qid == q) := by
  intro j
  rw [askCount_eq, recvCount_eq]
  induction j with
  | zero => exact fun _ => ⟨rfl, rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hj)
    have he : (readX dom dR ua run).event j = _ := reading_at_step (List.getElem?_eq_getElem hj)
    have hr : ∀ snap : Snap, run[j] ≠ .restore snap := fun snap h => hres snap (h ▸ List.getElem_mem hj)
    rw [after_succ _ run hj]
    by_cases hc : run[j] = .crash ∨ run[j] = .crashWarm
    · have hd : (readX dom dR ua run).event j = some .crash ∨ (readX dom dR ua run).event j = some .crashWarm := by
        rw [he]
        exact hc.imp (fun h => by rw [h]; rfl) fun h => by rw [h]; rfl
      have hh : ∀ k, k < j → Hb (readX dom dR ua run) k j := fun k hk => by
        have hk' : ((readRun (State.empty dom dR) [] run)[k]?).isSome = true := by
          rw [reading_at_step (List.getElem?_eq_getElem (Nat.lt_trans hk hj))]
          rfl
        exact hd.elim (hb_to_crash hk hk') (hb_to_crashWarm hk hk')
      rw [picked_crash ⟨rfl, rfl⟩ hd hh, picked_crash ⟨rfl, rfl⟩ hd hh]
      rcases hc with hc | hc <;> rw [hc] <;> exact ⟨rfl, rfl⟩
    · have hn : run[j] ≠ .crash ∧ run[j] ≠ .crashWarm := not_or.mp hc
      have hd := he ▸ readStep_crash hn
      rw [picked_succ (fun _ h => hb_lt_readX h) hd, picked_succ (fun _ h => hb_lt_readX h) hd, he, h1, h2,
        askedBy_count_apply hn hr, received_countP_apply hn hr, evAsks_readStep, evAnswers_readStep]
      exact ⟨rfl, rfl⟩

/-- A question is open on B at an index of the reading, or at its end, exactly where it is open on A. -/
theorem openAsk_agree {dom : Ctx → Domain} {run : Run} (c : Ctx) (q : Nat)
    (hres : ∀ snap : Snap, .restore snap ∉ run) {j : Nat} (hj : j ≤ run.length) :
    (readX dom dR ua run).OpenAsk j c q ↔ openAsk ((State.empty dom dR).after (run.take j)) c q := by
  obtain ⟨h1, h2⟩ := counts_agree (dR := dR) (ua := ua) (dom := dom) c q hres j hj
  rw [Execution.OpenAsk, openAsk, h1, h2]

end Gabbro.Core.AB
