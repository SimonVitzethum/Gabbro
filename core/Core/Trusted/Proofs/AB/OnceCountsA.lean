module

public import Core.Trusted.Proofs.AB.Run.Sim
public import Core.Trusted.Proofs.AB.Runtime.Lock
public import Core.Trusted.Proofs.Asked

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

theorem hb_lt_readX {dom : Ctx → Domain} {run : Run} {a b : Nat} (h : Hb (readX dom dR ua run) a b) :
    a < b := by
  induction h with
  | po hp => exact hp.1
  | sw hs =>
    rcases hs with h | hs | h | h | h | h | h | h | h | h | h | h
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
    · obtain ⟨_, _, _, _, _, hpdr⟩ := h
      exact hpdr.2.2.2.1
    · obtain ⟨_, _, _, _, _, _, _, _, hlt, _⟩ := h
      exact hlt
  | trans _ _ h1 h2 => omega

end Gabbro.Core.AB
