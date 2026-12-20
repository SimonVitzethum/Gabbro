module

public import Core.Trusted.Proofs.AB.Inv.Held

/-
  What A's receipts say about the answers of the reading: the newest answer to a question that a context
  received before a point is the last answer step to that context with that question before the point, and
  none exists when A finds none. And an answer the context received is found by `answerIndex` among the events
  read so far.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- The receipts a step records. -/
def stepRecv : Step → List (Ctx × Msg)
  | .recv c m => [(c, m)]
  | _ => []

theorem apply_received (s : State) (r : Step) (hr : r ≠ .crash ∧ r ≠ .crashWarm)
    (hres : ∀ snap : Snap, r ≠ .restore snap) :
    (Step.apply s r).received = s.received ++ stepRecv r := by
  cases r with
  | crash => exact absurd rfl hr.1
  | crashWarm => exact absurd rfl hr.2
  | restore snap => exact absurd rfl (hres snap)
  | _ => first | rfl | exact (List.append_nil _).symm

theorem newest_recv_match (s : State) (c : Ctx) (m : Msg) (q : Nat) (hq : m.qid = q) :
    newestReceived (Step.apply s (.recv c m)) c q = some m := by
  unfold newestReceived
  have hrr : Step.recv c m ≠ .crash ∧ Step.recv c m ≠ .crashWarm :=
    ⟨(fun h => by cases h), (fun h => by cases h)⟩
  rw [apply_received _ _ hrr (fun snap heq => by cases heq), List.filter_append]
  have hf : List.filter (fun p : Ctx × Msg => decide (p.1 = c ∧ p.2.qid = q)) (stepRecv (.recv c m)) = [(c, m)] := by
    show List.filter (fun p : Ctx × Msg => decide (p.1 = c ∧ p.2.qid = q)) [(c, m)] = [(c, m)]
    have hd : decide ((c, m).1 = c ∧ (c, m).2.qid = q) = true := decide_eq_true ⟨rfl, hq⟩
    rw [List.filter_cons_of_pos (p := fun p : Ctx × Msg => decide (p.1 = c ∧ p.2.qid = q)) (a := (c, m)) hd]
    rfl
  rw [hf, List.getLast?_concat]
  rfl

theorem newest_other (s : State) (r : Step) (hr : r ≠ .crash ∧ r ≠ .crashWarm)
    (hres : ∀ snap : Snap, r ≠ .restore snap) (c : Ctx) (q : Nat)
    (h : ∀ m, r = .recv c m → m.qid ≠ q) :
    newestReceived (Step.apply s r) c q = newestReceived s c q := by
  unfold newestReceived
  rw [apply_received _ _ hr hres, List.filter_append]
  have hf : List.filter (fun p : Ctx × Msg => decide (p.1 = c ∧ p.2.qid = q)) (stepRecv r) = [] := by
    cases r with
    | recv c0 m0 =>
      show List.filter (fun p : Ctx × Msg => decide (p.1 = c ∧ p.2.qid = q)) [(c0, m0)] = []
      have hn : ¬ (c0 = c ∧ m0.qid = q) := fun ⟨hc, hq⟩ => by subst hc; exact h m0 rfl hq
      have hd : ¬ decide ((c0, m0).1 = c ∧ (c0, m0).2.qid = q) = true := by
        rw [decide_eq_false hn]
        exact Bool.false_ne_true
      rw [List.filter_cons_of_neg (p := fun p : Ctx × Msg => decide (p.1 = c ∧ p.2.qid = q)) (a := (c0, m0)) hd]
      rfl
    | _ => rfl
  rw [hf, List.append_nil]

/-- No crash step lies strictly between the indices `j` and `τ` of the run. -/
def NoCrashIn' (run : Run) (j τ : Nat) : Prop := ∀ k, j < k → k < τ → run[k]? ≠ some .crash ∧ run[k]? ≠ some .crashWarm

/-- What the newest receipt says about the answer steps before `τ`: answers before the last crash are forgotten. -/
def RecvFacts (run : Run) (τ : Nat) (c : Ctx) (q : Nat) : Option Msg → Prop
  | none => ∀ j m', j < τ → run[j]? = some (.recv c m') → m'.qid = q → ¬ NoCrashIn' run j τ
  | some m => m.qid = q ∧ ∃ j, j < τ ∧ run[j]? = some (.recv c m) ∧ NoCrashIn' run j τ ∧
      ∀ j' m', j' < τ → run[j']? = some (.recv c m') → m'.qid = q → NoCrashIn' run j' τ → j' ≤ j

/-- The newest receipt A finds is the last answer step to the context with the question since the last crash. -/
theorem recv_facts (dom : Ctx → Domain) (run : Run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ τ, τ ≤ run.length → ∀ c q, RecvFacts run τ c q (newestReceived ((State.empty dom dR).after (run.take τ)) c q) := by
  intro τ
  induction τ with
  | zero => intro _ c q j m' hj; omega
  | succ τ ih =>
    intro hτ c q
    have hl : τ < run.length := by omega
    rw [after_succ _ run hl]
    by_cases hcr : run[τ] = .crash ∨ run[τ] = .crashWarm
    · rcases hcr with hcr | hcr
      · rw [hcr]
        intro j m' hj hrj _ hno
        have hjτ : j < τ := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
          · exact h
          · subst h
            rw [List.getElem?_eq_getElem hl, hcr] at hrj
            cases hrj
        exact (hno τ hjτ (Nat.lt_succ_self τ)).1 (by rw [List.getElem?_eq_getElem hl, hcr])
      · rw [hcr]
        intro j m' hj hrj _ hno
        have hjτ : j < τ := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
          · exact h
          · subst h
            rw [List.getElem?_eq_getElem hl, hcr] at hrj
            cases hrj
        exact (hno τ hjτ (Nat.lt_succ_self τ)).2 (by rw [List.getElem?_eq_getElem hl, hcr])
    have hnc : run[τ]? ≠ some .crash ∧ run[τ]? ≠ some .crashWarm := by
      rw [List.getElem?_eq_getElem hl]
      exact ⟨fun h => hcr (Or.inl (Option.some.inj h)), fun h => hcr (Or.inr (Option.some.inj h))⟩
    by_cases hm : ∃ m0, run[τ] = .recv c m0 ∧ m0.qid = q
    · obtain ⟨m0, hr, hq⟩ := hm
      rw [hr, newest_recv_match _ c m0 q hq]
      exact ⟨hq, τ, by omega, by rw [List.getElem?_eq_getElem hl, hr], fun k h1 h2 => absurd h2 (by omega),
        fun j' m' hj' _ _ _ => by omega⟩
    · have hno : ∀ m, run[τ] = .recv c m → m.qid ≠ q := fun m hr hq => hm ⟨m, hr, hq⟩
      rw [newest_other _ _ ⟨fun h => hcr (Or.inl h), fun h => hcr (Or.inr h)⟩ (fun snap heq => hres snap (heq ▸ List.getElem_mem hl)) c q hno]
      have hold := ih (by omega) c q
      have hτr : ∀ m', run[τ]? = some (.recv c m') → m'.qid ≠ q := by
        intro m' h
        rw [List.getElem?_eq_getElem hl] at h
        exact hno m' (Option.some.inj h)
      have hext : ∀ j, NoCrashIn' run j τ → NoCrashIn' run j (τ + 1) := by
        intro j h k h1 h2
        rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | h2
        · exact h k h1 h2
        · rw [h2]
          exact hnc
      have hshr : ∀ j, NoCrashIn' run j (τ + 1) → NoCrashIn' run j τ := fun j h k h1 h2 => h k h1 (by omega)
      cases hn : newestReceived ((State.empty dom dR).after (run.take τ)) c q with
      | none =>
        rw [hn] at hold
        intro j m' hj h hq hnoc
        by_cases hjτ : j = τ
        · subst hjτ
          exact hτr m' h hq
        · exact hold j m' (by omega) h hq (hshr j hnoc)
      | some m =>
        rw [hn] at hold
        obtain ⟨hq, j, hj, hrj, hnj, hmax⟩ := hold
        refine ⟨hq, j, by omega, hrj, hext j hnj, fun j' m' hj' h hq' hn' => ?_⟩
        by_cases hjτ : j' = τ
        · subst hjτ
          exact absurd hq' (hτr m' h)
        · exact hmax j' m' (by omega) h hq' (hshr j' hn')

/-- An answer the context received is found among the events read so far. -/
theorem answerIndex_some {evs : List Ev} {c : Ctx} {m : Msg} {j : Nat}
    (hj : evs[j]? = some (.recv c (toMessage m))) :
    ∃ k, answerIndex evs c m = some k ∧ evs[k]? = some (.recv c (toMessage m)) ∧ j ≤ k := by
  have hjl : j < evs.length := (List.getElem?_eq_some_iff.mp hj).1
  cases hf : ((List.range evs.length).reverse.find? fun k => match evs[k]? with
      | some (.recv c' m') => decide (c' = c) && decide (m' = toMessage m)
      | _ => false : Option Nat) with
  | none =>
    exfalso
    have hno := List.find?_eq_none.mp hf j (by rw [List.mem_reverse, List.mem_range]; exact hjl)
    apply hno
    rw [hj]
    dsimp only
    rw [decide_eq_true rfl, decide_eq_true rfl]
    rfl
  | some k =>
    have hmax := (lastWhere_some (hf : lastWhere evs.length _ = some k)).2.2
    have hjk : j ≤ k := by
      apply Nat.le_of_not_lt
      intro hkj
      have := hmax j hkj hjl
      rw [hj] at this
      dsimp only at this
      rw [decide_eq_true rfl, decide_eq_true rfl] at this
      cases this
    have hp := List.find?_some hf
    have h1 : answerIndex evs c m = some k :=
      congrArg (fun o : Option Nat => match o with
        | some k => some k
        | none => if m.payload = 2 ^ 64 then some (evs.length + 1) else none) hf
    refine ⟨k, h1, ?_, hjk⟩
    cases hk : evs[k]? with
    | none =>
      rw [hk] at hp
      cases hp
    | some e =>
      rw [hk] at hp
      cases e with
      | recv c' m' =>
        dsimp only at hp
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hp
        rw [decide_eq_true_iff.mp h1, decide_eq_true_iff.mp h2]
      | _ => cases hp

end Gabbro.Core.AB
