module

public import Core.Trusted.Proofs.AB.Agree.Points
public import Core.Trusted.Proofs.AB.Inv.Recv
public import Core.Trusted.Proofs.AB.Runtime.Reads

/-
  A and B agree on the provenance of answers: an answer an effect of A cites was received by its context to a
  question already asked when it arrived (`prompted`); the reading cites the latest such receipt, which comes
  after the receipt A saw, and the question was asked before it, so the asking is handed to the answer.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A question A finds asked by a context was asked by it in an earlier step. -/
theorem askedBy_from (dom : Ctx → Domain) (run : Run) :
    ∀ n, n ≤ run.length → ∀ c q, (c, q) ∈ ((State.empty dom).after (run.take n)).askedBy →
      ∃ j, j < n ∧ run[j]? = some (.ask c q) := by
  intro n
  induction n with
  | zero => intro _ c q hq; cases hq
  | succ n ih =>
    intro hn c q hq
    rw [after_succ _ run (by omega)] at hq
    have hget : run[n]? = some run[n] := List.getElem?_eq_getElem (by omega)
    revert hq hget
    generalize run[n] = r
    intro hq hget
    cases r with
    | ask c' q' =>
      rcases List.mem_append.mp hq with h | h
      · obtain ⟨j, hj, hm⟩ := ih (by omega) c q h
        exact ⟨j, by omega, hm⟩
      · have he : (c, q) = (c', q') := List.mem_singleton.mp h
        cases he
        exact ⟨n, by omega, hget⟩
    | crash => cases hq
    | _ =>
      obtain ⟨j, hj, hm⟩ := ih (by omega) c q hq
      exact ⟨j, by omega, hm⟩

/-- An answer A finds prompted was received by an earlier step while its question was asked. -/
theorem prompted_from (dom : Ctx → Domain) (run : Run) :
    ∀ n, n ≤ run.length → ∀ c m, (c, m) ∈ ((State.empty dom).after (run.take n)).prompted →
      ∃ j, j < n ∧ run[j]? = some (.recv c m) ∧ (c, m.qid) ∈ ((State.empty dom).after (run.take j)).askedBy := by
  intro n
  induction n with
  | zero => intro _ c m hp; cases hp
  | succ n ih =>
    intro hn c m hp
    rw [after_succ _ run (by omega)] at hp
    have hget : run[n]? = some run[n] := List.getElem?_eq_getElem (by omega)
    revert hp hget
    generalize run[n] = r
    intro hp hget
    cases r with
    | recv c' m' =>
      change (c, m) ∈ (if (c', m'.qid) ∈ _ then _ ++ [(c', m')] else _) at hp
      split at hp
      · next hq =>
        rcases List.mem_append.mp hp with h | h
        · obtain ⟨j, hj, hr, ha⟩ := ih (by omega) c m h
          exact ⟨j, by omega, hr, ha⟩
        · have he : (c, m) = (c', m') := List.mem_singleton.mp h
          cases he
          exact ⟨n, by omega, hget, hq⟩
      · obtain ⟨j, hj, hr, ha⟩ := ih (by omega) c m hp
        exact ⟨j, by omega, hr, ha⟩
    | crash => cases hp
    | _ =>
      obtain ⟨j, hj, hr, ha⟩ := ih (by omega) c m hp
      exact ⟨j, by omega, hr, ha⟩

/-- The index the reading cites for an answer is a receipt of it by the context, among the events before. -/
theorem answerIndex_spec {evs : List Ev} {c : Ctx} {m : Msg} {k : Nat} (h : answerIndex evs c m = some k) :
    k < evs.length ∧ evs[k]? = some (.recv c (toMessage m)) := by
  unfold answerIndex at h
  have hmem := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  rw [List.mem_reverse, List.mem_range] at hmem
  refine ⟨hmem, ?_⟩
  revert hp
  cases hk : evs[k]? with
  | none => intro hp; cases hp
  | some e =>
    intro hp
    cases e with
    | recv c' m' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨h1, h2⟩ := hp
      rw [h1, h2]
    | _ => cases hp

/-- An answer an effect of A cites, received to a question asked before, has its asking handed to the receipt
    the reading cites. -/
theorem cite_asked {dom : Ctx → Domain} {run : Run} {i : Nat} (hi : i < run.length) {c : Ctx} {msg : Msg}
    (hp : (c, msg) ∈ ((State.empty dom).after (run.take i)).prompted) {a : Nat}
    (ha : answerIndex (readRun (State.empty dom) [] (run.take i)) c msg = some a) :
    ∃ q c', (readX dom run).event q = some (.ask c' msg.qid) ∧ Hb (readX dom run) q a ∧
      (readX dom run).event a = some (.recv c (toMessage msg)) := by
  obtain ⟨j, hj, hrj, hq⟩ := prompted_from dom run i (Nat.le_of_lt hi) c msg hp
  obtain ⟨q, hqj, hrq⟩ := askedBy_from dom run j (by omega) c msg.qid hq
  obtain ⟨hal, hae⟩ := answerIndex_spec ha
  rw [readRun_take_length _ run (Nat.le_of_lt hi)] at hal
  have hjl : j < run.length := by omega
  have hjp : (readRun (State.empty dom) [] (run.take i))[j]? = some (.recv c (toMessage msg)) := by
    rw [← reading_get_prefix _ run hj (Nat.le_of_lt hi), readRun_get _ run j hjl]
    obtain ⟨_, hr⟩ := List.getElem?_eq_some_iff.mp hrj
    rw [hr]
    rfl
  obtain ⟨k, hk, _, hjk⟩ := answerIndex_some hjp
  rw [ha] at hk
  cases hk
  have hae' : (readX dom run).event a = some (.recv c (toMessage msg)) := by
    show (readRun (State.empty dom) [] run)[a]? = _
    rw [reading_get_prefix _ run hal (Nat.le_of_lt hi)]
    exact hae
  have hql : q < run.length := by omega
  have hqe : (readX dom run).event q = some (.ask c msg.qid) := by
    show (readRun (State.empty dom) [] run)[q]? = _
    rw [readRun_get _ run q hql]
    obtain ⟨_, hr⟩ := List.getElem?_eq_some_iff.mp hrq
    rw [hr]
    rfl
  have hask : ∃ c₁ q₁ m₂, (readRun (State.empty dom) [] run)[q]? = some (.ask c₁ q₁) ∧
      (readRun (State.empty dom) [] run)[a]? = some (.recv c₁ m₂) ∧ m₂.qid = q₁ :=
    ⟨c, msg.qid, toMessage msg, hqe, hae', rfl⟩
  have hho : (readX dom run).handoff q a :=
    ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hask))))))⟩
  exact ⟨q, c, hqe, Hb.sw (Or.inr (Or.inl hho)), hae'⟩

/-- Every answer an event of the reading of a run of A cites answers a question asked before it arrived. -/
theorem agree_askProvenance {dom : Ctx → Domain} {run : Run}
    (h : Gabbro.Core.Ref.AskProvenance (State.empty dom) run) (hcr : CryptoHygienic (State.empty dom) run) :
    Gabbro.Core.Axiomatic.AskProvenance (readX dom run) := by
  intro i e a c m he hcite hrecv
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom) [] run)[i]? = _)
  have h' := allSteps_at h hk
  have hc' := allSteps_at hcr hk
  generalize run[i] = r at hstep h' hc'
  subst hstep
  have key : ∀ (c₀ : Ctx) (msg : Msg), (c₀, msg) ∈ ((State.empty dom).after (run.take i)).prompted →
      answerIndex (readRun (State.empty dom) [] (run.take i)) c₀ msg = some a →
      ∃ q c', (readX dom run).event q = some (.ask c' m.qid) ∧ Hb (readX dom run) q a := by
    intro c₀ msg hp ha
    obtain ⟨q, c', hq, hb, hae⟩ := cite_asked hk hp ha
    rw [hrecv] at hae
    cases hae
    exact ⟨q, c', hq, hb⟩
  cases r with
  | access c₀ via ev auth d =>
    cases auth with
    | none => cases hcite
    | some msg => exact key c₀ msg h' hcite
  | send c₀ m₀ ch rel auth =>
    cases auth with
    | none => cases hcite
    | some msg => exact key c₀ msg h' hcite
  | grant c₀ d₀ cap auth =>
    cases auth with
    | none => cases hcite
    | some msg => exact key c₀ msg h' hcite
  | crypto c₀ key₀ nonce purpose algo d =>
    obtain ⟨_, halgo, _⟩ := hc'
    subst halgo
    cases hcite
  | _ => cases hcite

end Gabbro.Core.AB
