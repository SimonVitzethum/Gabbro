module

public import Core.Trusted.Proofs.AB.Inv.Recv
public import Core.Trusted.Proofs.AB.Runtime.Reads
public import Core.Trusted.Proofs.AB.Run.Sim

/-
  A and B agree on the provenance of answers: an answer an effect of A cites was received by its context to a
  question already asked when it arrived (`prompted`); the reading cites the latest such receipt, which comes
  after the receipt A saw, and the question was asked before it, so the asking is handed to the answer.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

theorem noCrashIn_succ {run : Run} {j n : Nat} (h : NoCrashIn' run j n) (hn : run[n]? ≠ some .crash ∧ run[n]? ≠ some .crashWarm) :
    NoCrashIn' run j (n + 1) := by
  intro k h1 h2
  rcases Nat.lt_or_ge k n with hk | hk
  · exact h k h1 hk
  · have : k = n := by omega
    subst this
    exact hn

theorem noCrashIn_self (run : Run) (n : Nat) : NoCrashIn' run n (n + 1) := fun _ h1 h2 => absurd h2 (by omega)

/-- A question A finds asked by a context was asked by it in an earlier step, with no crash since. -/
theorem askedBy_from (dom : Ctx → Domain) (run : Run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ n, n ≤ run.length → ∀ c q, (c, q) ∈ ((State.empty dom dR).after (run.take n)).askedBy →
      ∃ j, j < n ∧ run[j]? = some (.ask c q) ∧ NoCrashIn' run j n := by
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
      · obtain ⟨j, hj, hm, hnc⟩ := ih (by omega) c q h
        exact ⟨j, by omega, hm, noCrashIn_succ hnc (by rw [hget]; constructor <;> intro e <;> cases e)⟩
      · have he : (c, q) = (c', q') := List.mem_singleton.mp h
        cases he
        exact ⟨n, by omega, hget, noCrashIn_self run n⟩
    | crash => cases hq
    | crashWarm => exact absurd hq List.not_mem_nil
    | restore snap => exact absurd (List.mem_iff_getElem?.mpr ⟨n, hget⟩) (hres snap)
    | _ =>
      obtain ⟨j, hj, hm, hnc⟩ := ih (by omega) c q hq
      exact ⟨j, by omega, hm, noCrashIn_succ hnc (by rw [hget]; constructor <;> intro e <;> cases e)⟩

/-- An answer A finds prompted was received by an earlier step while its question was asked, with no crash
    since. -/
theorem prompted_from (dom : Ctx → Domain) (run : Run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ n, n ≤ run.length → ∀ c m, (c, m) ∈ ((State.empty dom dR).after (run.take n)).prompted →
      ∃ j, j < n ∧ run[j]? = some (.recv c m) ∧ (c, m.qid) ∈ ((State.empty dom dR).after (run.take j)).askedBy ∧
        NoCrashIn' run j n := by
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
        · obtain ⟨j, hj, hr, ha, hnc⟩ := ih (by omega) c m h
          exact ⟨j, by omega, hr, ha, noCrashIn_succ hnc (by rw [hget]; constructor <;> intro e <;> cases e)⟩
        · have he : (c, m) = (c', m') := List.mem_singleton.mp h
          cases he
          exact ⟨n, by omega, hget, hq, noCrashIn_self run n⟩
      · obtain ⟨j, hj, hr, ha, hnc⟩ := ih (by omega) c m hp
        exact ⟨j, by omega, hr, ha, noCrashIn_succ hnc (by rw [hget]; constructor <;> intro e <;> cases e)⟩
    | crash => cases hp
    | crashWarm => exact absurd hp List.not_mem_nil
    | restore snap => exact absurd (List.mem_iff_getElem?.mpr ⟨n, hget⟩) (hres snap)
    | _ =>
      obtain ⟨j, hj, hr, ha, hnc⟩ := ih (by omega) c m hp
      exact ⟨j, by omega, hr, ha, noCrashIn_succ hnc (by rw [hget]; constructor <;> intro e <;> cases e)⟩

/-- The index the reading cites for an answer is a receipt of it by the context, among the events before,
    or, for the phantom answer alone, the index just past the events read so far. -/
theorem answerIndex_spec {evs : List Ev} {c : Ctx} {m : Msg} {k : Nat} (h : answerIndex evs c m = some k) :
    (k < evs.length ∧ evs[k]? = some (.recv c (toMessage m))) ∨
      (m.payload = 2 ^ 64 ∧ k = evs.length + 1) := by
  cases hf : ((List.range evs.length).reverse.find? fun k => match evs[k]? with
      | some (.recv c' m') => decide (c' = c) && decide (m' = toMessage m)
      | _ => false : Option Nat) with
  | none =>
    have h2 := congrArg (fun o : Option Nat => match o with
      | some k => some k
      | none => if m.payload = 2 ^ 64 then some (evs.length + 1) else none) hf
    dsimp only [] at h2
    have h3 : (if m.payload = 2 ^ 64 then some (evs.length + 1) else none) = some k := by
      rw [← h]; exact h2.symm
    by_cases hp : m.payload = 2 ^ 64
    · rw [if_pos hp] at h3
      exact Or.inr ⟨hp, (Option.some.inj h3).symm⟩
    · rw [if_neg hp] at h3
      cases h3
  | some k' =>
    have h2 := congrArg (fun o : Option Nat => match o with
      | some k => some k
      | none => if m.payload = 2 ^ 64 then some (evs.length + 1) else none) hf
    dsimp only [] at h2
    have h3 : (some k' : Option Nat) = some k := by
      rw [← h]; exact h2.symm
    injection h3 with hk
    subst hk
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    rw [List.mem_reverse, List.mem_range] at hmem
    refine Or.inl ⟨hmem, ?_⟩
    revert hp
    cases hk2 : evs[k']? with
    | none => intro hp; cases hp
    | some e =>
      intro hp
      cases e with
      | recv c' m' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        obtain ⟨h1, h2⟩ := hp
        rw [h1, h2]
      | _ => cases hp

/-- An answer an effect of A cites, received to a question asked before, has its asking by the same context
    handed to the receipt the reading cites, with no crash of the run between the asking and the citing step. -/
theorem cite_asked {dom : Ctx → Domain} {run : Run} {i : Nat} (hi : i < run.length)
    (hres : ∀ snap : Snap, .restore snap ∉ run) {c : Ctx} {msg : Msg}
    (hp : (c, msg) ∈ ((State.empty dom dR).after (run.take i)).prompted) {a : Nat}
    (ha : answerIndex (readRun (State.empty dom dR) [] (run.take i)) c msg = some a) :
    ∃ q, (readX dom dR ua run).event q = some (.ask c msg.qid) ∧ Hb (readX dom dR ua run) q a ∧
      (readX dom dR ua run).event a = some (.recv c (toMessage msg)) ∧ q < a ∧ a < i ∧ NoCrashIn' run q i := by
  obtain ⟨j, hj, hrj, hq, hnj⟩ := prompted_from dom run hres i (Nat.le_of_lt hi) c msg hp
  obtain ⟨q, hqj, hrq, hnq⟩ := askedBy_from dom run hres j (by omega) c msg.qid hq
  have hjl : j < run.length := by omega
  have hjp : (readRun (State.empty dom dR) [] (run.take i))[j]? = some (.recv c (toMessage msg)) := by
    rw [← reading_get_prefix _ run hj (Nat.le_of_lt hi), readRun_get _ run j hjl]
    obtain ⟨_, hr⟩ := List.getElem?_eq_some_iff.mp hrj
    rw [hr]
    rfl
  obtain ⟨hal, hae⟩ : a < (readRun (State.empty dom dR) [] (run.take i)).length ∧
      (readRun (State.empty dom dR) [] (run.take i))[a]? = some (.recv c (toMessage msg)) := by
    rcases answerIndex_spec ha with hsp | ⟨-, ha2⟩
    · exact hsp
    · exfalso
      obtain ⟨k, hk, hkr, -⟩ := answerIndex_some hjp
      rw [ha] at hk
      injection hk with hk'
      subst hk'
      have hkl := (List.getElem?_eq_some_iff.mp hkr).1
      omega
  rw [readRun_take_length _ run (Nat.le_of_lt hi)] at hal
  obtain ⟨k, hk, _, hjk⟩ := answerIndex_some hjp
  rw [ha] at hk
  cases hk
  have hae' : (readX dom dR ua run).event a = some (.recv c (toMessage msg)) := by
    show (readRun (State.empty dom dR) [] run)[a]? = _
    rw [reading_get_prefix _ run hal (Nat.le_of_lt hi)]
    exact hae
  have hql : q < run.length := by omega
  have hqe : (readX dom dR ua run).event q = some (.ask c msg.qid) := by
    show (readRun (State.empty dom dR) [] run)[q]? = _
    rw [readRun_get _ run q hql]
    obtain ⟨_, hr⟩ := List.getElem?_eq_some_iff.mp hrq
    rw [hr]
    rfl
  have hask : ∃ c₁ q₁ m₂, (readRun (State.empty dom dR) [] run)[q]? = some (.ask c₁ q₁) ∧
      (readRun (State.empty dom dR) [] run)[a]? = some (.recv c₁ m₂) ∧ m₂.qid = q₁ :=
    ⟨c, msg.qid, toMessage msg, hqe, hae', rfl⟩
  have hho : (readX dom dR ua run).handoff q a :=
    ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hask)))))⟩
  have hnc : NoCrashIn' run q i := by
    intro k h1 h2
    rcases Nat.lt_or_ge k j with hk | hk
    · exact hnq k h1 hk
    · rcases Nat.eq_or_lt_of_le hk with e | e
      · subst e
        rw [hrj]
        constructor <;> intro h <;> cases h
      · exact hnj k e h2
  exact ⟨q, hqe, Hb.sw (Or.inr (Or.inl hho)), hae', by omega, hal, hnc⟩

end Gabbro.Core.AB
