module

public import Core.Trusted.Proofs.AB.Read.Forward

/-
  The reading of a code run starts with the reading of each of its prefixes, and every answer of the reading
  answers a question asked before it (`AskProvenance`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem readStep_access_inv {s : State} {evs : List Ev} {r : Step} {h : Handle} {e : Event} {a : Option Nat}
    {d : Nat} (hr : readStep s evs r = .access h e a d) :
    ∃ c via ev authBy, r = .access c via ev authBy d ∧
      e = { ev with rf := if ev.kind = .write then none else visibleUpdate evs ev.loc } := by
  cases r with
  | access c via ev authBy dur =>
    cases hr
    exact ⟨c, via, ev, authBy, rfl, rfl⟩
  | _ => cases hr

theorem readStep_recv_inv {s : State} {evs : List Ev} {r : Step} {c : Ctx} {m : Message}
    (hr : readStep s evs r = .recv c m) : ∃ m', r = .recv c m' ∧ m = toMessage m' := by
  cases r with
  | recv c' m' =>
    cases hr
    exact ⟨m', rfl, rfl⟩
  | _ => cases hr

/-- The reading of a run starts with the reading of each of its prefixes. -/
theorem reading_prefix (s₀ : State) (run : Run) (j : Nat) :
    ∃ l, readRun s₀ [] run = readRun s₀ [] (run.take j) ++ l := by
  obtain ⟨l, hl⟩ := readRun_prefix (s₀.after (run.take j)) (readRun s₀ [] (run.take j)) (run.drop j)
  exact ⟨l, by rw [← hl, ← readRun_append, List.take_append_drop]⟩

theorem reading_get_prefix (s₀ : State) (run : Run) {i j : Nat} (hij : i < j) (hj : j ≤ run.length) :
    (readRun s₀ [] run)[i]? = (readRun s₀ [] (run.take j))[i]? := by
  obtain ⟨l, hl⟩ := reading_prefix s₀ run j
  rw [hl, List.getElem?_append_left]
  rw [readRun_take_length s₀ run hj]
  exact hij

/-- The questions a step asks. -/
def stepAsked : Step → List Nat
  | .ask _ q => [q]
  | _ => []

theorem apply_asked_eq (s : State) (r : Step) : (Step.apply s r).asked = s.asked ++ stepAsked r := by
  cases r <;> first | rfl | exact (List.append_nil _).symm

theorem take_succ_get {run : Run} {i : Nat} (hi : i < run.length) : run.take (i + 1) = run.take i ++ [run[i]] := by
  rw [List.take_succ, List.getElem?_eq_getElem hi]
  rfl

theorem after_snoc (s : State) (xs : Run) (r : Step) : s.after (xs ++ [r]) = Step.apply (s.after xs) r := by
  unfold State.after
  rw [List.foldl_append]
  rfl

/-- A question asked before a point of the run was asked by a step before it. -/
theorem asked_origin (dom : Ctx → Domain) (run : Run) :
    ∀ i, i ≤ run.length → ∀ q, q ∈ ((State.empty dom).after (run.take i)).asked →
      ∃ k c, k < i ∧ run[k]? = some (.ask c q) := by
  intro i
  induction i with
  | zero =>
    intro _ q hq
    exact absurd (hq : q ∈ ([] : List Nat)) List.not_mem_nil
  | succ i ih =>
    intro hi q hq
    have hil : i < run.length := by omega
    rw [take_succ_get hil, after_snoc, apply_asked_eq, List.mem_append] at hq
    rcases hq with hq | hq
    · obtain ⟨k, c, hk, hr⟩ := ih (by omega) q hq
      exact ⟨k, c, by omega, hr⟩
    · cases hr : run[i] with
      | ask c q' =>
        rw [hr] at hq
        have hqq : q = q' := List.mem_singleton.mp hq
        refine ⟨i, c, by omega, ?_⟩
        rw [List.getElem?_eq_getElem hil, hr, hqq]
      | _ =>
        rw [hr] at hq
        exact absurd hq List.not_mem_nil

/-- Every answer of the reading answers a question asked before it. -/
theorem reading_asked {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom) run (Origin decl hw)) :
    AskProvenance (Execution.ofList (readRun (State.empty dom) [] run) dom) := by
  intro i c m hi
  have hi' : (readRun (State.empty dom) [] run)[i]? = some (.recv c m) := hi
  obtain ⟨hk, he⟩ := reading_at hi'
  obtain ⟨m', hr, rfl⟩ := readStep_recv_inv he.symm
  have ho := allSteps_at horig hk
  rw [hr] at ho
  have hq : m'.qid ∈ ((State.empty dom).after (run.take i)).asked := by
    rcases ho with ⟨_, _, _, _, _, hp⟩ | ho
    · exact (hp : False).elim
    · exact ho.2
  obtain ⟨k, c', hki, hask⟩ := asked_origin dom run i (Nat.le_of_lt hk) m'.qid hq
  have hkl : k < run.length := by omega
  have hevk : (readRun (State.empty dom) [] run)[k]? = some (.ask c' m'.qid) := by
    rw [readRun_get (State.empty dom) run k hkl]
    rw [List.getElem?_eq_getElem hkl] at hask
    rw [Option.some.inj hask]
    rfl
  exact ⟨k, c', hevk, Hb.sw (Or.inr (Or.inl ⟨hki, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨c', m'.qid, c, toMessage m', hevk, hi', rfl⟩))))))⟩))⟩

end Gabbro.Core.AB
