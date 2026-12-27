module

public import Core.Lang.M0a.Proofs.NonVacuous.Played
public import Core.Trusted.Proofs.Memory.Litmus.OwnB

/-
  Executions of machine B in which context `0` alone acts, touches no memory and never ends: it asks, is answered, sends
  and computes. Each step of the environment is recorded, as an adversary of B records it, and each execution goes on by
  one event (`Rolling`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

variable {ds : List DeclLine} {ss : List Stmt} {e : Nat → Ev} {hw : Hw}

/-- What the environment left behind orders nothing. -/
theorem hb_free {x : Execution} {f : Nat → Option Free} {i j : Nat} : Hb { x with free := f } i j ↔ Hb x i j := by
  constructor <;> intro h
  · induction h with
    | po h => exact .po h
    | sw h => exact .sw h
    | trans _ _ h1 h2 => exact h1.trans h2
  · induction h with
    | po h => exact .po h
    | sw h => exact .sw h
    | trans _ _ h1 h2 => exact h1.trans h2

theorem wf_free {x : Execution} (f : Nat → Option Free) (h : x.WellFormed) :
    ({ x with free := f } : Execution).WellFormed :=
  ⟨h.domain, h.poSameCtx, h.poIrrefl, h.poTrans, h.poTotal, h.poProgram, h.handoffShape,
    fun k i h1 h2 => hb_free.mpr (h.crashIn k i h1 h2),
    fun k j h1 => by first | exact fun h2 => hb_free.mpr (h.crashOut k j h1 h2) |
      exact fun h2 h3 => hb_free.mpr (h.crashOut k j h1 h2 h3),
    fun i j h1 => h.hbForward i j (hb_free.mp h1), h.poIn⟩

/-- What context `0` does here: it asks, sends, is answered and takes time. -/
def Talks : Ev → Prop
  | .tick c .. | .touch c .. | .send c .. | .ask c _ | .recv c _ => c = 0
  | _ => False

/-- What the environment leaves behind at each event: nothing that anybody finds. -/
def leaves : Free := ⟨TCtl.init ⟨fun _ => none, fun _ => 0⟩, 0⟩

/-- The first `n` events of `e` as a list. -/
def firstOf (e : Nat → Ev) (n : Nat) : List Ev := (List.range n).map e

/-- The execution of the first `n` events of `e`, each with a record. -/
def rolled (ds : List DeclLine) (e : Nat → Ev) (n : Nat) : Execution :=
  { listX ds (firstOf e n) with free := fun i => if i < n then some leaves else none }

/-- The events of `e` from `k` on, before `n`, with their numbers. -/
def countOff (e : Nat → Ev) (k n : Nat) : List (Nat × Ev) := (List.range' k (n - k)).map fun i => (i, e i)

theorem rolled_event {n i : Nat} {d : Ev} (h : (rolled ds e n).event i = some d) : i < n ∧ d = e i := by
  replace h : ((List.range n).map e)[i]? = some d := h
  rw [List.getElem?_map] at h
  obtain ⟨j, h1, h2⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.mp h1
  rw [List.length_range] at h3
  rw [List.getElem_range] at h4
  exact ⟨h3, by rw [← h2, ← h4]⟩

theorem rolled_at {n i : Nat} (h : i < n) : (rolled ds e n).event i = some (e i) := by
  show ((List.range n).map e)[i]? = some (e i)
  rw [List.getElem?_map, List.getElem?_range h]
  rfl

theorem rolled_size (n : Nat) : (rolled ds e n).size = n := by
  show ((List.range n).map e).length = n
  rw [List.length_map, List.length_range]

theorem rolled_wf (n : Nat) : (rolled ds e n).WellFormed := wf_free _ listX_wf

theorem rolled_extends (n : Nat) : (rolled ds e n).Extends (rolled ds e (n + 1)) := by
  have h := ofList_extends (L := firstOf e n) (dom0 := fun _ => 0) (dur := durableIn ds) (img := fun _ => 0)
    (ua := fun _ => 0) [e n]
  have h1 : firstOf e (n + 1) = firstOf e n ++ [e n] := by
    unfold firstOf
    rw [List.range_succ, List.map_append, List.map_singleton]
  unfold rolled
  rw [h1]
  exact h

theorem countOff_nil {k n : Nat} (h : n ≤ k) : countOff e k n = [] := by
  unfold countOff
  rw [Nat.sub_eq_zero_of_le h]
  rfl

theorem countOff_cons {k n : Nat} (h : k < n) : countOff e k n = (k, e k) :: countOff e (k + 1) n := by
  unfold countOff
  rw [show n - k = (n - (k + 1)) + 1 by omega, List.range'_succ, List.map_cons]

theorem mem_numbered {n : Nat} {p : Nat × Ev} (h : p ∈ countOff e 0 n) : p.1 < n ∧ p.2 = e p.1 := by
  obtain ⟨i, h1, rfl⟩ := List.mem_map.mp h
  exact ⟨by have := (List.mem_range'_1.mp h1).2; omega, rfl⟩

section rolls
variable (hT : ∀ i, Talks (e i))
include hT

theorem talks_own {i : Nat} : (e i).ctx = 0 ∧ (e i).ofHw = false ∧ e i ≠ .crash ∧ e i ≠ .crashWarm := by
  have h := hT i
  generalize e i = d at h
  cases d <;> first | exact h.elim | exact ⟨h, rfl, nofun, nofun⟩

theorem rolled_events (n : Nat) : (rolled ds e n).EventsOf 0 (countOff e 0 n) := by
  refine ⟨fun i d h _ => ?_, fun p hp => ?_, ?_⟩
  · obtain ⟨h1, rfl⟩ := rolled_event h
    exact List.mem_map.mpr ⟨i, List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩, rfl⟩
  · obtain ⟨h1, h2⟩ := mem_numbered hp
    obtain ⟨h3, h4, -⟩ := talks_own hT (i := p.1)
    rw [h2]
    exact ⟨rolled_at h1, .inl ⟨h3, h4⟩⟩
  · refine List.pairwise_map.mpr ((List.pairwise_lt_range' (step := 1)).imp_of_mem fun {i j} hi hj h => ?_)
    have h1 : j < n := by have := (List.mem_range'_1.mp hj).2; omega
    have h2 := talks_own hT (i := i)
    have h3 := talks_own hT (i := j)
    exact .po ⟨h, _, _, rolled_at (ds := ds) (Nat.lt_trans h h1), rolled_at (ds := ds) h1, h2.1.trans h3.1.symm, h2.2.1,
      h3.2.1⟩

theorem rolled_others {c : Ctx} (hc : c ≠ 0) (n : Nat) : (rolled ds e n).EventsOf c [] := by
  refine ⟨fun i d h h1 => ?_, nofun, .nil⟩
  obtain ⟨-, rfl⟩ := rolled_event h
  obtain ⟨h3, -, h4, h5⟩ := talks_own hT (i := i)
  rcases h1 with ⟨h1, -⟩ | h1 | h1
  · exact absurd (h1.symm.trans h3) hc
  · exact absurd h1 h4
  · exact absurd h1 h5

/-- No event of the execution is one the predicate names. -/
theorem rolled_no {n i : Nat} {d : Ev} (h : (rolled ds e n).event i = some d) (hd : ¬ Talks d) : False := by
  obtain ⟨-, rfl⟩ := rolled_event h
  exact hd (hT i)

theorem rolled_noSc (n : Nat) (o : Ctx → Bool) (i : Nat) : ¬ (rolled ds e n).IsScOrOutside o i := by
  rintro (⟨_, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩) <;> exact rolled_no hT hi id

theorem rolled_domain (n i : Nat) : (rolled ds e n).DomainAt 0 i 0 :=
  .inr ⟨fun _ _ _ _ h => (rolled_no hT h id).elim, .inr ⟨fun _ _ _ h _ => (rolled_no hT h id).elim, rfl⟩⟩

end rolls

end Gabbro.Core.Lang.M0a
