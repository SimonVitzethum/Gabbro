module

public import Core.Trusted.Proofs.K3.M1.FamB2.DetRunsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB2

open Gabbro.Core.Ref
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Axiomatic

/-- The phase of a family thread control in the send/tick cycle, read off its owed
    instruction and program counter: `0` before the send, `1` after it, `2` after its
    tick (the jump's tick is the next blank). -/
def f1Phase (head : Nat) (t : TCtl) : Nat :=
  match t.owed with
  | none => if t.pc = head then 0 else 2
  | some p => if t.pc = head then (if p.ticked then 0 else 2) else (if p.ticked then 2 else 1)

/-- The family invariant at a phase of the cycle. -/
def PhaseInv (head lbl ch p : Nat) (t : TCtl) : Prop :=
  f1BInv head lbl ch t ∧ f1Phase head t = p

/-- The number of crashes before index `i` in an event list, by constructor index. -/
def crashCountBefore (evs : List (Nat × Ev)) (i : Nat) : Nat :=
  (evs.filter (fun p => p.2.ctorIdx = Ev.crash.ctorIdx ∧ p.1 < i)).length

/-- The pairs of an event list in start `n`: non-crashes with `n` crashes before them. -/
def segPairs (evs : List (Nat × Ev)) (n : Nat) : List (Nat × Ev) :=
  evs.filter (fun p => p.2.ctorIdx ≠ Ev.crash.ctorIdx ∧ crashCountBefore evs p.1 = n)

/-- The course events of start `n` of an event list, in list order. -/
def courseSeg (evs : List (Nat × Ev)) (n : Nat) : List Ev :=
  (segPairs evs n).filterMap (fun p => courseEv p.2)

/-- A crash is recognized by its constructor index. -/
theorem ctorIdx_eq_crash {e : Ev} : e.ctorIdx = Ev.crash.ctorIdx ↔ e = .crash := by
  cases e with
  | crash =>
    constructor <;> intro _
    · rfl
    · rfl
  | _ =>
    simp only [Ev.ctorIdx]
    constructor
    · intro h
      cases h
    · intro h
      cases h

/-- A non-crash head does not change crash counts. -/
theorem crashCountBefore_cons_notcrash {a : Nat × Ev} {rest : List (Nat × Ev)}
    (ha : a.2.ctorIdx ≠ Ev.crash.ctorIdx) (i : Nat) :
    crashCountBefore (a :: rest) i = crashCountBefore rest i := by
  simp only [crashCountBefore, List.filter_cons]
  rw [if_neg (fun h => ha (decide_eq_true_eq.mp h).1)]

/-- The segment pairs of a cons with a non-crash head. -/
theorem segPairs_cons_notcrash {a : Nat × Ev} {rest : List (Nat × Ev)} {n : Nat}
    (ha : a.2.ctorIdx ≠ Ev.crash.ctorIdx) :
    segPairs (a :: rest) n =
      (if crashCountBefore rest a.1 = n then a :: segPairs rest n else segPairs rest n) := by
  have hcount : ∀ p, crashCountBefore (a :: rest) p = crashCountBefore rest p :=
    fun p => crashCountBefore_cons_notcrash ha p
  simp only [segPairs, List.filter_cons]
  by_cases hn : crashCountBefore rest a.1 = n
  · rw [if_pos (by simp only [decide_eq_true_eq]; exact ⟨ha, by rw [hcount a.1]; exact hn⟩),
      if_pos hn]
    congr 1
    apply List.filter_congr
    intro p _
    rw [hcount p.1]
  · rw [if_neg (fun h => hn (by rw [← hcount a.1]; exact (decide_eq_true_eq.mp h).2)), if_neg hn]
    apply List.filter_congr
    intro p _
    rw [hcount p.1]

/-- The segment pairs of a cons with a crash head shift the start number. -/
theorem segPairs_cons_crash {a : Nat × Ev} {rest : List (Nat × Ev)} {n : Nat}
    (ha : a.2 = .crash) (hplt : ∀ p ∈ rest, a.1 < p.1) :
    segPairs (a :: rest) (n + 1) = segPairs rest n ∧ segPairs (a :: rest) 0 = [] := by
  have hac : a.2.ctorIdx = Ev.crash.ctorIdx := by rw [ha]
  have hcount : ∀ p ∈ rest, crashCountBefore (a :: rest) p.1 = crashCountBefore rest p.1 + 1 := by
    intro p hp
    show ((a :: rest).filter (fun q => q.2.ctorIdx = Ev.crash.ctorIdx ∧ q.1 < p.1)).length =
      (rest.filter (fun q => q.2.ctorIdx = Ev.crash.ctorIdx ∧ q.1 < p.1)).length + 1
    rw [List.filter_cons, if_pos (by simp only [decide_eq_true_eq]; exact ⟨hac, hplt p hp⟩),
      List.length_cons]
  constructor
  · simp only [segPairs, List.filter_cons]
    rw [if_neg (fun h => (decide_eq_true_eq.mp h).1 hac)]
    apply List.filter_congr
    intro p hp
    rw [hcount p hp]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
  · simp only [segPairs, List.filter_cons]
    rw [if_neg (fun h => (decide_eq_true_eq.mp h).1 hac), List.filter_eq_nil_iff]
    intro p hp h
    have h2 := (decide_eq_true_eq.mp h).2
    rw [hcount p hp] at h2
    omega

theorem courseEv_send {c : Ctx} {m : Message} {ch : Nat} {r : Bool} {a : Option Nat} :
    courseEv (.send c m ch r a) = some (.send c m ch r none) := rfl

/-- The course event of a tick is its untimed form. -/
theorem courseEv_tick {c : Ctx} {d : Nat} {rd : Bool} :
    courseEv (.tick c d rd) = some (.tick c 0 rd) := rfl

/-- The course event of an answer is the answer. -/
theorem courseEv_recv {c : Ctx} {m : Message} : courseEv (.recv c m) = some (.recv c m) := rfl

/-- The course event of a crash is the crash marker. -/
theorem courseEv_crash : courseEv Ev.crash = some Ev.crash := rfl

/-- Touches and transient runs carry no course event. -/
theorem courseEv_touch {c cell w : Nat} : courseEv (.touch c cell w) = none := by
  simp only [courseEv, Ev.timing, Ev.ctx, Ev.ofHw, ↓reduceCtorEq, and_false, false_and,
    ↓reduceIte]

/-- Transient runs carry no course event. -/
theorem courseEv_spec {c pc n cell w : Nat} {sc : List TChoice} {ds : Nat} :
    courseEv (.spec c pc n cell w sc ds) = none := by
  simp only [courseEv, Ev.timing, Ev.ctx, Ev.ofHw, ↓reduceCtorEq, and_false, false_and,
    ↓reduceIte]


end Gabbro.Core.Goal.M1.FamB2
