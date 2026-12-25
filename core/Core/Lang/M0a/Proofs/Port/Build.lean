module

public import Mathlib.Data.Nat.Nth
public import Core.Lang.M0a.Proofs.Port.Follow

/-
  The execution at another time a recipe makes (`exists_ported`): the events of the first one but the touches of the
  outside and the jumps of the clock, moved up, each made from the timing states the ones before it left.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.Port

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

/-! ### Places -/

/-- No event the second execution leaves out stands at `k`. -/
def staysAt (x : Execution) (k : Nat) : Bool := !(x.event k).any gone

theorem staysAt_iff {x : Execution} {k : Nat} : staysAt x k = true ↔ ∀ e, x.event k = some e → gone e = false := by
  rw [staysAt]
  cases h : x.event k with
  | none => exact ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | some e =>
    show (!gone e) = true ↔ _
    rw [Bool.not_eq_true']
    exact ⟨fun h e' h' => by cases h'; exact h, fun h => h e rfl⟩

/-- The place of an event in the second execution. -/
def newAt (x : Execution) (k : Nat) : Nat := Nat.count (fun k => staysAt x k = true) k

/-- The place in the first execution of an event of the second. -/
noncomputable def oldAt (x : Execution) (k : Nat) : Nat := Nat.nth (fun k => staysAt x k = true) k

theorem newAt_mono (x : Execution) : ∀ a b, a ≤ b → newAt x a ≤ newAt x b := fun _ _ h => Nat.count_monotone _ h

section
variable {x : Execution} (wf : x.WellFormed)
include wf

theorem stays_infinite : (Set.ofPred fun k => staysAt x k = true).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a => ⟨a + x.size + 1, ?_, by omega⟩
  have h : staysAt x (a + x.size + 1) = true := staysAt_iff.mpr fun e he => by
    have h1 := (wf.domain (a + x.size + 1)).mp (by rw [he]; rfl)
    omega
  exact h

theorem newAt_oldAt (k : Nat) : newAt x (oldAt x k) = k := Nat.count_nth_of_infinite (stays_infinite wf) k
theorem oldAt_newAt {k : Nat} (h : staysAt x k = true) : oldAt x (newAt x k) = k :=
  Nat.nth_count (p := fun k => staysAt x k = true) h
theorem oldAt_lt (a b : Nat) : oldAt x a < oldAt x b ↔ a < b := Nat.nth_lt_nth (stays_infinite wf)
theorem oldAt_stays (k : Nat) : staysAt x (oldAt x k) = true := Nat.nth_mem_of_infinite (stays_infinite wf) k

end

/-! ### Histories -/

/-- The timing states an event leaves. -/
def leaves (e : Option Ev) (W : Nat → Nat) (cell : Nat) : Nat :=
  (e.bind Ev.setsCell).elim (W cell) fun p => if p.1 = cell then p.2 else W cell

/-- The timing states up to `n` of the events `mk` makes. -/
def histTo (mk : Nat → (Nat → Nat → Nat) → Option Ev) (u : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0 => fun _ => u
  | n + 1 => fun j => if j ≤ n then histTo mk u n j else leaves (mk n (cut n (histTo mk u n))) (histTo mk u n n)

theorem histTo_stays (mk : Nat → (Nat → Nat → Nat) → Option Ev) (u : Nat → Nat) (n j : Nat) (h : j ≤ n) :
    histTo mk u n j = histTo mk u j j := by
  induction n with
  | zero => cases Nat.le_zero.mp h; rfl
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · rw [← ih (Nat.le_of_lt_succ h)]
      exact if_pos (Nat.le_of_lt_succ h)
    · rw [h]

/-- Events made one after another from the timing states so far. -/
theorem exists_history (mk : Nat → (Nat → Nat → Nat) → Option Ev) (u : Nat → Nat) :
    ∃ (ev : Nat → Option Ev) (W : Nat → Nat → Nat), W 0 = u ∧ (∀ n, ev n = mk n (cut n W)) ∧
      ∀ n, W (n + 1) = leaves (ev n) (W n) := by
  have same : ∀ n, cut n (histTo mk u n) = cut n fun j => histTo mk u j j := fun n => funext fun j => by
    unfold cut
    by_cases h : j ≤ n
    · rw [if_pos h, if_pos h, histTo_stays mk u n j h]
    · rw [if_neg h, if_neg h]
  refine ⟨fun n => mk n (cut n fun j => histTo mk u j j), fun j => histTo mk u j j, rfl, fun _ => rfl, fun n => ?_⟩
  dsimp only
  rw [← same]
  exact if_neg (Nat.not_succ_le_self n)

theorem uarchAt_leaves {y : Execution} {W : Nat → Nat → Nat} (h0 : W 0 = y.ua0)
    (h : ∀ n, W (n + 1) = leaves (y.event n) (W n)) : y.uarchAt = W := by
  refine funext fun n => ?_
  induction n with
  | zero => rw [h0]; rfl
  | succ n ih =>
    rw [h, ← ih]
    refine funext fun cell => ?_
    show (List.range (n + 1)).foldl _ _ = _
    rw [List.range_succ, List.foldl_append]
    rfl

/-! ### The execution -/

/-- A recipe makes an execution at another time. -/
theorem exists_ported {x : Execution} (hs : ∀ k e, x.event k = some e → Simple e) (hd : x.durRegion = none)
    (hh : x.handoff = canonicalHandoff x.event) (wf : x.WellFormed) (ρ : Recipe)
    (hρ : ∀ k e, x.event k = some e → gone e = false → ∀ U, Told (newAt x) e (ρ k U e)) :
    ∃ y, Ported x y (newAt x) (oldAt x) ∧ y.img0 = x.img0 ∧ y.ua0 = x.ua0 ∧
      ∀ k e, x.event k = some e → gone e = false →
        y.event (newAt x k) = some (ρ k (cut (newAt x k) y.uarchAt) e) := by
  obtain ⟨ev, W, h0, h1, h2⟩ := exists_history (fun n U => (x.event (oldAt x n)).map (ρ (oldAt x n) U)) x.ua0
  let y : Execution := ⟨newAt x x.size, ev, fun a b => x.po (oldAt x a) (oldAt x b), canonicalHandoff ev, x.domain0,
    none, x.img0, x.ua0, fun _ => none⟩
  have hu : y.uarchAt = W := uarchAt_leaves h0 h2
  refine ⟨y, ⟨newAt_oldAt wf, oldAt_lt wf, fun k h => oldAt_newAt wf (staysAt_iff.mpr h), fun k => ?_, hs, rfl, hd, rfl,
    rfl, fun _ => rfl, fun _ _ => Iff.rfl, hh, rfl, wf⟩, rfl, rfl, fun k e he hg => ?_⟩
  · have h3 : y.event k = (x.event (oldAt x k)).map (ρ (oldAt x k) (cut k W)) := h1 k
    rw [h3]
    cases h : x.event (oldAt x k) with
    | none => exact .inl ⟨rfl, rfl⟩
    | some e => exact .inr ⟨e, _, rfl, rfl, hρ _ e h (staysAt_iff.mp (oldAt_stays wf k) e h) _⟩
  · have hk : oldAt x (newAt x k) = k := oldAt_newAt wf (staysAt_iff.mpr fun e' h' => by
      rw [he] at h'; cases h'; exact hg)
    have h3 : y.event (newAt x k) = (x.event (oldAt x (newAt x k))).map
      (ρ (oldAt x (newAt x k)) (cut (newAt x k) W)) := h1 _
    rw [h3, hk, he, hu]
    rfl

/-- The empty execution. -/
def noExec : Execution := ⟨0, fun _ => none, fun _ _ => False, canonicalHandoff fun _ => none, fun _ => 0, none,
  fun _ => 0, fun _ => 0, fun _ => none⟩

theorem noExec_event {k : Nat} {e : Ev} (h : noExec.event k = some e) : False := by
  cases (h : none = some e)

theorem noExec_edge {a b : Nat} : ¬ Edge noExec a b := fun h => by
  rcases edge_simple (x := noExec) (fun _ _ h => (noExec_event h).elim) h with h | ⟨-, h⟩ | ⟨_, _, _, _, _, h, _⟩
      | ⟨_, _, _, h, _⟩
  · exact h
  · rcases h with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, h, _⟩ | ⟨⟨_, h⟩, _⟩ | ⟨_, _, _, _, _, h, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨h | h, _⟩ | ⟨_, _, _, h, _⟩ <;>
      exact noExec_event (k := 0) h
  · exact noExec_event (k := 0) h
  · exact noExec_event (k := 0) h

/-- The premises of a port can hold together. -/
theorem ported_erfuellbar : ∃ x y f g, Ported x y f g := by
  have hw : noExec.WellFormed :=
    { domain := fun i => ⟨fun h => Bool.noConfusion h, fun h => absurd h (Nat.not_lt_zero _)⟩
      poSameCtx := fun _ _ _ _ h => h.elim
      poIrrefl := fun _ h => h
      poTrans := fun _ _ _ h => h.elim
      poTotal := fun _ _ _ _ _ h => (noExec_event h).elim
      poProgram := fun _ _ _ _ h => h.elim
      handoffShape := fun _ _ h => (noExec_edge (.inr (.inr (.inl h)))).elim
      crashIn := fun _ _ h => h.elim (fun h => (noExec_event h).elim) fun h => (noExec_event h).elim
      crashOut := fun _ _ h => h.elim (fun h => (noExec_event h).elim) fun h => (noExec_event h).elim
      hbForward := fun i j h => by
        rcases Relation.TransGen.head'_iff.mp (hb_edges.mp h) with ⟨_, h, -⟩
        exact (noExec_edge h).elim
      poIn := fun _ _ h => h.elim }
  obtain ⟨y, P, -⟩ := exists_ported (x := noExec) (fun _ _ h => (noExec_event h).elim) rfl rfl hw
    (fun _ _ e => e) fun _ _ h => (noExec_event h).elim
  exact ⟨_, y, _, _, P⟩

end Gabbro.Core.Lang.M0a.Port
