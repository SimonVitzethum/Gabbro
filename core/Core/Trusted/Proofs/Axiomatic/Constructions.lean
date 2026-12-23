module

public import Core.Staged.Axiomatic

/-
  Small executions of machine B used to show that its guarantees are not decoration. The empty execution
  is well formed and satisfies every guarantee vacuously. An execution with a single access to a cell
  that was never allocated is well formed but violates spatial safety: spatial safety is a real
  requirement and is not implied by well-formedness.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

def emptyEx : Execution :=
  { size := 0, event := fun _ => none, po := fun _ _ => False, handoff := fun _ _ => False,
    domain0 := fun _ => 0 }

theorem emptyEx_event (i : Nat) : emptyEx.event i = none := rfl

theorem emptyEx_event_none {i : Nat} {e : Ev} (h : emptyEx.event i = some e) : False := by
  rw [emptyEx_event] at h
  cases h

theorem emptyEx_noHb (a b : Nat) : ¬ Hb emptyEx a b := by
  intro hb
  induction hb with
  | po h => exact h
  | sw h =>
    rcases h with ⟨_, _, _, _, _, _, _, _, hi, _⟩ | h | ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, hi, _⟩ |
      ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hpdr, _⟩ | ⟨_, _, _, hi, _, _⟩ |
      ⟨_, _, _, _, _, _, hi, _, _, _⟩
    · exact emptyEx_event_none hi
    · exact h
    · exact emptyEx_event_none hi
    · exact emptyEx_event_none hi
    · exact emptyEx_event_none hi
    · exact emptyEx_event_none hi
    · exact emptyEx_event_none hi
    · exact emptyEx_event_none hi
    · exact emptyEx_event_none hi
    · exact emptyEx_event_none hi
    · exact emptyEx_event_none hpdr.1
    · exact emptyEx_event_none hi
    · exact emptyEx_event_none hi
  | trans _ _ ih1 _ => exact ih1

theorem emptyEx_wf : emptyEx.WellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [emptyEx_event]
    exact ⟨fun h => (by cases h), fun h => absurd h (Nat.not_lt_zero i)⟩
  · intro i j e1 e2 h; exact h.elim
  · intro i h; exact h
  · intro i j k h; exact h.elim
  · intro i j e1 e2 hne h1; exact (emptyEx_event_none h1).elim
  · intro i j e1 e2 h; exact h.elim
  · intro i j h; exact h.elim
  · intro k i hk _; rcases hk with hk | hk <;> exact (emptyEx_event_none hk).elim
  · intro k j hk _ _; rcases hk with hk | hk <;> exact (emptyEx_event_none hk).elim
  · intro i j h; exact (emptyEx_noHb i j h).elim
  · intro i j h; exact h.elim


def oneAccess : Execution :=
  { size := 1, event := fun i => if i = 0 then some (Ev.access ⟨0, 0, true⟩ ⟨0, .read, 0, .na, 0, none, 1, 0, 0⟩ none 0) else none,
    po := fun _ _ => False, handoff := fun _ _ => False, domain0 := fun _ => 0 }

theorem oneAccess_event_zero :
    oneAccess.event 0 = some (Ev.access ⟨0, 0, true⟩ ⟨0, .read, 0, .na, 0, none, 1, 0, 0⟩ none 0) := rfl

theorem oneAccess_event_succ {i : Nat} (h : i ≠ 0) : oneAccess.event i = none := by
  show (if i = 0 then _ else none) = none
  simp only [h, ↓reduceIte]

theorem oneAccess_event_some {i : Nat} {ev : Ev} (h : oneAccess.event i = some ev) :
    ev = Ev.access ⟨0, 0, true⟩ ⟨0, .read, 0, .na, 0, none, 1, 0, 0⟩ none 0 := by
  by_cases hi : i = 0
  · subst hi
    rw [oneAccess_event_zero] at h
    exact (Option.some.inj h).symm
  · rw [oneAccess_event_succ hi] at h
    cases h

theorem oneAccess_noHb (a b : Nat) : ¬ Hb oneAccess a b := by
  intro hb
  induction hb with
  | po h => exact h
  | sw h =>
    rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw, _⟩ | h | ⟨c, c', d, e, _, hi, _⟩ | ⟨c, c', _, hi, _⟩ |
      ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, _, _, hj, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, hj, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨hh, ee, ll, hpdr, -⟩ | ⟨hh, ee, vv, hi, -, -⟩ |
      ⟨_, _, _, _, _, _, hi, _, _, _⟩
    · have hev := oneAccess_event_some hi
      cases hev
      exact absurd hw (by decide)
    · exact h
    · have hev := oneAccess_event_some hi
      cases hev
    · have hev := oneAccess_event_some hi
      cases hev
    · have hev := oneAccess_event_some hi
      cases hev
    · have hev := oneAccess_event_some hi
      cases hev
    · have hev := oneAccess_event_some hj
      cases hev
    · have hev := oneAccess_event_some hj
      cases hev
    · have hev := oneAccess_event_some hi
      cases hev
    · have hev := oneAccess_event_some hi
      cases hev
    · have hev := oneAccess_event_some hpdr.1
      cases hev
    · have hev := oneAccess_event_some hi
      cases hev
    · have hev := oneAccess_event_some hi
      cases hev
  | trans _ _ ih1 _ => exact ih1

theorem oneAccess_independent_spatial : ∃ x : Execution, x.WellFormed ∧ ¬ Spatial x := by
  refine ⟨oneAccess, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = 0
      · subst h
        exact ⟨fun _ => Nat.zero_lt_one, fun _ => rfl⟩
      · rw [oneAccess_event_succ h]
        exact ⟨fun h' => (by cases h'), fun hi => absurd (Nat.lt_one_iff.mp hi) h⟩
    · intro i j e1 e2 h; exact h.elim
    · intro i h; exact h
    · intro i j k h; exact h.elim
    · intro i j e1 e2 hne h1 h2 h3
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · exact absurd (hi.trans hj.symm) hne
      · rw [oneAccess_event_succ hj] at h2; cases h2
      · rw [oneAccess_event_succ hi] at h1; cases h1
      · rw [oneAccess_event_succ hi] at h1; cases h1
    · intro i j e1 e2 h; exact h.elim
    · intro i j h; exact h.elim
    · intro k i hk _
      rcases hk with hk | hk <;> cases oneAccess_event_some hk
    · intro k j hk _ _
      rcases hk with hk | hk <;> cases oneAccess_event_some hk
    · intro i j h; exact (oneAccess_noHb i j h).elim
    · intro i j h; exact h.elim
  · intro h
    obtain ⟨_, _, n, size, owner, label, kind, purpose, hc, _⟩ :=
      h.1.1 0 ⟨0, 0, true⟩ ⟨0, .read, 0, .na, 0, none, 1, 0, 0⟩ none 0 oneAccess_event_zero
    rcases hc with ⟨c, dur, ly, shp, hn⟩ | ⟨c, dur, ly, shp, _, hn⟩ <;> cases oneAccess_event_some hn

end Gabbro.Core.Axiomatic
