module

public import Core.Trusted.Proofs.AB.Several.Next.Late

/-
  Happens-before out of the last events of a context of machine B: where a context only loads, ticks and touches behind
  one of its plain writes, that write is ordered before no other write of the word (`Endmost.no_later`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- An event that orders nothing behind it but its own context: a plain access, a tick or a touch. -/
def Ev.plainly : Ev → Bool
  | .access _ e _ _ => e.order == .na
  | .tick .. | .touch .. => true
  | _ => false

/-- An event that a plain access of another context may come before: a crash, a stop from outside, a revoke or a
    drain. -/
def Ev.gathers : Ev → Bool
  | .crash | .crashWarm | .preempt .. | .revoke .. | .drainDev .. | .drainDevTo .. => true
  | _ => false

/-- An event that writes nothing: a plain load, a tick or a touch. -/
def Ev.resting : Ev → Bool
  | .access _ e _ _ => e.order == .na && !e.kind.writes
  | .tick .. | .touch .. => true
  | _ => false

theorem Ev.resting.plainly {e : Ev} (h : e.resting = true) : e.plainly = true := by
  cases e <;> first | exact h | exact (Bool.and_eq_true_iff.mp h).1

variable {L : List Ev} {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} {img ua : Nat → Nat}

/-- A plain event starts no edge between two contexts. -/
theorem Sw.not_plain (hg : L.any Ev.gathers = false) {i j : Nat} {e : Ev} (he : L[i]? = some e)
    (hp : e.plainly = true) : ¬ Sw (Execution.ofList L dom0 dur img ua) i j := by
  have no : ∀ {e' : Ev}, L[i]? = some e' → e'.plainly = false → False := fun h g => by
    cases he.symm.trans h
    rw [hp] at g
    cases g
  have no' : ∀ {e' : Ev}, L[j]? = some e' → e'.gathers = true → False := fun h g =>
    List.any_eq_false.mp hg _ (List.mem_of_getElem? h) g
  rintro (⟨_, e1, _, _, _, _, _, _, h, -, -, ho, -⟩ | h | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ |
    ⟨-, ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩⟩ | ⟨_, _, _, _, _, _, _, -, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ |
    ⟨_, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, -, h⟩ | ⟨_, _, _, h, -⟩ |
    ⟨_, _, _, _, _, _, h, -⟩ | h)
  · refine no h ?_
    show (e1.order == .na) = false
    cases hq : e1.order <;> rw [hq] at ho <;> first | rfl | cases ho
  · obtain ⟨-, h⟩ := h
    rcases h with ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, h, -⟩ | ⟨-, h | h⟩ | ⟨_, _, _, _, _, h, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨h | h, -⟩ | ⟨_, _, _, h, -⟩
    · exact no h rfl
    · exact no h rfl
    · exact no' h rfl
    · exact no' h rfl
    all_goals exact no h rfl
  · exact no h rfl
  · exact no h rfl
  · exact no' h rfl
  · exact no h rfl
  · exact no' h rfl
  · exact no h rfl
  · exact no h rfl
  · exact no h rfl
  · exact no' h rfl
  · exact no h rfl
  · exact no h rfl
  · obtain ⟨w, _, _, e1, _, _, _, _, _, _, h1, -, -, -, -, -, -, -, ha, -⟩ := h
    rcases ha with ⟨rfl, ha⟩ | ⟨-, ha⟩
    · refine no h1 ?_
      show (e1.order == .na) = false
      rw [ha]
      rfl
    · exact no ha rfl

/-- From the position `w` on, context `c` does nothing that orders another context behind it. -/
structure Endmost (L : List Ev) (c : Ctx) (w : Nat) : Prop where
  alone : L.any Ev.gathers = false
  first : ∀ e, L[w]? = some e → e.ctx = c ∧ e.plainly = true
  rest : (L.drop (w + 1)).all (fun e => e.ctx != c || e.resting) = true

theorem Endmost.at (T : Endmost L c w) {k : Nat} {e : Ev} (h : w < k) (he : L[k]? = some e) (hc : e.ctx = c) :
    e.resting = true := by
  have h1 : (L.drop (w + 1))[k - (w + 1)]? = some e := by
    rw [List.getElem?_drop, Nat.add_sub_cancel' h]
    exact he
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp T.rest e (List.mem_of_getElem? h1)) with h2 | h2
  · exact absurd hc (bne_iff_ne.mp h2)
  · exact h2

theorem Endmost.hb (T : Endmost L c w) {i j : Nat} (h : Hb (Execution.ofList L dom0 dur img ua) i j) :
    w ≤ i → (∃ e, L[i]? = some e ∧ e.ctx = c) → w < j ∧ ∃ e, L[j]? = some e ∧ e.ctx = c := by
  induction h with
  | po h =>
    rintro hw ⟨e, he, hc⟩
    obtain ⟨hl, a, b, ha, hb, hab, -⟩ := h
    cases he.symm.trans ha
    exact ⟨Nat.lt_of_le_of_lt hw hl, b, hb, hab.symm.trans hc⟩
  | @sw i j h =>
    rintro hw ⟨e, he, hc⟩
    refine absurd h (Sw.not_plain T.alone he ?_)
    rcases Nat.eq_or_lt_of_le hw with rfl | hw
    · exact (T.first e he).2
    · exact Ev.resting.plainly (T.at hw he hc)
  | trans _ _ h1 h2 =>
    intro hw he
    obtain ⟨h3, h4⟩ := h1 hw he
    exact h2 (Nat.le_of_lt h3) h4

/-- Nothing that changes a word is ordered behind the plain write at `w`. -/
theorem Endmost.no_later (T : Endmost L c w) {e₀ : Ev} (h0 : L[w]? = some e₀) (u l : Nat)
    (hu : (Execution.ofList L dom0 dur img ua).Updates u l) : ¬ Hb (Execution.ofList L dom0 dur img ua) w u := by
  intro h
  obtain ⟨h1, e, he, hc⟩ := T.hb h (Nat.le_refl _) ⟨e₀, h0, (T.first e₀ h0).1⟩
  have hi := T.at h1 he hc
  have no : ∀ {e' : Ev}, L[u]? = some e' → e'.resting = false → False := fun h g => by
    cases he.symm.trans h
    rw [hi] at g
    cases g
  rcases hu with (⟨_, e1, _, _, h, hk, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, h, -⟩) |
    (⟨_, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, h, -⟩) | ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, h⟩
  · refine no h ?_
    show (e1.order == .na && !e1.kind.writes) = false
    rw [hk]
    exact Bool.and_false _
  all_goals exact no h rfl

/-- A list of events goes on in every longer one. -/
theorem ofList_extends (M : List Ev) :
    (Execution.ofList L dom0 dur img ua).Extends (Execution.ofList (L ++ M) dom0 dur img ua) := by
  have h : ∀ i, i < L.length → (L ++ M)[i]? = L[i]? := fun i hi => List.getElem?_append_left hi
  refine ⟨by show L.length ≤ (L ++ M).length; rw [List.length_append]; exact Nat.le_add_right _ _, rfl, h,
    fun i j hi hj => ⟨?_, ⟨canonical_below (fun k hk => (h k hk).symm) hj, canonical_below h hj⟩⟩⟩
  show (_ ∧ _) ↔ (_ ∧ _)
  rw [h i hi, h j hj]

end Gabbro.Core.Axiomatic
