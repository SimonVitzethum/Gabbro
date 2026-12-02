module

public import Core.Trusted.Proofs.AB.Read.Forward

/-
  The access events of A and of its reading correspond one to one and in order: the `k`-th event A records
  is read as the `k`-th access event of B, equal to it but for the write it names, which the reading turns
  from an index among A's events into an index among B's events.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- An access event without the write it reads from. -/
def noRf (e : Event) : Event := { e with rf := none }

/-- Whether a step of A is an access. -/
def stepAccess : Step → Bool
  | .access .. => true
  | _ => false

/-- The events a step of A records. -/
def stepEvents : Step → List Event
  | .access _ _ ev _ _ => [ev]
  | _ => []

theorem readStep_isAccess (s : State) (evs : List Ev) (r : Step) : isAccess (readStep s evs r) = stepAccess r := by
  cases r <;> rfl

theorem apply_events (s : State) (r : Step) : (Step.apply s r).events = s.events ++ stepEvents r := by
  cases r <;> first | rfl | exact (List.append_nil _).symm

theorem stepEvents_of_not {r : Step} (h : stepAccess r = false) : stepEvents r = [] := by
  cases r <;> first | rfl | cases h

theorem stepAccess_true {r : Step} (h : stepAccess r = true) :
    ∃ c via ev a d, r = .access c via ev a d := by
  cases r <;> first | exact ⟨_, _, _, _, _, rfl⟩ | cases h

theorem accessIndices_snoc (evs : List Ev) (x : Ev) :
    accessIndices (evs ++ [x]) = accessIndices evs ++ (if isAccess x = true then [evs.length] else []) := by
  unfold accessIndices
  rw [List.length_append, List.length_singleton, show evs.length + 1 = Nat.succ evs.length from rfl,
    List.range_succ, List.filter_append]
  congr 1
  · apply List.filter_congr
    intro j hj
    rw [List.mem_range] at hj
    unfold accessAt
    rw [List.getElem?_append_left hj]
  · have hx : accessAt (evs ++ [x]) evs.length = isAccess x := by
      unfold accessAt
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    simp only [List.filter_cons, List.filter_nil, hx]

theorem accessIndices_lt {evs : List Ev} {i : Nat} (h : i ∈ accessIndices evs) : i < evs.length := by
  rw [accessIndices, List.mem_filter, List.mem_range] at h
  exact h.1

theorem accessIndices_sorted (evs : List Ev) : (accessIndices evs).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

/-- In the access indices, a later position holds a larger index. -/
theorem accessIndices_order {evs : List Ev} {k k' i i' : Nat} (hk : (accessIndices evs)[k]? = some i)
    (hk' : (accessIndices evs)[k']? = some i') (hlt : i < i') : k < k' := by
  have hs := List.pairwise_iff_getElem.mp (accessIndices_sorted evs)
  obtain ⟨hkl, hki⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨hkl', hki'⟩ := List.getElem?_eq_some_iff.mp hk'
  apply Nat.lt_of_not_le
  intro hle
  rcases Nat.eq_or_lt_of_le hle with heq | hlt'
  · subst heq
    rw [hki] at hki'
    omega
  · have := hs k' k hkl' hkl hlt'
    rw [hki, hki'] at this
    omega

/-- The access events of B read so far and the events A recorded correspond, position by position. -/
def AccInv (evs : List Ev) (es : List Event) : Prop :=
  (accessIndices evs).length = es.length ∧
  ∀ (k i : Nat) (w : Event), (accessIndices evs)[k]? = some i → es[k]? = some w →
    ∃ h e a d, evs[i]? = some (Ev.access h e a d) ∧ noRf e = noRf w

theorem singleton_get {α : Type} {x y : α} {k : Nat} (h : [x][k]? = some y) : k = 0 ∧ y = x := by
  cases k with
  | zero => exact ⟨rfl, (Option.some.inj h).symm⟩
  | succ k =>
    rw [List.getElem?_cons_succ, List.getElem?_nil] at h
    cases h

theorem accInv_step {evs : List Ev} {s : State} (r : Step) (h : AccInv evs s.events) :
    AccInv (evs ++ [readStep s evs r]) (Step.apply s r).events := by
  obtain ⟨hlen, hall⟩ := h
  unfold AccInv
  rw [apply_events, accessIndices_snoc, readStep_isAccess]
  cases hb : stepAccess r with
  | false =>
    rw [stepEvents_of_not hb, if_neg Bool.false_ne_true, List.append_nil, List.append_nil]
    refine ⟨hlen, fun k i w hk hw => ?_⟩
    obtain ⟨h', e, a, d, he, hrf⟩ := hall k i w hk hw
    have hi := accessIndices_lt (List.mem_of_getElem? hk)
    exact ⟨h', e, a, d, by rw [List.getElem?_append_left hi]; exact he, hrf⟩
  | true =>
    obtain ⟨c, via, ev, a, d, rfl⟩ := stepAccess_true hb
    rw [if_pos rfl]
    show (accessIndices evs ++ [evs.length]).length = (s.events ++ [ev]).length ∧ _
    refine ⟨by rw [List.length_append, List.length_append, hlen]; rfl, fun k i w hk hw => ?_⟩
    by_cases hkl : k < (accessIndices evs).length
    · rw [List.getElem?_append_left hkl] at hk
      rw [List.getElem?_append_left (hlen ▸ hkl)] at hw
      obtain ⟨h', e, a', d', he, hrf⟩ := hall k i w hk hw
      have hi := accessIndices_lt (List.mem_of_getElem? hk)
      exact ⟨h', e, a', d', by rw [List.getElem?_append_left hi]; exact he, hrf⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hkl)] at hk
      rw [List.getElem?_append_right (hlen ▸ Nat.le_of_not_lt hkl)] at hw
      obtain ⟨_, rfl⟩ := singleton_get hk
      obtain ⟨_, hwe⟩ := singleton_get hw
      rw [hwe]
      refine ⟨toHandle via, { ev with rf := ev.rf.bind (accessIndex evs) }, a.bind (answerIndex evs c), d, ?_, rfl⟩
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl

theorem accInv_readRun (s : State) (acc : List Ev) (rs : Run) (h : AccInv acc s.events) :
    AccInv (readRun s acc rs) (s.after rs).events := by
  induction rs generalizing s acc with
  | nil => exact h
  | cons r rs ih => exact ih (Step.apply s r) _ (accInv_step r h)

theorem accInv_empty (dom : Ctx → Domain) : AccInv [] (State.empty dom).events :=
  ⟨rfl, fun _ _ _ hk _ => by cases hk⟩

/-- Every access event of the reading stands at a position of the access indices, and A recorded an event
    equal to it but for the write it reads from at that position. -/
theorem accInv_of_access {evs : List Ev} {es : List Event} (hinv : AccInv evs es) {i : Nat} {h : Handle}
    {e : Event} {a : Option Nat} {d : Nat} (hi : evs[i]? = some (.access h e a d)) :
    ∃ (k : Nat) (w : Event), (accessIndices evs)[k]? = some i ∧ es[k]? = some w ∧ noRf e = noRf w := by
  have hmem : i ∈ accessIndices evs := by
    rw [accessIndices, List.mem_filter, List.mem_range]
    refine ⟨(List.getElem?_eq_some_iff.mp hi).1, ?_⟩
    unfold accessAt
    rw [hi]
    rfl
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  have hkl : k < es.length := hinv.1 ▸ (List.getElem?_eq_some_iff.mp hk).1
  have hw : es[k]? = some es[k] := List.getElem?_eq_getElem hkl
  obtain ⟨h', e', a', d', he', hrf⟩ := hinv.2 k i es[k] hk hw
  rw [hi] at he'
  cases he'
  exact ⟨k, es[k], hk, hw, hrf⟩

end Gabbro.Core.AB
