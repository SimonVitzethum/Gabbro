module

public import Mathlib.Data.List.Induction
public import Core.Trusted.Axiomatic.Behaviour
public import Core.Trusted.Axiomatic.OfEvents

/-
  What a context does in the execution of an event list, as a list: its events that are neither the hardware's nor
  timing, without indices and durations.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.Port

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

/-- The event is one of the thread of `c`. -/
def seenBy (c : Ctx) (e : Ev) : Bool := decide (e.ctx = c) && !e.ofHw && !e.timing

theorem seenBy_iff {c : Ctx} {e : Ev} : seenBy c e = true ↔ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false := by
  rw [seenBy, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true', Bool.not_eq_true', and_assoc]

/-- The thread of `c` in an event list. -/
def thread (c : Ctx) (evs : List Ev) : List Ev := (evs.filter (seenBy c)).map Ev.untimed

/-- The indices of that thread. -/
def seenAt (c : Ctx) (evs : List Ev) : List Nat :=
  (List.range evs.length).filter fun i => (evs[i]?).any (seenBy c)

theorem mem_seenAt {c : Ctx} {evs : List Ev} {i : Nat} :
    i ∈ seenAt c evs ↔ ∃ e, evs[i]? = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false := by
  rw [seenAt, List.mem_filter, List.mem_range, Option.any_eq_true]
  constructor
  · rintro ⟨-, e, h1, h2⟩
    exact ⟨e, h1, seenBy_iff.mp h2⟩
  · rintro ⟨e, h1, h2⟩
    exact ⟨(List.getElem?_eq_some_iff.mp h1).1, e, h1, seenBy_iff.mpr h2⟩

theorem seenAt_sorted (c : Ctx) (evs : List Ev) : (seenAt c evs).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem seenAt_events (c : Ctx) (evs : List Ev) :
    (seenAt c evs).map (fun i => (evs[i]?).map Ev.untimed) = (thread c evs).map some := by
  induction evs using List.reverseRecOn with
  | nil => rfl
  | append_singleton evs e ih =>
    have h1 : (seenAt c (evs ++ [e])) = seenAt c evs ++ if seenBy c e = true then [evs.length] else [] := by
      rw [seenAt, List.length_append, List.length_singleton, List.range_succ, List.filter_append]
      refine congrArg₂ (· ++ ·) (List.filter_congr fun i hi => ?_) ?_
      · rw [List.getElem?_append_left (List.mem_range.mp hi)]
      · rw [List.filter_cons, List.filter_nil, List.getElem?_concat_length, Option.any_some]
    have h2 : thread c (evs ++ [e]) = thread c evs ++ if seenBy c e = true then [e.untimed] else [] := by
      rw [thread, List.filter_append, List.map_append, List.filter_cons, List.filter_nil]
      cases seenBy c e <;> rfl
    have h3 : (seenAt c evs).map (fun i => ((evs ++ [e])[i]?).map Ev.untimed) = (thread c evs).map some := by
      rw [← ih]
      refine List.map_congr_left fun i hi => ?_
      obtain ⟨_, h4, -⟩ := mem_seenAt.mp hi
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h4).1]
    rw [h1, h2, List.map_append, List.map_append, h3]
    cases seenBy c e with
    | false => rfl
    | true =>
      refine congrArg _ ?_
      change [((evs ++ [e])[evs.length]?).map Ev.untimed] = [some e.untimed]
      rw [List.getElem?_concat_length]
      rfl

/-- Two increasing lists with the same members are one. -/
theorem increasing_unique : ∀ {l l' : List Nat}, l.Pairwise (· < ·) → l'.Pairwise (· < ·) →
    (∀ i, i ∈ l ↔ i ∈ l') → l = l'
  | [], [], _, _, _ => rfl
  | [], b :: l', _, _, h => ((List.not_mem_nil) ((h b).mpr List.mem_cons_self)).elim
  | a :: l, [], _, _, h => ((List.not_mem_nil) ((h a).mp List.mem_cons_self)).elim
  | a :: l, b :: l', ha, hb, h => by
    obtain ⟨ha₁, ha₂⟩ := List.pairwise_cons.mp ha
    obtain ⟨hb₁, hb₂⟩ := List.pairwise_cons.mp hb
    have hab : a = b := by
      rcases List.mem_cons.mp ((h a).mp List.mem_cons_self) with h1 | h1
      · exact h1
      · rcases List.mem_cons.mp ((h b).mpr List.mem_cons_self) with h2 | h2
        · exact h2.symm
        · exact absurd (ha₁ b h2) (Nat.lt_asymm (hb₁ a h1))
    subst hab
    refine congrArg (a :: ·) (increasing_unique ha₂ hb₂ fun p => ⟨fun hp => ?_, fun hp => ?_⟩)
    · rcases List.mem_cons.mp ((h p).mp (List.mem_cons_of_mem _ hp)) with rfl | h1
      · exact absurd (ha₁ p hp) (Nat.lt_irrefl _)
      · exact h1
    · rcases List.mem_cons.mp ((h p).mpr (List.mem_cons_of_mem _ hp)) with rfl | h1
      · exact absurd (hb₁ p hp) (Nat.lt_irrefl _)
      · exact h1

theorem map_some_injective : ∀ {l l' : List Ev}, l.map some = l'.map some → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: l, b :: l', h => by
    rw [List.map_cons, List.map_cons] at h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    rw [Option.some.inj h1, map_some_injective h2]

/-- What a context does in the execution of an event list is its thread in the list. -/
theorem threadIs_ofList {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)} {img ua : Nat → Nat} {c : Ctx}
    {es : List Ev} : (Execution.ofList evs dom dur img ua).ThreadIs Ev.untimed c es ↔ es = thread c evs := by
  constructor
  · rintro ⟨is, h1, h2, h3⟩
    have h4 : is = seenAt c evs := increasing_unique (h1.imp fun h => h.1) (seenAt_sorted c evs) fun i =>
      (h2 i).trans mem_seenAt.symm
    rw [h4] at h3
    exact map_some_injective (h3.symm.trans (seenAt_events c evs))
  · rintro rfl
    refine ⟨seenAt c evs, ?_, fun i => mem_seenAt, seenAt_events c evs⟩
    refine (List.pairwise_iff_forall_sublist.mpr fun {a b} hs => ?_)
    have hlt := List.pairwise_iff_forall_sublist.mp (seenAt_sorted c evs) hs
    obtain ⟨x, h1, h2, h3, -⟩ := mem_seenAt.mp (hs.subset List.mem_cons_self)
    obtain ⟨y, h4, h5, h6, -⟩ := mem_seenAt.mp (hs.subset (List.mem_cons_of_mem _ List.mem_cons_self))
    exact ⟨hlt, x, y, h1, h4, h2.trans h5.symm, h3, h6⟩

theorem sameThreads_ofList {evs evs' : List Ev} {dom dom' : Ctx → Nat} {dur dur' : Option (Nat × Nat)}
    {img ua img' ua' : Nat → Nat} (h : ∀ c, thread c evs = thread c evs') :
    SameThreads Ev.untimed (Execution.ofList evs dom dur img ua) (Execution.ofList evs' dom' dur' img' ua') :=
  fun c es => by rw [threadIs_ofList, threadIs_ofList, h c]

theorem thread_append (c : Ctx) (evs evs' : List Ev) : thread c (evs ++ evs') = thread c evs ++ thread c evs' := by
  rw [thread, List.filter_append, List.map_append]
  rfl

/-- Two events a context does alike: they differ in indices and durations only. -/
structure Alike₁ (e e' : Ev) : Prop where
  ctx : e.ctx = e'.ctx
  hw : e.ofHw = e'.ofHw
  timing : e.timing = e'.timing
  untimed : e.untimed = e'.untimed

theorem Alike₁.thread {e e' : Ev} (h : Alike₁ e e') (c : Ctx) : thread c [e] = thread c [e'] := by
  have h1 : seenBy c e = seenBy c e' := by rw [seenBy, seenBy, h.ctx, h.hw, h.timing]
  rw [Port.thread, Port.thread, List.filter_cons, List.filter_nil, List.filter_cons, List.filter_nil, h1]
  cases seenBy c e' with
  | false => rfl
  | true => exact congrArg (fun x => [x]) h.untimed

theorem thread_timing {e : Ev} (h : e.timing = true) (c : Ctx) : thread c [e] = [] := by
  rw [Port.thread, List.filter_cons, List.filter_nil, seenBy, h, Bool.not_true, Bool.and_false]
  rfl

theorem thread_ofHw {e : Ev} (h : e.ofHw = true) (c : Ctx) : thread c [e] = [] := by
  rw [Port.thread, List.filter_cons, List.filter_nil, seenBy, h, Bool.not_true, Bool.and_false, Bool.false_and]
  rfl

end Gabbro.Core.Lang.M0a.Port
