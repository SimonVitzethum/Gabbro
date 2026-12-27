module

public import Core.Lang.M0a.Proofs.Port.Seen
public import Core.Lang.M0a.Proofs.NonVacuous.Single.Varied
public import Core.Lang.M0a.Proofs.Refuted.ListB3
public import Core.Lang.M0a.Proofs.NonVacuous.Secret.Spy

/-
  The course and the inputs of a context in a run that shows only instructions of the program, each a filter of the
  event list.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

/-- An event a run of the texts below may show. -/
def homely : Axiomatic.Ev → Bool
  | .alloc .. | .allocFail .. | .spawn .. | .spawnFail .. | .share .. | .tick .. | .touch ..
  | .send .. | .crypto .. => true
  | .access _ e _ _ => e.exch == none
  | _ => false

/-- An input among them. -/
def fed : Axiomatic.Ev → Bool
  | .alloc .. | .allocFail .. | .spawn .. | .spawnFail .. => true
  | _ => false

/-- Only such events, none of an outside party. -/
structure Homely (o : Ctx → Bool) (x : Execution) (L : List Axiomatic.Ev) : Prop where
  event : ∀ i, x.event i = L[i]?
  all : ∀ e ∈ L, homely e = true ∧ o e.ctx = false

variable {o : Ctx → Bool} {x y : Execution} {L : List Axiomatic.Ev}

theorem Homely.at (H : Homely o x L) {i : Nat} {e : Axiomatic.Ev} (h : x.event i = some e) :
    homely e = true ∧ o e.ctx = false := H.all e (List.mem_of_getElem? ((H.event i).symm.trans h))

theorem Homely.start (H : Homely o x L) (i : Nat) : x.startOf i = 0 := by
  unfold Execution.startOf
  refine List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun k _ hk => ?_)
  rcases (@decide_eq_true_iff _ (_)).mp hk |>.1 with h1 | h1 <;> cases (H.at h1).1

theorem Homely.input (H : Homely o x L) {i : Nat} {e : Axiomatic.Ev} (h : x.event i = some e) :
    x.InputAt o i ↔ fed e = true := by
  constructor
  · rintro (⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, _, _, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ |
      ⟨_, _, _, h1 | h1⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨e', h1, h2, _⟩ | ⟨e', j, h1, _, h2⟩)
    · cases (H.at h1).1
    · cases (H.at h1).1
    · rcases h1 with ⟨_, _, _, _, h1⟩ | ⟨_, _, _, _, _, h1⟩
      · cases h.symm.trans h1; rfl
      · cases (H.at h1).1
    · cases h.symm.trans h1; rfl
    · cases h.symm.trans h1; rfl
    · cases h.symm.trans h1; rfl
    · have h3 := eq_of_beq (show (_ == none) = true from (H.at h1).1)
      rw [h2] at h3; cases h3
    · exact nomatch h2.symm.trans (H.at h1).2
    · rcases h2 with ⟨_, _, _, _, h2, h3⟩ | ⟨_, _, h2⟩ | h2
      · exact nomatch h3.symm.trans (H.at h2).2
      · cases (H.at h2).1
      · rw [H.start, H.start] at h2; exact absurd h2 (Nat.lt_irrefl _)
  · intro h1
    cases e <;> first | cases h1 | skip
    · exact .inr (.inr (.inl ⟨_, _, _, _, _, _, _, .inl ⟨_, _, _, _, h⟩⟩))
    all_goals first
      | exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, h⟩)))
      | exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, .inl h⟩))))
      | exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, .inr h⟩))))

theorem Homely.cand (H : Homely o x L) {c i : Nat} :
    x.CourseCand o c 0 i ↔ ∃ e, L[i]? = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false := by
  constructor
  · rintro ⟨e, h1, h2 | h2, h3, h4, _⟩
    · exact ⟨e, (H.event i).symm.trans h1, h2, h3, h4⟩
    · exact nomatch h2.1.symm.trans (H.at h1).2
  · rintro ⟨e, h1, h2, h3, h4⟩
    exact ⟨e, (H.event i).trans h1, .inl h2, h3, h4, H.start i⟩

theorem Homely.inCourse (H : Homely o x L) {c i : Nat} : x.InCourse o c 0 i ↔ x.CourseCand o c 0 i :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ he => by cases (H.at he).1⟩⟩

/-- The course of a context is its events. -/
theorem Homely.course (H : Homely o x L) {c : Nat} {es : List Axiomatic.Ev} :
    x.CourseIn o c 0 es ↔ es = Port.thread c L := by
  have key : ∀ is : List Nat, is.map (fun i => (x.event i).map Ev.untimed) = is.map (fun i => (L[i]?).map Ev.untimed) :=
    fun is => List.map_congr_left fun i _ => by rw [H.event]
  constructor
  · rintro ⟨is, h1, h2, h3⟩
    have e : is = Port.seenAt c L := Port.increasing_unique h1 (Port.seenAt_sorted c L) fun i =>
      (h2 i).trans (H.inCourse.trans (H.cand.trans Port.mem_seenAt.symm))
    subst e
    rw [key, Port.seenAt_events] at h3
    exact (List.map_injective_iff.mpr (Option.some_injective _) h3).symm
  · rintro rfl
    exact ⟨_, Port.seenAt_sorted c L, fun i => Port.mem_seenAt.trans (H.cand.symm.trans H.inCourse.symm),
      (key _).trans (Port.seenAt_events c L)⟩

/-- What a context is told: its inputs at their places. -/
def toldOf (c : Ctx) (L : List Axiomatic.Ev) : List (Option Axiomatic.Ev) :=
  (Port.thread c L).map fun e => if fed e then some e else none

theorem fed_untimed (e : Axiomatic.Ev) : fed e.untimed = fed e := by cases e <;> rfl

theorem Homely.view (H : Homely o x L) {c : Nat} {vs : List (Option Axiomatic.Ev)} (h : x.InputViewIn o c 0 vs) :
    vs = toldOf c L := by
  classical
  obtain ⟨is, h1, h2, rfl⟩ := h
  have e : is = Port.seenAt c L := Port.increasing_unique h1 (Port.seenAt_sorted c L) fun i =>
    (h2 i).trans ⟨fun h => Port.mem_seenAt.mpr (H.cand.mp h.1), fun h =>
      have h := H.cand.mpr (Port.mem_seenAt.mp h)
      ⟨h, .inl (H.inCourse.mpr h)⟩⟩
  subst e
  have h3 : (Port.seenAt c L).map (fun i => (((L[i]?).map Ev.untimed).bind fun e => if fed e then some e else none)) =
      toldOf c L := by
    have := congrArg (List.map fun q : Option Axiomatic.Ev => q.bind fun e => if fed e then some e else none)
      (Port.seenAt_events c L)
    rw [List.map_map, List.map_map] at this
    exact this
  rw [← h3]
  refine List.map_congr_left fun i hi => ?_
  obtain ⟨e, he, _⟩ := Port.mem_seenAt.mp hi
  have he' := (H.event i).trans he
  rw [he, he']
  by_cases hf : fed e = true
  · rw [if_pos ((H.input he').mpr hf)]
    exact (if_pos ((fed_untimed e).trans hf)).symm
  · rw [if_neg fun h => hf ((H.input he').mp h)]
    exact (if_neg fun h => hf ((fed_untimed e).symm.trans h)).symm

end Gabbro.Core.Lang.M0a
