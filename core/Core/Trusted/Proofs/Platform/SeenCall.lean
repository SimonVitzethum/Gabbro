module

public import Core.Trusted.Proofs.Platform.Play
public import Core.Trusted.Proofs.Platform.S.Looks

/-!
  What a history of S adds to its trace and to its outputs step by step, and that an observer at any level sees a system
  call exactly where a thread makes it.
-/

@[expose] public section

namespace Gabbro.Core.S

theorem traceOf_snoc (os : Os) (h : List SChoice) (c : SChoice) :
    traceOf os (h ++ [c]) = traceOf os h ++ (c.1.map fun e => (lastS os h, e)).toList := by
  simp only [traceOf, List.length_append, List.length_singleton, List.range_succ, List.filterMap_append,
    List.filterMap_cons, List.filterMap_nil]
  refine congrArg₂ (· ++ ·) (filterMap_range_congr _ fun i hi => ?_) ?_
  · rw [List.getElem?_append_left hi, List.take_append_of_le_length (Nat.le_of_lt hi)]
  · rw [List.getElem?_concat_length, List.take_left]
    obtain ⟨e, s⟩ := c
    cases e <;> rfl

/-- The output a step of a history makes. -/
def outOf (img : SImage) (s : SState) (c : SChoice) : Option ((Nat × Nat × Nat) × List Nat) :=
  match c.1 with
  | some (.call k n args _ _) => (img.io.output n args).map fun o => (o, sentBytes img s k n args)
  | _ => none

theorem outsS_snoc (img : SImage) (os : Os) (h : List SChoice) (c : SChoice) :
    outsS img os (h ++ [c]) = outsS img os h ++ (outOf img (lastS os h) c).toList := by
  rw [outsS, traceOf_snoc, List.filterMap_append]
  refine congrArg (_ ++ ·) ?_
  obtain ⟨e, s⟩ := c
  cases e with
  | none => rfl
  | some e =>
    simp only [Option.map_some, Option.toList_some, List.filterMap_cons, List.filterMap_nil, outOf]
    cases e <;> first
      | rfl
      | (simp only []; split <;> rename_i h' <;> rw [h'] <;> rfl)

variable {img : SImage} {hw : SHw} {ℓ n t : Nat} {a : List Nat} {tr : STrace}

theorem ofMicro_ne_call (t' : Nat) (x : Nat × Nat × Nat) : SObs.call n a t ≠ SObs.ofMicro t' x := by
  unfold SObs.ofMicro
  split <;> exact nofun

/-- A list of observations none of which is a call holds none. -/
local macro "none_here" h:ident : tactic => `(tactic| (
  repeat' split at $h:ident
  all_goals simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap, List.mem_filterMap,
    List.mem_singleton, List.not_mem_nil, reduceCtorEq, and_false, exists_false, or_false, false_or,
    Option.ite_none_right_eq_some, Option.some.injEq, eq_comm (b := SObs.call _ _ _),
    ofMicro_ne_call] at $h:ident))

/-- A call an observer sees is one a thread makes, or waits at in vain. -/
theorem seen_call (h : SObs.call n a t ∈ observe img hw ℓ tr) :
    ∃ s e, (s, e) ∈ tr ∧ ((∃ k args r ps, e = .call k n args r ps) ∨ (∃ k, e = .intr k) ∨ ∃ k, e = .miss k) := by
  simp only [observe, List.mem_filter, observations, List.mem_flatMap, List.mem_range] at h
  obtain ⟨⟨i, -, hm⟩, -⟩ := h
  cases htr : tr[i]? with
  | none =>
    simp only [htr, STrace.access, List.append_nil, List.not_mem_nil] at hm
  | some p =>
    obtain ⟨s, e⟩ := p
    refine ⟨s, e, List.mem_of_getElem? htr, ?_⟩
    cases e
    case call k m args r ps =>
      simp only [htr, STrace.access, List.mem_append, List.not_mem_nil, or_false, false_or] at hm
      rcases hm with ((hm | hm) | hm) | ((hm | hm) | hm) | hm
      · none_here hm
      · none_here hm
      · none_here hm
      · rcases List.mem_cons.1 hm with hm | hm
        · cases hm
          exact .inl ⟨k, args, r, ps, rfl⟩
        · none_here hm
      · none_here hm
      · none_here hm
      · none_here hm
    case intr k => exact .inr (.inl ⟨k, rfl⟩)
    case miss k => exact .inr (.inr ⟨k, rfl⟩)
    all_goals
      exfalso
      simp only [htr, STrace.access, List.mem_append, List.not_mem_nil, or_false, false_or] at hm
    case exec k rip =>
      rcases hm with (hm | hm) | hm <;> none_here hm
    all_goals none_here hm

/-- A call a thread makes is seen at every level. -/
theorem call_seen {s : SState} {k r : Nat} {args : List Nat} {ps : List Pending}
    (h : (s, SEv.call k n args r ps) ∈ tr) : ∃ a t, SObs.call n a t ∈ observe img hw ℓ tr := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
  have hlt : i < tr.length := (List.getElem?_eq_some_iff.1 hi).1
  refine ⟨?_, ?_, List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨i, List.mem_range.2 hlt, ?_⟩, ?_⟩⟩
  rotate_left 2
  · simp only [hi]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    exact List.mem_cons_self
  · cases hw.doit <;> cases hw.sampling <;> cases hw.fixedFreq <;> cases hw.valPrefetch <;> rfl

end Gabbro.Core.S
