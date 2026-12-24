module

public import Core.Lang.M0a.Proofs.A.Links
public import Core.Lang.M0a.Proofs.Crew.Starts

/-
  The contexts of an accepted program among each other: context 0 starts each of the others at one place that no loop
  repeats, the others start none; and every line keeps the order of the points and of the starts.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {p : Prog} {c : Ctx} {R S : Regs} {tr : List Exchange} {e : End} {a : Atom}

/-- The points a context relies on from its start on: context `0` none, each other those of all static variables. -/
def Prog.needsOf (p : Prog) (c : Ctx) : List Nat := if c = 0 then [] else (List.range p.statics.length).map (· + 1)

/-- The first lines of a context start no context, send nothing and ask nothing. -/
theorem Prog.Lead.quiet {o : Outcome} (h : p.Lead c tr o) : startsOf tr = [] ∧ sentTo tr = [] ∧ asksOf tr = [] := by
  refine ⟨?_, ?_, ?_⟩ <;> refine List.filterMap_eq_nil_iff.mpr fun x hx => ?_ <;>
    rcases h.mem x hx with h | h <;> cases x <;> first | rfl | exact h.elim

section program

variable (hp : p.Ok)

include hp

/-- The number of a handle is the context its place starts. -/
theorem Prog.Ok.handles : (p.body.started.map Prod.fst).map p.number =
    (List.range p.crew.length).map (p.firstStarted + ·) := by
  obtain ⟨_, h2, h3⟩ := List.nodup_append.mp hp.ordered.names
  refine List.ext_getElem (by rw [List.length_map, List.length_map, List.length_map, List.length_range, Prog.crew,
    List.length_map]) fun i hi _ => ?_
  rw [List.length_map] at hi
  have hx := List.getElem_mem hi
  have h4 := List.findIdx_lt_length_of_exists (p := (· == (p.body.started.map Prod.fst)[i]))
    ⟨_, hx, beq_self_eq_true _⟩
  have h5 := (List.Nodup.getElem_inj h2 (hi := h4) (hj := hi)).mp (eq_of_beq (List.findIdx_getElem (w := h4)))
  rw [List.getElem_map p.number, List.getElem_map (p.firstStarted + ·), List.getElem_range]
  show p.numberOf _ = _
  rw [Prog.numberOf, if_neg fun h => h3 _ (List.mem_append_left _ (List.contains_iff_mem.mp h)) _ hx rfl]
  cases hf : p.latches.find? fun l => l.1.name == (p.body.started.map Prod.fst)[i] with
  | none => rw [h5]
  | some l =>
    have h6 : l.1.name = (p.body.started.map Prod.fst)[i] :=
      beq_iff_eq.mp (List.find?_some (p := fun l : LockDecl × Nat => l.1.name == (p.body.started.map Prod.fst)[i]) hf)
    exact absurd h6 (h3 _ (List.mem_append_right _ (List.mem_map_of_mem
      (Prog.latch_decl (List.mem_of_find?_eq_some hf)))) _ hx)

/-- Context `0` starts the others, each at most once, and the others start none. -/
theorem Prog.Ok.startsAt (hc : c ∈ p.contexts) {o : Outcome} (h : Run (p.numberAt c) [] (p.bodyOf c) tr o) :
    (startsOf tr).Sublist (if c = 0 then (List.range p.crew.length).map (p.firstStarted + ·) else []) := by
  have h1 := starts_of_run h (hp.placedOnce hc).2
  rw [show ((p.bodyOf c).started.map Prod.fst).map (p.numberAt c) = ((p.bodyOf c).started.map Prod.fst).map p.number
    from
    congrArg (fun f => List.map f _) (p.numberAt_of c)] at h1
  rcases p.mem_contexts.mp hc with rfl | ⟨i, b, hb, rfl⟩
  · rw [p.bodyOf_zero, p.main_started, hp.handles] at h1
    rwa [if_pos rfl]
  · rw [p.bodyOf_started hb, hp.ordered.leaves b (List.mem_of_getElem? hb)] at h1
    rwa [if_neg (p.started_ne i)]

theorem Prog.Ok.startsLines (hc : c ∈ p.contexts) (hR : R.New (p.giftsTo c)) (h : Lines R (p.codeOf c) tr e) :
    (startsOf tr).Sublist (if c = 0 then (List.range p.crew.length).map (p.firstStarted + ·) else []) := by
  obtain ⟨t, t', o, rfl, h1, h2⟩ := hp.parts hc hR h
  rw [startsOf_append, h1.quiet.1]
  rcases h2 with rfl | ⟨_, o, h2, _⟩
  · exact List.nil_sublist _
  · exact hp.startsAt hc h2

/-- The number a start gives is that of another context of the program. -/
theorem Prog.Ok.spawned {d : Ctx} (hc : c ∈ p.contexts) (hR : R.New (p.giftsTo c)) (h : Lines R (p.codeOf c) tr e)
    (hd : d ∈ startsOf tr) : c = 0 ∧ d ≠ 0 ∧ d ∈ p.contexts := by
  have h1 := (hp.startsLines hc hR h).subset hd
  split at h1
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
    exact ⟨by assumption, p.started_ne i, List.mem_cons_of_mem _ h1⟩
  · cases h1

omit hp in
theorem Prog.point_static {i : Nat} {s : Static} (h : p.statics[i]? = some s) :
    0 < p.point s.name ∧ p.point s.name ≤ 1 + i := by
  refine ⟨Nat.succ_pos _, ?_⟩
  rw [Prog.point, Nat.add_comm]
  refine Nat.add_le_add_left (Nat.le_of_not_lt fun hi => ?_) 1
  have h2 := List.not_of_lt_findIdx hi
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem_map, beq_self_eq_true] at h2
  cases h2

omit hp in
theorem mem_points {i n : Nat} (h0 : 0 < i) (h : i ≤ n) : i ∈ (List.range n).map (· + 1) :=
  List.mem_map.mpr ⟨i - 1, List.mem_range.mpr (by omega), by omega⟩

/-- The first lines of a context keep the order; when they are through, all points are marked, or the context relies on
    them. -/
theorem Prog.Ok.lead_due {o : Outcome} (h : p.Lead c tr o) : Due p.needsOf (p.needsOf c) [] tr ∧
    (o = .fin [] → (List.range p.statics.length).map (· + 1) ⊆ marksOf tr ++ p.needsOf c) := by
  rw [Prog.Lead] at h
  split at h
  · have h1 : Due p.needsOf (p.needsOf c) [] p.opening :=
      due_opening (xs := []) nofun (fun i s h => p.point_static h) (fun i h h' => by omega) hp.ordered.statics
    rcases h with ⟨rfl, u, h⟩ | ⟨t, rfl, h⟩
    · rw [← h] at h1
      exact ⟨h1.left, nofun⟩
    · refine ⟨h1.app (due_ends h.ofEnd), fun _ i hi => List.mem_append_left _ ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      rw [marksOf, List.filterMap_append]
      exact List.mem_append_left _ (marks_opening (Nat.le_add_left _ _) (by have := List.mem_range.mp hj; omega))
  · rename_i hn
    have h1 : Due p.needsOf (p.needsOf c) [] (gateOf (p.numberAt c).locks ++ p.preface c) := by
      refine (due_ends (gateOf_end _)).app ?_
      rw [Prog.preface, if_neg hn, Prog.needsOf, if_neg hn]
      exact due_requires fun _ hi => List.mem_append_right _ hi
    rcases h with ⟨rfl, u, h⟩ | ⟨rfl, rfl⟩
    · rw [← h] at h1
      exact ⟨h1.left, nofun⟩
    · refine ⟨h1, fun _ i hi => List.mem_append_right _ ?_⟩
      rw [Prog.needsOf, if_neg hn]
      exact hi

/-- Every line keeps the order of the points and of the starts. -/
theorem Prog.Ok.due (hc : c ∈ p.contexts) (hR : R.New (p.giftsTo c)) (h : Lines R (p.codeOf c) tr e) :
    Due p.needsOf (p.needsOf c) [] tr := by
  have sub : ∀ {c}, p.needsOf c ⊆ (List.range p.statics.length).map (· + 1) := by
    intro c
    rw [Prog.needsOf]
    split
    · exact List.nil_subset _
    · exact fun _ => id
  obtain ⟨t, t', o, rfl, h1, h2⟩ := hp.parts hc hR h
  obtain ⟨h3, h4⟩ := hp.lead_due h1
  rcases h2 with rfl | ⟨h5, o, h2, _⟩
  · rwa [List.append_nil]
  · exact h3.app (due_of_run (fun _ _ hx => h4 h5 (sub hx)) h2 (S := startsOf t ++ []) nofun).1

theorem Prog.Ok.dueAt (hc : c ∈ p.contexts) (hR : R.New (p.giftsTo c))
    {x : Exchange} (h : Lines R (p.codeOf c) (tr ++ [x]) e) :
    x.Due p.needsOf (marksOf tr ++ p.needsOf c) (startsOf tr ++ []) := (hp.due hc hR h).at

/-- What a context sends and asks: declared links, and every question once. -/
theorem Prog.Ok.usesLines (hc : c ∈ p.contexts) (hR : R.New (p.giftsTo c)) (h : Lines R (p.codeOf c) tr e) :
    (∀ n ∈ sentTo tr, n ∈ p.linkNumbers) ∧ (∀ q ∈ asksOf tr, q ∈ p.questionNumbers) ∧ (asksOf tr).Nodup := by
  obtain ⟨t, t', o, rfl, h1, h2⟩ := hp.parts hc hR h
  obtain ⟨_, h3, h4⟩ := h1.quiet
  rw [sentTo_append, asksOf_append, h3, h4]
  rcases h2 with rfl | ⟨_, o, h2, _⟩
  · exact ⟨nofun, nofun, .nil⟩
  · obtain ⟨h1, h2, h3⟩ := hp.links_of hc h2
    exact ⟨h1, fun q hq => (h2 q hq).1, h3⟩

theorem Prog.Ok.usesEntry (hR : R.New) (h : Lines R p.code tr e) :
    (∀ n ∈ sentTo tr, n ∈ p.linkNumbers) ∧ (∀ q ∈ asksOf tr, q ∈ p.questionNumbers) ∧ (asksOf tr).Nodup :=
  hp.usesLines p.zero_context (p.giftsTo_zero.symm ▸ hR) (by rwa [p.codeOf_zero])

end program

end Gabbro.Core.Lang.M0a
