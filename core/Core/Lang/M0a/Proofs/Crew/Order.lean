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

theorem started_under (b : Body) : ∀ l : List Static, (Body.under l b).started = b.started
  | [] => rfl
  | _ :: l => started_under b l

theorem Prog.startsOf_preface (p : Prog) (c : Ctx) : startsOf (p.preface c) = [] :=
  List.filterMap_eq_nil_iff.mpr fun x h => by
    have := p.preface_order c x h
    cases x <;> first | rfl | exact this.elim

section program

variable (hp : p.Ok)

include hp

/-- What the header says of the thin forms: static variables name earlier ones, no two handles and links have one name,
    and only the entry starts contexts. -/
theorem Prog.Ok.ordered : staticsOrdered [] p.statics = true ∧
    (p.links.map Link.name ++ p.body.started.map Prod.fst).Nodup ∧ ∀ b ∈ p.crew, b.started = [] := by
  obtain ⟨_, _, h⟩ := bind_ok hp.checked.1
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, h1, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, h2, h⟩ := bind_ok h
  exact ⟨need_ok h1, decide_eq_true_eq.mp (need_ok h2), fun b hb =>
    List.isEmpty_iff.mp (List.all_eq_true.mp (need_ok h) b hb)⟩

/-- The number of a handle is the context its place starts. -/
theorem Prog.Ok.handles : (p.body.started.map Prod.fst).map p.number =
    (List.range p.crew.length).map (p.firstStarted + ·) := by
  obtain ⟨_, h1, _⟩ := hp.ordered
  obtain ⟨_, h2, h3⟩ := List.nodup_append.mp h1
  refine List.ext_getElem (by rw [List.length_map, List.length_map, List.length_map, List.length_range, Prog.crew,
    List.length_map]) fun i hi _ => ?_
  rw [List.length_map] at hi
  have hx := List.getElem_mem hi
  have h4 := List.findIdx_lt_length_of_exists (p := (· == (p.body.started.map Prod.fst)[i]))
    ⟨_, hx, beq_self_eq_true _⟩
  have h5 := (List.Nodup.getElem_inj h2 (hi := h4) (hj := hi)).mp (eq_of_beq (List.findIdx_getElem (w := h4)))
  rw [List.getElem_map p.number, List.getElem_map (p.firstStarted + ·), List.getElem_range, Prog.number,
    if_neg fun h => h3 _ (List.contains_iff_mem.mp h) _ hx rfl, h5]

/-- Context `0` starts the others, each at most once, and the others start none. -/
theorem Prog.Ok.startsAt (hc : c ∈ p.contexts) {o : Outcome} (h : Run p.number [] (p.bodyOf c) tr o) :
    (startsOf tr).Sublist (if c = 0 then (List.range p.crew.length).map (p.firstStarted + ·) else []) := by
  have h1 := starts_of_run h (hp.placedOnce hc).2
  rcases p.mem_contexts.mp hc with rfl | ⟨i, b, hb, rfl⟩
  · rw [p.bodyOf_zero, Prog.main, started_under, hp.handles] at h1
    rwa [if_pos rfl]
  · rw [p.bodyOf_started hb, hp.ordered.2.2 b (List.mem_of_getElem? hb)] at h1
    rwa [if_neg (p.started_ne i)]

theorem Prog.Ok.startsLines (hc : c ∈ p.contexts) (hR : R.New) (h : Lines R (p.codeOf c) tr e) :
    (startsOf tr).Sublist (if c = 0 then (List.range p.crew.length).map (p.firstStarted + ·) else []) := by
  rcases hp.bodyRuns hc hR h with ⟨⟨t, h⟩, _⟩ | ⟨t, o, rfl, h, _⟩
  · have := p.startsOf_preface c
    rw [← h, startsOf_append, List.append_eq_nil_iff] at this
    rw [this.1]
    exact List.nil_sublist _
  · rw [startsOf_append, p.startsOf_preface]
    exact hp.startsAt hc h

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

/-- Every line keeps the order of the points and of the starts. -/
theorem Prog.Ok.due (hc : c ∈ p.contexts) (hR : R.New) (h : Lines R (p.codeOf c) tr e) :
    Due p.needsOf (p.needsOf c) [] tr := by
  have sub : ∀ {c}, p.needsOf c ⊆ (List.range p.statics.length).map (· + 1) := by
    intro c
    rw [Prog.needsOf]
    split
    · exact List.nil_subset _
    · exact fun _ => id
  have h1 : Due p.needsOf (p.needsOf c) [] (p.preface c) := by
    rw [Prog.preface]
    split
    · exact due_opening (xs := []) nofun (fun i s h => p.point_static h) (fun i h h' => by omega) hp.ordered.1
    · rename_i hn
      rw [Prog.needsOf, if_neg hn]
      exact due_requires fun _ => id
  have h2 : (List.range p.statics.length).map (· + 1) ⊆ marksOf (p.preface c) ++ p.needsOf c := by
    intro i hi
    by_cases h0 : c = 0
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      rw [Prog.preface, if_pos h0]
      exact List.mem_append_left _ (marks_opening (Nat.le_add_left _ _) (by have := List.mem_range.mp hj; omega))
    · rw [Prog.needsOf, if_neg h0]
      exact List.mem_append_right _ hi
  rcases hp.bodyRuns hc hR h with ⟨⟨t, h⟩, _⟩ | ⟨t, o, rfl, h, _⟩
  · rw [← h] at h1
    exact h1.left
  · refine h1.app ((due_of_run (fun _ _ hx => h2 (sub hx)) h (S := startsOf (p.preface c) ++ []) nofun).1)

theorem Prog.Ok.dueAt (hc : c ∈ p.contexts) (hR : R.New) {x : Exchange} (h : Lines R (p.codeOf c) (tr ++ [x]) e) :
    x.Due p.needsOf (marksOf tr ++ p.needsOf c) (startsOf tr ++ []) := (hp.due hc hR h).at

/-- What a context sends and asks: declared links, and every question once. -/
theorem Prog.Ok.usesLines (hc : c ∈ p.contexts) (hR : R.New) (h : Lines R (p.codeOf c) tr e) :
    (∀ n ∈ sentTo tr, n ∈ p.linkNumbers) ∧ (∀ q ∈ asksOf tr, q ∈ p.questionNumbers) ∧ (asksOf tr).Nodup := by
  rcases hp.bodyRuns hc hR h with ⟨⟨t, h⟩, _⟩ | ⟨t, o, rfl, h, _⟩
  · have h1 := p.sentTo_preface c
    have h2 := p.asksOf_preface c
    rw [← h, sentTo_append, List.append_eq_nil_iff] at h1
    rw [← h, asksOf_append, List.append_eq_nil_iff] at h2
    rw [h1.1, h2.1]
    exact ⟨nofun, nofun, .nil⟩
  · obtain ⟨h1, h2, h3⟩ := hp.links_of hc h
    rw [sentTo_append, asksOf_append, p.sentTo_preface, p.asksOf_preface]
    exact ⟨h1, fun q hq => (h2 q hq).1, h3⟩

theorem Prog.Ok.usesEntry (hR : R.New) (h : Lines R p.code tr e) :
    (∀ n ∈ sentTo tr, n ∈ p.linkNumbers) ∧ (∀ q ∈ asksOf tr, q ∈ p.questionNumbers) ∧ (asksOf tr).Nodup :=
  hp.usesLines p.zero_context hR (by rwa [p.codeOf_zero])

end program

end Gabbro.Core.Lang.M0a
