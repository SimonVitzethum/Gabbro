module

public import Core.Lang.M0a.Proofs.A.Asks

/-
  The numbers of the links an accepted program uses: a run sends on declared links, asks declared questions, and no
  question twice.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {d : Decls} {p : Prog} {tr : List Exchange} {o : Outcome}

/-- A checked block uses declared links only. -/
theorem links_known : ∀ {b : Body} {p : Place} {ps : List Place}, b.check d p = .ok ps →
    b.exchanges ⊆ d.channels ++ d.questions
  | .done, _, _, _ | .ret, _, _, _ => List.nil_subset _
  | .letNum _ _ _ _ k, _, _, h =>
    bind_then h fun _ h => bind_then h fun _ h => bind_then h fun _ h => links_known (b := k) h
  | .setNum _ _ k, _, _,
      h => bind_then h fun _ h => bind_then h fun _ h => bind_then h fun _ h => links_known (b := k) h
  | .letLoad _ _ _ _ k, _, _, h =>
    bind_then h fun _ h => bind_then h fun _ h => bind_then h fun _ h => links_known (b := k) h
  | .setLoad _ _ _ k, _, _, h =>
    bind_then h fun _ h => bind_then h fun _ h => bind_then h fun _ h => bind_then h fun _ h => links_known (b := k) h
  | .store _ _ _ k, _, _, h => bind_then h fun _ h => bind_then h fun _ h => bind_then h fun _ h =>
    bind_then h fun _ h => bind_then h fun _ h => links_known (b := k) h
  | .alloc _ _ _ r k, _, _, h => by
    rw [Body.check] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact List.append_subset.mpr ⟨links_known (b := r) h1, links_known (b := k) h⟩
  | .free _ k, _, _, h => bind_then h fun _ h => links_known (b := k) h
  | .send _ _ k, _, _, h => by
    rw [Body.check] at h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact List.cons_subset.mpr ⟨List.mem_append_left _ (List.contains_iff_mem.mp (need_ok h1)), links_known (b := k) h⟩
  | .ask _ _ _ k, _, _, h => by
    rw [Body.check] at h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact List.cons_subset.mpr ⟨List.mem_append_right _ (List.contains_iff_mem.mp (need_ok h1)), links_known (b := k) h⟩
  | .poll _ _ _ _ r k, _, _, h => by
    rw [Body.check] at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, h1, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      exact List.append_subset.mpr ⟨links_known (b := r) h1, links_known (b := k) h⟩
    · cases h
    · cases h
  | .ite _ r k, _, _, h => by
    rw [Body.check] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    refine List.append_subset.mpr ⟨links_known (b := r) h1, ?_⟩
    split at h
    · rename_i hk
      rw [isDone_eq hk]
      exact List.nil_subset _
    · exact links_known (b := k) h
  | .alt _ r e k, _, _, h => by
    rw [Body.check] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h2, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨links_known (b := r) h1, links_known (b := e) h2⟩, ?_⟩
    have done : k.isDone = true → k.exchanges ⊆ d.channels ++ d.questions := fun hk => by
      rw [isDone_eq hk]
      exact List.nil_subset _
    split at h
    · split at h
      · rename_i hk
        exact done hk
      · cases h
    · obtain ⟨_, _, h⟩ := bind_ok h
      split at h
      · rename_i hk
        exact done hk
      · exact links_known (b := k) h
  | .loop _ _ _ r k, _, _, h => by
    rw [Body.check] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact List.append_subset.mpr ⟨links_known (b := r) h1, links_known (b := k) h⟩
  | .more .., _, _, h => by
    cases more_ok h with
    | start hb _ he _ _ hk =>
      rw [Body.exchanges, isDone_eq hb]
      exact List.append_subset.mpr ⟨links_known he, links_known hk⟩
    | wait hb he _ _ hk =>
      rw [Body.exchanges, isDone_eq hb, isDone_eq he]
      exact links_known hk
    | lock he _ _ _ _ hb _ _ hk =>
      rw [Body.exchanges, isDone_eq he]
      refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨links_known hb, List.nil_subset _⟩, ?_⟩
      split at hk
      · rename_i h
        rw [isDone_eq h]
        exact List.nil_subset _
      · exact links_known hk
  | .assert _ k, _, _, h => bind_then h fun _ h => bind_then h fun _ h => links_known (b := k) h

theorem Prog.link_number {x : Name} (h : x ∈ p.links.map Link.name) : p.number x ∈ p.linkNumbers := by
  have := List.findIdx_lt_length_of_exists (p := (· == x)) ⟨x, h, beq_self_eq_true x⟩
  rw [List.length_map] at this
  rw [number_link h]
  exact List.mem_map.mpr ⟨_, List.mem_range.mpr this, rfl⟩

theorem Prog.asksOf_preface (p : Prog) (c : Ref.Ctx) : asksOf (p.preface c) = [] :=
  List.filterMap_eq_nil_iff.mpr fun x h => by
    have := p.preface_order c x h
    cases x <;> first | rfl | exact this.elim

theorem Prog.sentTo_preface (p : Prog) (c : Ref.Ctx) : sentTo (p.preface c) = [] :=
  List.filterMap_eq_nil_iff.mpr fun x h => by
    have := p.preface_order c x h
    cases x <;> first | rfl | exact this.elim

section program

variable (hp : p.Ok)

include hp

theorem Prog.Ok.names_nodup : (p.links.map Link.name).Nodup := by
  obtain ⟨_, _, h⟩ := bind_ok hp.checked.1
  obtain ⟨_, h1, _⟩ := bind_ok h
  have h1 := decide_eq_true_eq.mp (need_ok h1)
  exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp h1).1).1).1).2.1

theorem Prog.Ok.question_number {x : Name} (h : x ∈ p.decls.questions) : p.number x ∈ p.questionNumbers := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
  obtain ⟨hl, hq⟩ := List.mem_filter.mp hl
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
  have hi' : i < (p.links.map Link.name).length := by rw [List.length_map]; exact hi
  have hn : (p.links.map Link.name).findIdx (· == p.links[i].name) = i := by
    have h1 := List.findIdx_lt_length_of_exists (xs := p.links.map Link.name) (p := (· == p.links[i].name))
      ⟨_, List.mem_map.mpr ⟨_, hl, rfl⟩, beq_self_eq_true _⟩
    have h2 := eq_of_beq (List.findIdx_getElem (w := h1))
    exact (List.Nodup.getElem_inj hp.names_nodup (hi := h1) (hj := hi')).mp
      (h2.trans (List.getElem_map ..).symm)
  refine List.mem_filterMap.mpr ⟨(i + 1, p.links[i]), ?_, ?_⟩
  · refine List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨?_, List.getElem?_eq_getElem hi⟩⟩
    rw [Prog.linkNumbers, List.getElem?_map, List.getElem?_range hi]
    rfl
  · rw [if_pos hq, number_link (List.mem_map.mpr ⟨_, hl, rfl⟩), hn]

/-- What a context of an accepted program sends and asks: declared links, and every question once. -/
theorem Prog.Ok.links_of {c : Ref.Ctx} (hc : c ∈ p.contexts) (h : Run (p.numberAt c) [] (p.bodyOf c) tr o) :
    (∀ c ∈ sentTo tr, c ∈ p.linkNumbers) ∧ (∀ q ∈ asksOf tr, q ∈ p.questionNumbers ∧ q ∈ p.linkNumbers) ∧
      (asksOf tr).Nodup := by
  have ho : ∀ x, p.numberAt c x = p.number x := fun x => congrFun (p.numberAt_of c) x
  have h4 := asks_of_run h (hp.placedOnce hc).2
  rw [show (p.bodyOf c).asked.map (p.numberAt c) = (p.bodyOf c).asked.map p.number from
    List.map_congr_left fun x _ => ho x] at h4
  have h5 := hp.asked_link hc
  refine ⟨fun c hc' => ?_, fun q hq => ?_, (hp.asked_nodup hc).sublist h4⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (sent_of_run h c hc')
    obtain ⟨_, _, h1, _, rfl⟩ := hp.contextChecked hc
    rw [ho]
    exact p.link_number (p.link_name (links_known h1 hx))
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (h4.subset hq)
    exact ⟨hp.question_number (h5 x hx), p.link_number (p.link_name (List.mem_append_right _ (h5 x hx)))⟩

/-- What a run of an accepted program sends and asks: declared links, and every question once. -/
theorem Prog.Ok.said (h : p.Runs p.number tr o) :
    (∀ c ∈ sentTo tr, c ∈ p.linkNumbers) ∧ (∀ q ∈ asksOf tr, q ∈ p.questionNumbers ∧ q ∈ p.linkNumbers) ∧
      (asksOf tr).Nodup := by
  have h1 := p.sentTo_preface 0
  have h2 := p.asksOf_preface 0
  rw [Prog.preface, if_pos rfl] at h1 h2
  rcases h with ⟨_, t, h⟩ | ⟨tr', rfl, h⟩
  · rw [← h, sentTo_append, List.append_eq_nil_iff] at h1
    rw [← h, asksOf_append, List.append_eq_nil_iff] at h2
    rw [h1.1, h2.1]
    exact ⟨nofun, nofun, .nil⟩
  · rw [sentTo_append, asksOf_append, h1, h2]
    rcases h with ⟨_, h⟩ | ⟨t, t', rfl, h, h'⟩
    · rw [sentTo_ends h.ofEnd, asksOf_ends h.ofEnd]
      exact ⟨nofun, nofun, .nil⟩
    · rw [sentTo_append, asksOf_append, sentTo_ends h.ofEnd, asksOf_ends h.ofEnd]
      exact hp.links_of p.zero_context (by rw [p.bodyOf_zero, p.numberAt_zero]; exact h')

end program

end Gabbro.Core.Lang.M0a
