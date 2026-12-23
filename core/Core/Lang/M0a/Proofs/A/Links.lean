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
  | .more f on _ _ _ _ _, _, _, _ => (f.off on).elim
  | .assert _ k, _, _, h => bind_then h fun _ h => bind_then h fun _ h => links_known (b := k) h

theorem Prog.link_name {x : Name} (h : x ∈ p.decls.channels ++ p.decls.questions) : x ∈ p.links.map Link.name := by
  rcases List.mem_append.mp h with h | h <;> obtain ⟨l, hl, he⟩ := List.mem_map.mp h <;>
    exact List.mem_map.mpr ⟨l, (List.mem_filter.mp hl).1, he⟩

theorem Prog.link_number {x : Name} (h : x ∈ p.links.map Link.name) : p.number x ∈ p.linkNumbers := by
  have := List.findIdx_lt_length_of_exists (p := (· == x)) ⟨x, h, beq_self_eq_true x⟩
  rw [List.length_map] at this
  exact List.mem_map.mpr ⟨_, List.mem_range.mpr this, rfl⟩

section program

variable (hp : p.Ok)

include hp

theorem Prog.Ok.names_nodup : (p.links.map Link.name).Nodup := by
  obtain ⟨_, _, h⟩ := bind_ok hp.checked.1
  obtain ⟨_, h1, _⟩ := bind_ok h
  have h1 := decide_eq_true_eq.mp (need_ok h1)
  exact (List.nodup_append.mp (List.nodup_append.mp h1).1).2.1

theorem Prog.Ok.asks_ok : p.body.asked.Nodup ∧ p.body.placesOk false = true := by
  obtain ⟨_, _, h⟩ := bind_ok hp.checked.1
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (need_ok h)
  exact ⟨decide_eq_true_eq.mp h1, h2⟩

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
  · rw [if_pos hq, Prog.number, hn]

/-- What a run of an accepted program sends and asks: declared links, and every question once. -/
theorem Prog.Ok.links_of (h : p.Runs p.number tr o) :
    (∀ c ∈ sentTo tr, c ∈ p.linkNumbers) ∧ (∀ q ∈ asksOf tr, q ∈ p.questionNumbers ∧ q ∈ p.linkNumbers) ∧
      (asksOf tr).Nodup := by
  obtain ⟨_, ways, h1, _⟩ := hp.checked
  obtain ⟨h2, h3⟩ := hp.asks_ok
  have h4 := asks_of_run h h3
  have h5 : ∀ x ∈ p.body.asked, x ∈ p.decls.questions := asked_known h1
  have h6 : ∀ x ∈ p.decls.questions, x ∈ p.links.map Link.name := fun x hx =>
    p.link_name (List.mem_append_right _ hx)
  refine ⟨fun c hc => ?_, fun q hq => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (sent_of_run h c hc)
    exact p.link_number (p.link_name (links_known h1 hx))
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (h4.subset hq)
    exact ⟨hp.question_number (h5 x hx), p.link_number (h6 x (h5 x hx))⟩
  · exact (nodup_map (fun x hx y hy => number_inj (h6 x (h5 x hx)) (h6 y (h5 y hy))) h2).sublist h4

end program

end Gabbro.Core.Lang.M0a
