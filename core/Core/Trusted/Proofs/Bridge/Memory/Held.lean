module

public import Core.Trusted.Proofs.Bridge.Memory.Cells

/-
  How a step of `Ref` changes the handles a context holds: an allocation adds one for its new cell, a
  grant to oneself moves one within the context, a protect changes rights, a revoke removes one. So every
  handle a context holds after a step has the address of a handle it held before, or of a cell it just
  allocated.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem mem_upd_list {f : Ctx → List Cap} {a x : Ctx} {l : List Cap} {cap : Cap} (h : cap ∈ upd f a l x) :
    (x = a ∧ cap ∈ l) ∨ (x ≠ a ∧ cap ∈ f x) := by
  unfold upd at h
  split at h
  · next hx => exact Or.inl ⟨hx, h⟩
  · next hx => exact Or.inr ⟨hx, h⟩

/-- A handle held after a step has the address of one held before, or of the cell the step allocated. -/
theorem held_back {s : State} {r : Step} {x : Ctx} {cap : Cap} (h : cap ∈ (Step.apply s r).held x)
    (hgr : ∀ c d cp a, r = .grant c d cp a → c = d ∧ cp ∈ s.held c) :
    (∃ cap0 ∈ s.held x, cap0.loc = cap.loc ∧ cap0.gen = cap.gen) ∨
      (∃ c base size label kind purpose dur, r = .alloc c base size label kind purpose dur ∧ x = c ∧
        cap.loc = base ∧ cap.gen = (s.cells base).elim 0 fun cell => cell.gen + 1) := by
  cases r with
  | alloc c base size label kind purpose dur =>
      have h' : cap ∈ upd s.held c (⟨base, (s.cells base).elim 0 (fun cell => cell.gen + 1), true, 0⟩ :: s.held c) x := h
      rcases mem_upd_list h' with ⟨rfl, hm⟩ | ⟨_, hm⟩
      · rcases List.mem_cons.mp hm with he | hm'
        · subst he
          exact Or.inr ⟨x, base, size, label, kind, purpose, dur, rfl, rfl, rfl, rfl⟩
        · exact Or.inl ⟨cap, hm', rfl, rfl⟩
      · exact Or.inl ⟨cap, hm, rfl, rfl⟩
  | grant c d cp a =>
      obtain ⟨hcd, hcp⟩ := hgr c d cp a rfl
      subst hcd
      have h' : cap ∈ upd (upd s.held c ((s.held c).filter fun y => decide (y ≠ cp))) c (cp :: s.held c) x := h
      rcases mem_upd_list h' with ⟨rfl, hm⟩ | ⟨hx, hm⟩
      · rcases List.mem_cons.mp hm with he | hm'
        · subst he
          exact Or.inl ⟨cap, hcp, rfl, rfl⟩
        · exact Or.inl ⟨cap, hm', rfl, rfl⟩
      · rcases mem_upd_list hm with ⟨hx', _⟩ | ⟨_, hm'⟩
        · exact absurd hx' hx
        · exact Or.inl ⟨cap, hm', rfl, rfl⟩
  | protect c via rights =>
      have h' : cap ∈ upd s.held c ((s.held c).map fun cp =>
          if cp.loc = via.loc ∧ cp.gen = via.gen then { cp with rights := rights } else cp) x := h
      rcases mem_upd_list h' with ⟨rfl, hm⟩ | ⟨_, hm⟩
      · obtain ⟨cap0, hm0, hf⟩ := List.mem_map.mp hm
        refine Or.inl ⟨cap0, hm0, ?_⟩
        split at hf
        · subst hf
          exact ⟨rfl, rfl⟩
        · subst hf
          exact ⟨rfl, rfl⟩
      · exact Or.inl ⟨cap, hm, rfl, rfl⟩
  | revoke c via =>
      have h' : cap ∈ upd s.held c ((s.held c).filter fun y => decide (y ≠ via)) x := h
      rcases mem_upd_list h' with ⟨rfl, hm⟩ | ⟨_, hm⟩
      · exact Or.inl ⟨cap, (List.mem_filter.mp hm).1, rfl, rfl⟩
      · exact Or.inl ⟨cap, hm, rfl, rfl⟩
  | _ => exact Or.inl ⟨cap, h, rfl, rfl⟩

end Gabbro.Core.Bridge
