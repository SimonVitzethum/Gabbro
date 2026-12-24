module

public import Core.Lang.M0a.Proofs.Decls.Program

/-
  What the checker finds of the declarations of the thin forms: the numbers of the locks are those the bodies use.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- What `Prog.itemsOk` decides of the locks and the starts. -/
structure Prog.Ordered (p : Prog) : Prop where
  statics : staticsOrdered [] p.statics = true
  values : ∀ l ∈ p.locks, l.value < wordBound
  taken : ∀ l ∈ p.locks, l.name ∈ p.main.takes ∨ ∃ b ∈ p.crew, l.name ∈ b.takes
  names : (p.links.map Link.name ++ p.locks.map LockDecl.name ++ p.body.started.map Prod.fst).Nodup
  leaves : ∀ b ∈ p.crew, b.started = []

theorem Prog.Ok.ordered {p : Prog} (hp : p.Ok) : p.Ordered := by
  obtain ⟨_, _, h⟩ := bind_ok hp.checked.1
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, h0, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, h1, h⟩ := bind_ok h
  obtain ⟨_, h2, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, h3, h⟩ := bind_ok h
  refine ⟨need_ok h0, fun l hl => decide_eq_true_iff.mp (List.all_eq_true.mp (need_ok h1) l hl), fun l hl => ?_,
    decide_eq_true_iff.mp (need_ok h3), fun b hb => List.isEmpty_iff.mp (List.all_eq_true.mp (need_ok h) b hb)⟩
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (need_ok h2) l hl) with h | h
  · exact .inl (List.contains_iff_mem.mp h)
  · obtain ⟨b, hb, h⟩ := List.any_eq_true.mp h
    exact .inr ⟨b, hb, List.contains_iff_mem.mp h⟩

theorem same_of_nodup {α β : Type} {f : α → β} : ∀ {l : List α} {a b : α}, (l.map f).Nodup → a ∈ l → b ∈ l →
    f a = f b → a = b
  | c :: l, a, b, h, ha, hb, he => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp ha with rfl | h3 <;> rcases List.mem_cons.mp hb with rfl | h4
    · rfl
    · exact absurd (show f a ∈ l.map f from he ▸ List.mem_map_of_mem (f := f) h4) h1
    · exact absurd (show f b ∈ l.map f from he ▸ List.mem_map_of_mem (f := f) h3) h1
    · exact same_of_nodup h2 h3 h4 he

variable {p : Prog} {x : LockDecl × Nat}

theorem Prog.latch_decl (h : x ∈ p.latches) : x.1 ∈ p.locks := by
  have := List.mem_map_of_mem (f := Prod.fst) h
  rwa [Prog.latches, numbered_fst] at this

/-- The number of a lock is that of its name. -/
theorem Prog.Ok.lock_number (hp : p.Ok) (h : x ∈ p.latches) : p.numberOf x.1.name = x.2 := by
  have h1 := (List.nodup_append.mp hp.ordered.names).1
  have hx : x.1.name ∈ p.locks.map LockDecl.name := List.mem_map_of_mem (Prog.latch_decl h)
  have h2 : (p.latches.map fun l => l.1.name).Nodup := by
    have := (List.nodup_append.mp h1).2.1
    rw [← numbered_fst 1 p.locks, List.map_map] at this
    exact this
  rw [Prog.numberOf, if_neg fun hl => (List.nodup_append.mp h1).2.2 _ (List.contains_iff_mem.mp hl) _ hx rfl]
  cases hf : p.latches.find? fun l => l.1.name == x.1.name with
  | none => exact absurd (beq_self_eq_true _) (List.find?_eq_none.mp hf x h)
  | some y =>
    have h3 : y.1.name = x.1.name := beq_iff_eq.mp (List.find?_some (p := fun l : LockDecl × Nat =>
      l.1.name == x.1.name) hf)
    exact congrArg Prod.snd (same_of_nodup h2 (List.mem_of_find?_eq_some hf) h h3)

/-- The number of the name of a lock some context names is one of a lock. -/
theorem Prog.held_number {b : Body} (hp : p.Ok) {y : Name} (hl : y ∈ p.locks.map LockDecl.name) (hy : y ∈ b.takes) :
    p.numberOf y ∈ p.giftsOf b := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl
  rename_i h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (show l ∈ (numbered 1 p.locks).map Prod.fst by rw [numbered_fst]; exact h)
  rw [hp.lock_number hx]
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, List.contains_iff_mem.mpr hy⟩)

theorem Prog.giftsTo_sub (p : Prog) (c : Nat) : p.giftsTo c ⊆ p.latches.map Prod.snd := by
  rw [Prog.giftsTo]
  split
  · exact List.nil_subset _
  · cases p.crew[c - p.firstStarted]? with
    | none => exact List.nil_subset _
    | some b => exact p.gifts_sub b

end Gabbro.Core.Lang.M0a
