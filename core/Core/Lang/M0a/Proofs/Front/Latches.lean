module

public import Core.Lang.M0a.Proofs.Decls.Ends

/-
  The locks of a program with their numbers, and what is left of them in a program without a lock.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {p : Prog} {b : Body} {x : LockDecl × Nat}

theorem numbered_fst : ∀ (n : Nat) (l : List LockDecl), (numbered n l).map Prod.fst = l
  | _, [] => rfl
  | n, x :: l => congrArg (x :: ·) (numbered_fst (n + 1) l)

theorem numbered_mem : ∀ {n : Nat} {l : List LockDecl}, x ∈ numbered n l → n ≤ x.2 ∧ x.2 < n + l.length
  | _, [], h => by cases h
  | n, y :: l, h => by
    rw [List.length_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨Nat.le_refl n, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
    · have := numbered_mem h
      omega

theorem numbered_order : ∀ (n : Nat) (l : List LockDecl), (numbered n l).Pairwise fun a b => a.2 < b.2
  | _, [] => .nil
  | n, _ :: l => .cons (fun _ h => (numbered_mem h).1) (numbered_order (n + 1) l)

/-- The number of a lock is its place in the text, from 1. -/
theorem Prog.latch_bounds (h : x ∈ p.latches) : 1 ≤ x.2 ∧ x.2 ≤ p.locks.length := by
  have := numbered_mem h
  omega

theorem Prog.held_sub (p : Prog) (b : Body) : p.heldBy b ⊆ p.latches := fun _ h => (List.mem_filter.mp h).1

theorem Prog.latches_nodup (p : Prog) : (p.latches.map Prod.snd).Nodup :=
  List.pairwise_map.mpr ((numbered_order 1 p.locks).imp Nat.ne_of_lt)

theorem Prog.gifts_nodup (p : Prog) (b : Body) : (p.giftsOf b).Nodup :=
  p.latches_nodup.sublist (List.filter_sublist.map _)

theorem Prog.gifts_sub (p : Prog) (b : Body) : p.giftsOf b ⊆ p.latches.map Prod.snd :=
  List.map_subset _ (p.held_sub b)

theorem Prog.lock_bounds {l : Nat} (h : l ∈ p.latches.map Prod.snd) : 1 ≤ l ∧ l ≤ p.locks.length := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact Prog.latch_bounds hx

theorem Prog.places_fst (p : Prog) : p.places.map Prod.fst = p.latches.map Prod.snd := by
  rw [Prog.places, List.map_map]
  rfl

theorem Prog.places_length (p : Prog) : p.places.length = p.locks.length := by
  rw [Prog.places, List.length_map, ← congrArg List.length (numbered_fst 1 p.locks), List.length_map]
  rfl

theorem Prog.places_pos (p : Prog) : 0 ∉ p.places.map Prod.fst := fun h => by
  rw [p.places_fst] at h
  exact Nat.lt_irrefl 0 (Prog.lock_bounds h).1

section none

variable (h : p.locks = [])

include h

theorem Prog.latches_none : p.latches = [] := by rw [Prog.latches, h]; rfl

theorem Prog.held_none (b : Body) : p.heldBy b = [] := by rw [Prog.heldBy, p.latches_none h]; rfl

theorem Prog.gifts_none (b : Body) : p.giftsOf b = [] := by rw [Prog.giftsOf, p.held_none h]; rfl

theorem Prog.places_none : p.places = [] := by rw [Prog.places, p.latches_none h]; rfl

theorem Prog.base_none : p.base = 0 := by rw [Prog.base, h]; rfl

theorem Prog.giftsTo_none (c : Nat) : p.giftsTo c = [] := by
  rw [Prog.giftsTo]
  split
  · rfl
  · cases p.crew[c - p.firstStarted]? with
    | none => rfl
    | some b => exact p.gifts_none h b

theorem Prog.number_bare : p.number.Bare :=
  ⟨p.giftsTo_none h, by rw [Prog.number, p.latches_none h]; rfl, rfl, by rw [Prog.number, p.latches_none h]; rfl⟩

theorem Prog.crewNumber_none (b : Body) : p.crewNumber b = p.number := by
  rw [Prog.crewNumber, Prog.number, p.gifts_none h, p.latches_none h, funext (p.giftsTo_none h)]
  rfl

end none

theorem Body.sealed_nil (b : Body) : b.sealed [] = b := rfl

theorem Prog.main_none (h : p.locks = []) : p.main = .under p.statics p.body := by
  rw [Prog.main, p.latches_none h]
  rfl

theorem Prog.crew_none (h : p.locks = []) : p.crew = p.body.started.map fun x =>
    .under p.statics (((p.workers.find? fun w => w.name == x.2).map Worker.body).getD .done) :=
  List.map_congr_left fun _ _ => congrArg (Body.under _) (congrArg (fun l => Body.sealed l _) (p.held_none h _))

end Gabbro.Core.Lang.M0a
