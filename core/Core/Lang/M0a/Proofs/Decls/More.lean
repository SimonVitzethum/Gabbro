module

public import Core.Lang.M0a.Proofs.Front.Header
public import Core.Lang.M0a.Proofs.Decls.Program

/-
  What the checker found of a statement of a thin form, one constructor for each form it accepts.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The place at the start of the block of lock `l` with the guard `z`. -/
def Place.locked (p : Place) (z : Name) (l : Nat) : Place :=
  ⟨p.facts.fresh.2, ⟨guarded z, .word true .u64, p.facts.fresh.1⟩ :: ⟨z, .cell l, .const 0⟩ :: p.vars, p.marks⟩

/-- The checker accepts a statement of a thin form at `p`, with the ends `ws`. -/
inductive MoreOk (g : Decls) (p : Place) (e k : Body) (ws : List Place) : Form → List Name → List Num → Body → Prop
  | start {j w : Name} {b : Body} : b.isDone = true → g.workers.contains w = true → e.check g p = .ok [] →
      (cellsOf p.vars).isEmpty = true →
      newName g p.vars j = .ok () → k.check g { p with vars := ⟨j, .ctx, .const 0⟩ :: p.vars } = .ok ws →
      MoreOk g p e k ws .start [j, w] [] b
  | wait {j n : Name} {t : Term} {b : Body} : b.isDone = true → e.isDone = true →
      findSlot p.vars j = some ⟨n, .ctx, t⟩ → (cellsOf p.vars).isEmpty = true →
      k.check g { p with vars := goneSlot p.vars j } = .ok ws →
      MoreOk g p e k ws .wait [j] [] b
  | lock {z x x' : Name} {l : Nat} {b : Body} {us r : List Place} {w m : Place} : e.isDone = true →
      g.locks.find? (fun l => l.1 == x) = some (x', l) → (∀ i ∈ cellsOf p.vars, i < l) → newName g p.vars z = .ok () →
      newName g p.vars (guarded z) = .ok () →
      b.check g (p.locked z l) = .ok us → us.mapM (Place.unlock p.vars.length) = .ok (w :: r) → merge w r = .ok m →
      (if k.isDone then .ok (w :: r) else k.check g m) = .ok ws → MoreOk g p e k ws .lock [z, x] [] b

theorem more_ok {g : Decls} {p : Place} {f : Form} {on : f.on = true} {xs : List Name} {es : List Num} {b e k : Body}
    {ws : List Place} (hc : (Body.more f on xs es b e k).check g p = .ok ws) : MoreOk g p e k ws f xs es b := by
  unfold Body.check at hc
  split at hc
  · obtain ⟨_, h1, h2⟩ := bind_ok hc
    obtain ⟨_, h3, h4⟩ := bind_ok h2
    obtain ⟨_, h0, h4⟩ := bind_ok h4
    obtain ⟨vs, h5, h6⟩ := bind_ok h4
    obtain ⟨_, h7, h8⟩ := bind_ok h6
    obtain ⟨_, h9, h10⟩ := bind_ok h8
    obtain ⟨h11, h12⟩ := Bool.and_eq_true_iff.mp (need_ok h1)
    rw [List.isEmpty_iff.mp h11]
    exact .start h12 (need_ok h3) (List.isEmpty_iff.mp (need_ok h7) ▸ h5) (need_ok h0) h9 h10
  · obtain ⟨_, h1, h2⟩ := bind_ok hc
    obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp (need_ok h1)
    obtain ⟨h5, h6⟩ := Bool.and_eq_true_iff.mp h3
    rw [List.isEmpty_iff.mp h5]
    split at h2
    · rename_i hf
      obtain ⟨_, h0, h2⟩ := bind_ok h2
      exact .wait h6 h4 hf (need_ok h0) h2
    · cases h2
    · cases h2
  · obtain ⟨_, h1, h2⟩ := bind_ok hc
    obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp (need_ok h1)
    rw [List.isEmpty_iff.mp h3]
    split at h2
    · cases h2
    · rename_i hf
      obtain ⟨_, h5, h2⟩ := bind_ok h2
      obtain ⟨_, h6, h2⟩ := bind_ok h2
      obtain ⟨_, h7, h2⟩ := bind_ok h2
      obtain ⟨us, h8, h2⟩ := bind_ok h2
      obtain ⟨vs, h9, h2⟩ := bind_ok h2
      split at h2
      · cases h2
      · obtain ⟨m, h10, h2⟩ := bind_ok h2
        exact .lock h4 hf (fun i hi => decide_eq_true_iff.mp (List.all_eq_true.mp (need_ok h5) i hi)) h6 h7 h8 h9 h10 h2
  · cases hc

/-- The numbers of the program are those the checker gave to the locks, and a context hands over only locks it has. -/
structure Decls.Fits (g : Decls) (num : Numbers) : Prop where
  locks : ∀ {x y l}, g.locks.find? (fun l => l.1 == x) = some (y, l) → num x = l ∧ l ∈ num.locks
  gifts : ∀ c, ∀ l ∈ num.gifts c, l ∈ num.locks
  ends : num.drops ++ num.backs ⊆ num.locks

theorem Prog.Ok.declsFit {p : Prog} (hp : p.Ok) {c : Ctx} (hc : c ∈ p.contexts) : (p.declsAt c).Fits (p.numberAt c) :=
    by
  -- the number of a name that a list of locks of the program has
  have named : ∀ {ls : List (LockDecl × Nat)}, ls ⊆ p.latches → ∀ {x y l},
      (ls.map fun l => (l.1.name, l.2)).find? (fun l => l.1 == x) = some (y, l) → p.numberOf x = l ∧
        l ∈ ls.map Prod.snd := by
    intro ls hs x y l h
    obtain ⟨z, hz, he⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    cases he
    have h1 := List.find?_some h
    exact ⟨beq_iff_eq.mp h1 ▸ hp.lock_number (hs hz), List.mem_map_of_mem hz⟩
  rcases p.mem_contexts.mp hc with rfl | ⟨i, b, hb, rfl⟩
  · rw [p.declsAt_zero, p.numberAt_zero]
    exact ⟨named (List.Subset.refl _), p.giftsTo_sub, List.append_subset.mpr ⟨List.Subset.refl _, List.nil_subset _⟩⟩
  · rw [p.declsAt_started hb, p.numberAt_started hb]
    exact ⟨named (p.held_sub b), fun _ _ h => (nomatch h), List.Subset.refl _⟩

end Gabbro.Core.Lang.M0a
