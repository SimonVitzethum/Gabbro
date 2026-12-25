module

public import Core.Lang.M0a.Image.Threads
public import Core.Lang.M0a.Proofs.Image.Closed

/-
  Every instruction of the templates for several contexts has an encoding, and the code of a template goes on only
  inside itself or right behind it (`Sits`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core

variable {y : Yard} {a c f l m r s : Nat}

theorem small_number {n e : Nat} (h : n < 2 ^ 8) (he : 8 ≤ e) : n < 2 ^ e :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (Nat.succ_pos 1) he)

theorem straight_small (d : S.GReg) {n : Nat} (h : n < 2 ^ 8) : Straight (.movRI d n) :=
  straight_movRI d (small_number h (by decide))

theorem straight_fence : Straight .mfence := ⟨rfl, fun _ => rfl⟩

theorem straight_load_at (d b : S.GReg) : Straight (.load d ⟨b, 0⟩) :=
  ⟨encodable_disp (Nat.two_pow_pos 31), fun _ => rfl⟩

theorem straight_store_at (d b : S.GReg) : Straight (.store ⟨b, 0⟩ d) :=
  ⟨encodable_disp (Nat.two_pow_pos 31), fun _ => rfl⟩

theorem straight_xchg_at (d b : S.GReg) : Straight (.locked .xchg ⟨b, 0⟩ d) :=
  ⟨encodable_disp (Nat.two_pow_pos 31), fun _ => rfl⟩

theorem straight_cmpxchg_at (d b : S.GReg) : Straight (.locked .cmpxchg ⟨b, 0⟩ d) :=
  ⟨encodable_disp (Nat.two_pow_pos 31), fun _ => rfl⟩

theorem straight_slot_load (d : S.GReg) {i : Nat} (h : i < 2 ^ 28) : Straight (.load d (slotMem i)) :=
  ⟨encodable_disp (inReach_slot h), fun _ => rfl⟩

theorem straight_slot_store (d : S.GReg) {i : Nat} (h : i < 2 ^ 28) : Straight (.store (slotMem i) d) :=
  ⟨encodable_disp (inReach_slot h), fun _ => rfl⟩

theorem lock_sits (h1 : y.node l < 2 ^ 28) (h2 : y.before l < 2 ^ 28) (h3 : 8 * y.tail l < 2 ^ 64) :
    Sits (lockI y l r a) a (a + 10) := by
  refine Sits.append (.append (a := plain [_, _, _, _, _, _, _, _]) (b := plain [_])
    (.plain (straight_cons (straight_slot_load _ h1) (straight_cons (straight_small _ (by decide))
      (straight_cons (straight_store_at _ _) (straight_cons (straight_movRI _ h3) (straight_cons (straight_xchg_at _ _)
        (straight_cons (straight_slot_store _ h2) (straight_cons (straight_small _ (by decide))
          (straight_cons (straight_cmpxchg_at _ _) straight_nil))))))))
      (Nat.add_le_add_left (by decide : 8 ≤ 10) a))
    (.one rfl fun t ht => ?_))
    (.straight (fun x hx => ?_) (Nat.le_refl (a + 10)))
  · change t ∈ [a + 6, a + 8 + 1] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Nat.add_le_add_left (by decide : 6 ≤ 10) a
    · cases List.mem_singleton.mp ht
      exact Nat.add_le_add_left (by decide : 9 ≤ 10) a
  · cases List.mem_singleton.mp hx
    exact straight_small _ (by decide)

theorem unlock_sits (h1 : y.node l < 2 ^ 28) (h2 : y.before l < 2 ^ 28) : Sits (unlockI y l) a (a + 5) := by
  refine Sits.append (.plain (straight_cons (straight_slot_load _ h1) (straight_cons (straight_slot_load _ h2)
    (straight_cons (straight_slot_store _ h1) (straight_cons (straight_small _ (by decide)) straight_nil))))
    (Nat.add_le_add_left (by decide : 4 ≤ 5) a)) (.straight (fun x hx => ?_) (Nat.le_refl (a + 5)))
  cases List.mem_singleton.mp hx
  exact straight_xchg_at _ _

theorem spawn_sits (h1 : y.entry c < 2 ^ 64) (h0 : y.stack c < 2 ^ 64) (h2 : y.kid c < 2 ^ 28) (h3 : InReach s) :
    Sits (spawnI y s c a) a (a + 13) := by
  refine Sits.append (.append (a := plain [_, _, _, _, _, _, _, _, _, _]) (b := plain [_])
    (.plain (straight_cons (straight_movRI _ h1) (straight_cons (straight_movRI _ h0)
      (straight_cons (straight_small _ (by decide)) (straight_cons straight_fence
        (straight_cons (straight_small _ (by decide)) (straight_cons straight_syscall
          (straight_cons (straight_slot_store _ h2) (straight_cons
            (straight_movRI _ (Nat.sub_lt (Nat.two_pow_pos 64) (Nat.succ_pos 0))) (straight_cons (straight_cmp _ _)
              (straight_cons (straight_small _ (by decide)) straight_nil))))))))))
      (Nat.add_le_add_left (by decide : 10 ≤ 13) a))
    (.one rfl fun t ht => ?_))
    (.plain (straight_cons (straight_small _ (by decide)) (straight_cons (straight_putI _ h3) straight_nil))
      (Nat.le_refl (a + 13)))
  change t ∈ [a + 12, a + 10 + 1] at ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact Nat.add_le_add_left (by decide : 12 ≤ 13) a
  · cases List.mem_singleton.mp ht
    exact Nat.add_le_add_left (by decide : 11 ≤ 13) a

theorem join_sits (hx : y.ctx c < 2 ^ 64) (h : y.kid c < 2 ^ 28) : Sits (joinI y c) a (a + 6) := by
  refine Sits.append (.plain (straight_cons (straight_slot_load _ h) (straight_cons (straight_small _ (by decide))
    (straight_cons (straight_small _ (by decide)) (straight_cons (straight_movRI _ hx)
      (straight_cons (straight_small _ (by decide)) straight_nil)))))
    (Nat.add_le_add_left (by decide : 5 ≤ 6) a)) (.straight (fun x hx => ?_) (Nat.le_refl (a + 6)))
  cases List.mem_singleton.mp hx
  exact straight_syscall

/-- The last instruction of the end jumps to itself. -/
theorem end_sits {o : Option S.SOp} : Sits (endI o a) a (a + 6) := by
  refine Sits.append (a := [_, _, _, _, _, _]) (b := plain [.jmp (a + 1 + 5)])
    (.straight (fun x hx => ?_) (Nat.le_refl (a + 6))) (.one rfl fun t ht => ?_)
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact straight_fence
    iterate 4
      rcases List.mem_cons.mp hx with rfl | hx
      · exact straight_small _ (by decide)
    cases List.mem_singleton.mp hx
    exact straight_syscall
  · cases List.mem_singleton.mp ht
    exact Nat.le_refl _

theorem open_sits (h1 : 8 * y.tail l < 2 ^ 64) (h2 : 8 * f < 2 ^ 64) : Sits (openI y l f) a (a + 6) :=
  .plain (straight_cons (straight_movRI _ h1) (straight_cons (straight_movRI _ h2)
    (straight_cons (straight_store_at _ _) (straight_cons (straight_movRI _ h2)
      (straight_cons (straight_small _ (by decide)) (straight_cons (straight_store_at _ _)
        straight_nil)))))) (Nat.le_refl (a + 6))

theorem opens_encoded {f : Nat → Nat} {ls : List Nat} (h : ∀ l ∈ ls, 8 * y.tail l < 2 ^ 64 ∧ 8 * f l < 2 ^ 64) :
    Encoded (opensI y f ls) := by
  cases ls with
  | nil => exact fun x hx => absurd hx List.not_mem_nil
  | cons l ls =>
    have h1 : Encoded ((l :: ls).flatMap fun l => openI y l (f l)) := fun x hx =>
      let ⟨m, hm, h1⟩ := List.mem_flatMap.mp hx
      (open_sits (a := 0) (h m hm).1 (h m hm).2).encoded x h1
    have h2 : Encoded [(.mfence, none)] := fun x hx => List.mem_singleton.mp hx ▸ straight_fence.1
    exact h1.append h2

theorem home_sits (h1 : 8 * y.first l < 2 ^ 64) (h2 : y.node l < 2 ^ 28) : Sits (homeI y l) a (a + 3) :=
  .plain (straight_cons (straight_movRI _ h1) (straight_cons ⟨rfl, fun _ => rfl⟩
    (straight_cons (straight_slot_store _ h2) straight_nil))) (Nat.le_refl (a + 3))

theorem homes_encoded {i : S.SInstr} {ls : List Nat} (hi : Straight i)
    (h : ∀ l ∈ ls, 8 * y.first l < 2 ^ 64 ∧ y.node l < 2 ^ 28) : Encoded (homesI i y ls) := by
  cases ls with
  | nil => exact fun x hx => absurd hx List.not_mem_nil
  | cons l ls =>
    refine List.forall_mem_cons.mpr ⟨hi.1, fun x hx => ?_⟩
    obtain ⟨m, hm, h1⟩ := List.mem_flatMap.mp hx
    exact (home_sits (a := 0) (h m hm).1 (h m hm).2).encoded x h1

theorem set_sits (h : 8 * y.base < 2 ^ 64) : Sits (setI y) a (a + 2) :=
  .plain (straight_cons (straight_movRI _ h) (straight_cons (straight_small _ (by decide)) straight_nil))
    (Nat.le_refl (a + 2))

end Gabbro.Core.Lang.M0a
