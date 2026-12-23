module

public import Core.Lang.M0a.Proofs.Image.Tree

/-
  The image of a tree is closed, and has at most 28 instructions for each character of its lines.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core

variable {size : Nat → Nat} {m : Option S.SOp} {tmp R D : Nat}

theorem zero_fits : (0 : Nat) < 2 ^ 64 := Nat.two_pow_pos 64

theorem straight_marked {is js : List S.SInstr} {i : S.SInstr} {o : Option S.SOp} (h1 : ∀ i ∈ is, Straight i)
    (hi : Straight i) (h2 : ∀ i ∈ js, Straight i) : ∀ x ∈ plain is ++ (i, o) :: plain js, Straight x.1 := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact h1 j hj
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hi
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact h2 j hj

/-- The end of the program goes on to its last instruction at the latest. -/
theorem sits_stop {l : Nat} : Sits (stopI m l) l (l + 5) := by
  have z : ∀ d, Straight (.movRI d 0) := fun d => straight_movRI d zero_fits
  exact Sits.append (a := plain [.movRI .rdi 0, .movRI .rsi 0, .movRI .rdx 0] ++ (.movRI .rax 4, m) :: plain [.syscall])
    (Sits.straight (straight_marked (straight_cons (z _) (straight_cons (z _) (straight_cons (z _) straight_nil)))
      (straight_movRI _ (Nat.le_of_ble_eq_true rfl)) (straight_cons straight_syscall straight_nil)) (Nat.le_refl _))
    (sits_jmp (Nat.le_refl _))

theorem sits_prologue (n : Nat) : Sits (prologue n) 0 (prologue n).length := by
  have z : ∀ d, Straight (.movRI d 0) := fun d => straight_movRI d zero_fits
  refine Sits.straight (fun x hx => ?_) (Nat.le_of_eq (Nat.zero_add _))
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    refine straight_cons (z _) (straight_cons (straight_word _ _) (straight_cons (z _) (straight_cons (z _)
      (straight_cons (z _) (straight_cons (straight_movRI _ (Nat.le_of_ble_eq_true rfl)) (straight_cons (z _) ?_))))))
      i hi
    refine straight_cons (z _) (straight_cons (z _) (straight_cons (z _) (straight_cons (z _) 
      (straight_cons (z _) ?_))))
    exact straight_cons (z _) (straight_cons (z _) (straight_cons (z _) (straight_cons (z _)
      (straight_cons (straight_cmp _ _) straight_nil))))
  · split at hx
    · cases hx
    · rw [List.mem_singleton.mp hx]
      exact z _

/-- The image of an instruction line is closed. -/
theorem sits_atom (a : Atom) {l hi : Nat} (ha : ∀ r ∈ a.writes ++ a.reads, InReach r) (hs : ∀ r, InReach (size r))
    (hl : l + (a.image size m l).length ≤ hi) : Sits (a.image size m l) l hi := by
  have z : ∀ d, Straight (.movRI d 0) := fun d => straight_movRI d zero_fits
  have n : ∀ {d : S.GReg} {v : Nat}, Nat.ble (v + 1) (2 ^ 64) = true → Straight (.movRI d v) :=
    fun h => straight_movRI _ (Nat.le_of_ble_eq_true h)
  have h0 : (0 : Nat) < 2 ^ 31 := Nat.two_pow_pos 31
  have mem : ∀ {r : Nat} {q : List Nat}, r ∈ r :: q := List.mem_cons_self
  have more : ∀ {r s : Nat} {q : List Nat}, r ∈ q → r ∈ s :: q := List.mem_cons_of_mem _
  have pl : ∀ {is : List S.SInstr}, l + (plain is).length = l + is.length := by
    intro is
    rw [plain, List.length_map]
  cases a with
  | load x a i =>
    exact Sits.plain (straight_append (straight_wordAt (ha _ (more mem)) (ha _ (more (more mem))))
      (straight_cons (straight_load _ h0) (straight_cons (straight_putI _ (ha _ mem)) straight_nil))) (pl ▸ hl)
  | store a i v =>
    exact Sits.plain (straight_append (straight_wordAt (ha _ mem) (ha _ (more mem)))
      (straight_cons (straight_getI _ (ha _ (more (more mem)))) (straight_cons (straight_store _ h0) straight_nil)))
      (pl ▸ hl)
  | allocS a s w => exact sits_alloc (ha _ mem) (ha _ (more mem)) (ha _ (more (more mem))) hl
  | free a =>
    exact Sits.straight (straight_marked (straight_cons (straight_getI _ (ha _ mem)) (straight_cons
      (straight_getI _ (hs a)) (straight_cons (n rfl) (straight_cons (straight_alu _ _ _) straight_nil)))) (z _)
      (straight_cons (n rfl) (straight_cons straight_syscall straight_nil))) hl
  | send q v c =>
    exact Sits.plain (straight_cons (straight_word _ c) (straight_cons (straight_getI _ (ha _ mem)) (straight_cons
      (straight_getI _ (ha _ (more mem))) (straight_cons (n rfl) (straight_cons straight_syscall straight_nil)))))
      (pl ▸ hl)
  | ask q => exact sits_nil
  | take x q =>
    exact Sits.plain (straight_cons (straight_getI _ (ha _ (more mem))) (straight_cons (z _) (straight_cons (n rfl)
      (straight_cons (n (by split <;> rfl)) (straight_cons straight_syscall (straight_cons (straight_putI _ (ha _ mem))
      straight_nil)))))) (pl ▸ hl)
  | present h x => exact Sits.plain (straight_cons (straight_putI _ (ha _ mem)) straight_nil) (pl ▸ hl)
  | payload x q =>
    exact Sits.plain (straight_cons (straight_getI _ (ha _ (more mem))) (straight_cons (straight_putI _ (ha _ mem))
      straight_nil)) (pl ▸ hl)
  | more x on => exact (x.off on).elim
  | assert r =>
    exact Sits.straight (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ straight_getI _ (ha _ mem)) fun hx =>
      (List.mem_singleton.mp hx) ▸ z _) hl
  | stop => exact fun i x hx => ⟨(sits_stop i x hx).1, fun t ht => Nat.le_trans ((sits_stop i x hx).2 t ht)
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ 5) l) hl)⟩

/-- The image of a tree is closed. -/
theorem sits_image (hR : R ≤ 2 ^ 28) (hD : tmp + D ≤ 2 ^ 28) (hs : ∀ r, InReach (size r)) : ∀ (k : KCode) (l hi : Nat),
    k.Inside R → (∀ x ∈ k.lines, x.depth ≤ D) → l + (k.image size m tmp l).length ≤ hi →
    Sits (k.image size m tmp l) l hi
  | .done, _, _, _, _, _ => sits_nil
  | .set r e k, l, hi, h, hd, hl => by
    have he : e.depth ≤ D := hd (.set r e) List.mem_cons_self
    simp only [KCode.image, List.length_append] at hl ⊢
    refine Sits.append (Sits.plain (straight_append (straight_evalI e tmp
      (fun x hx => Nat.lt_of_lt_of_le (h.2.1 x hx) hR) (by omega)) (straight_cons (straight_putI _
        (Nat.lt_of_lt_of_le h.1 hR)) straight_nil)) ?_) (sits_image hR hD hs k _ hi h.2.2
          (fun x hx => hd x (List.mem_cons_of_mem _ hx)) (by omega))
    rw [plain, List.length_map] at hl
    omega
  | .atom a k, l, hi, h, hd, hl => by
    simp only [KCode.image, List.length_append] at hl ⊢
    exact Sits.append (sits_atom a (fun x hx => Nat.lt_of_lt_of_le (h.1 x hx) hR) hs (by omega))
      (sits_image hR hD hs k _ hi h.2 (fun x hx => hd x (List.mem_cons_of_mem _ hx)) (by omega))
  | .cond r t k, l, hi, h, hd, hl => by
    rw [length_cond] at hl
    simp only [KCode.lines, List.cons_append, List.mem_cons, List.mem_append] at hd
    have ht := sits_image hR hD hs t (l + 3) hi h.2.1 (fun x hx => hd x (.inr (.inl hx))) (by omega)
    have hk := sits_image hR hD hs k (l + 3 + (t.image size m tmp (l + 3)).length) hi h.2.2
      (fun x hx => hd x (.inr (.inr (.inr hx)))) (by omega)
    simp only [KCode.image, List.append_assoc]
    exact Sits.append (sits_test (Nat.lt_of_lt_of_le h.1 hR) (by omega) (by omega)) (Sits.append ht hk)
  | .alt r t e k, l, hi, h, hd, hl => by
    rw [length_alt] at hl
    simp only [KCode.lines, List.cons_append, List.mem_cons, List.mem_append] at hd
    have ht := sits_image hR hD hs t (l + 3) hi h.2.1 (fun x hx => hd x (.inr (.inl hx))) (by omega)
    have he := sits_image hR hD hs e (l + 3 + (t.image size m tmp (l + 3)).length + 1) hi h.2.2.1
      (fun x hx => hd x (.inr (.inr (.inr (.inl hx))))) (by omega)
    have hk := sits_image hR hD hs k (l + 3 + (t.image size m tmp (l + 3)).length + 1 +
      (e.image size m tmp (l + 3 + (t.image size m tmp (l + 3)).length + 1)).length) hi h.2.2.2
      (fun x hx => hd x (.inr (.inr (.inr (.inr (.inr hx)))))) (by omega)
    simp only [KCode.image, List.append_assoc]
    exact Sits.append (sits_test (Nat.lt_of_lt_of_le h.1 hR) (by omega) (by omega)) (Sits.append ht
      (Sits.append (a := plain _) (sits_jmp (by omega)) (Sits.append he hk)))
  | .loop r t k, l, hi, h, hd, hl => by
    rw [length_loop] at hl
    simp only [KCode.lines, List.cons_append, List.mem_cons, List.mem_append] at hd
    have ht := sits_image hR hD hs t (l + 3) hi h.2.1 (fun x hx => hd x (.inr (.inl hx))) (by omega)
    have hk := sits_image hR hD hs k (l + 3 + (t.image size m tmp (l + 3)).length + 1) hi h.2.2
      (fun x hx => hd x (.inr (.inr (.inr hx)))) (by omega)
    simp only [KCode.image, List.append_assoc]
    exact Sits.append (sits_test (Nat.lt_of_lt_of_le h.1 hR) (by omega) (by omega)) (Sits.append ht
      (Sits.append (a := plain _) (sits_jmp (by omega)) hk))

end Gabbro.Core.Lang.M0a
