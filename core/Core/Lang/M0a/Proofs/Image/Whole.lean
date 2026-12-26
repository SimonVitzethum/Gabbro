module

public import Core.Lang.M0a.Proofs.Image.Tree
public import Core.Lang.M0a.Proofs.Image.Several.Text.Encodes

/-
  The image of a tree is closed, and has at most 28 instructions for each character of its lines.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core

variable {size : Nat → Nat} {m : Around} {tmp R D : Nat}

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
theorem sits_stop {o : Option S.SOp} {l : Nat} : Sits (stopI o l) l (l + 5) := by
  have z : ∀ d, Straight (.movRI d 0) := fun d => straight_movRI d zero_fits
  exact Sits.append (a := plain [.movRI .rdi 0, .movRI .rsi 0, .movRI .rdx 0] ++ (.movRI .rax 4, o) :: plain [.syscall])
    (Sits.straight (straight_marked (straight_cons (z _) (straight_cons (z _) (straight_cons (z _) straight_nil)))
      (straight_movRI _ (Nat.le_of_ble_eq_true rfl)) (straight_cons straight_syscall straight_nil)) (Nat.le_refl _))
    (sits_jmp (Nat.le_refl _))

theorem straight_prologue {i : S.SInstr} (hi : Straight i) (n : Nat) : ∀ x ∈ prologueAt i n, Straight x.1 := by
  have z : ∀ d, Straight (.movRI d 0) := fun d => straight_movRI d zero_fits
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hx
    refine straight_cons (z _) (straight_cons (straight_word _ _) (straight_cons (z _) (straight_cons (z _)
      (straight_cons hi (straight_cons (z _) (straight_cons (z _) ?_))))))
      i hi'
    refine straight_cons (z _) (straight_cons (z _) (straight_cons (z _) (straight_cons (z _) 
      (straight_cons (z _) ?_))))
    exact straight_cons (z _) (straight_cons (z _) (straight_cons (z _) (straight_cons (z _)
      (straight_cons (straight_cmp _ _) straight_nil))))
  · split at hx
    · cases hx
    · rw [List.mem_singleton.mp hx]
      exact z _

theorem sits_prologue (n : Nat) : Sits (prologue n) 0 (prologue n).length :=
  Sits.straight (straight_prologue (straight_movRI _ (Nat.le_of_ble_eq_true rfl)) n) (Nat.le_of_eq (Nat.zero_add _))

/-- What the lines know of the other contexts has an encoding where the line names it. -/
def Around.Fits (m : Around) : Atom → Prop
  | .more (.spawn _ c _) _ => ∀ y, m.yard = some y → y.entry c < 2 ^ 64 ∧ y.stack c < 2 ^ 64 ∧ y.kid c < 2 ^ 28
  | .more (.join c) _ => ∀ y, m.yard = some y → y.ctx c < 2 ^ 64 ∧ y.kid c < 2 ^ 28
  | .more (.lock l _) _ => ∀ y, m.yard = some y → 8 * y.next l < 2 ^ 64 ∧ 8 * y.turn l < 2 ^ 64
  | .more (.unlock l) _ => ∀ y, m.yard = some y → 8 * y.turn l < 2 ^ 64
  | .load _ a _ | .store a _ _ | .free a | .more (.allocL a _ _ _ _ _) _ => ∀ c, m.cell a = some c → 8 * c < 2 ^ 64
  | .more (.share a _) _ | .more (.grant a _) _ => ∀ y, m.yard = some y → 8 * y.home a < 2 ^ 64
  | _ => True

theorem Around.alone (hy : m.yard = none) (a : Atom) : m.Fits a := by
  unfold Around.Fits
  split <;> first | exact trivial | exact fun y h => nomatch hy.symm.trans h |
    exact fun c h => nomatch (show none = some c from (by rw [Around.cell, hy]; rfl : m.cell _ = none).symm.trans h)

theorem Sits.mono {c : SCode} {l h1 h2 : Nat} (h : Sits c l h1) (hl : h1 ≤ h2) : Sits c l h2 :=
  fun i x hx => ⟨(h i x hx).1, fun t ht => Nat.le_trans ((h i x hx).2 t ht) hl⟩

theorem straight_cons' {x : S.SInstr × Option S.SOp} {c : SCode} (h : Straight x.1) (hc : ∀ y ∈ c, Straight y.1) :
    ∀ y ∈ x :: c, Straight y.1 := List.forall_mem_cons.mpr ⟨h, hc⟩

theorem straight_nil' : ∀ y ∈ ([] : SCode), Straight y.1 := fun _ h => nomatch h

theorem hand_sits {y : Yard} {a c l : Nat} {keep : Bool} (hc : InReach c) (ha : 8 * y.home a < 2 ^ 64) :
    Sits (handI y a c keep) l (l + (handI y a c keep).length) :=
  Sits.straight (straight_cons' (straight_getI _ hc) (straight_cons' (straight_movRI _ ha)
    (straight_cons' (straight_movRI _ zero_fits) straight_nil'))) (Nat.le_refl _)

theorem place_sits {c s a l : Nat} (hc : 8 * c < 2 ^ 64) (hs : InReach s) : Sits (placeI c s a l) l (l + 14) := by
  refine Sits.append (a := plain [_, _, _, _, _, _, _, _, _, _]) ?_ (Sits.straight
    (straight_cons' (straight_movRI _ zero_fits) (straight_cons' (straight_store _ (Nat.two_pow_pos 31)) (straight_cons'
      (straight_movRI _ (Nat.le_of_ble_eq_true rfl)) (straight_cons' (straight_putI _ hs) straight_nil'))))
    (Nat.le_refl _))
  refine Sits.append (a := plain [_, _, _, _, _, _, _])
    (Sits.plain ?_ (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) l))
    (Sits.cons (sits_jcc (Nat.le_succ _) (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl : 8 ≤ 14) l))
      (Sits.plain (straight_cons (straight_movRI _ hc) (straight_cons
        (straight_movRI _ (Nat.le_of_ble_eq_true rfl)) straight_nil))
        (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl : 10 ≤ 14) l)))
  exact straight_cons (straight_movRI _ hc) (straight_cons (straight_movRI _ (Nat.le_of_ble_eq_true rfl))
    (straight_cons (straight_movRI _ zero_fits) (straight_cons (straight_movRI _ (Nat.le_of_ble_eq_true rfl))
      (straight_cons straight_syscall (straight_cons (straight_cmp _ _) (straight_cons
        (straight_movRI _ zero_fits) straight_nil))))))

/-- A line of the thin forms is closed. -/
theorem sits_more {x : Extra} {on : x.on = true} {l hi : Nat} (hf : m.Fits (.more x on))
    (ha : ∀ r ∈ (Atom.more x on).writes ++ (Atom.more x on).reads, InReach r)
    (hl : l + (m.more x l).length ≤ hi) : Sits (m.more x l) l hi := by
  cases hy : m.yard with
  | none =>
    rw [more_alone hy]
    exact sits_nil
  | some y =>
    have h : m.more x l = (x.image y l).getD [] := by rw [Around.more, hy]
    rw [h] at hl ⊢
    cases x with
    | spawn s c d =>
      obtain ⟨h1, h2, h3⟩ := hf y hy
      exact (spawn_sits h1 h2 h3 (ha _ List.mem_cons_self)).mono hl
    | join c => exact (join_sits (hf y hy).1 (hf y hy).2).mono hl
    | lock i r =>
      exact (lock_sits (hf y hy).1 (hf y hy).2).mono hl
    | unlock i => exact (unlock_sits (hf y hy)).mono hl
    | allocL a s w b n q =>
      cases hc : y.cell a with
      | none =>
        rw [show (Extra.allocL a s w b n q).image y l = none from congrArg (Option.map _) hc]
        exact sits_nil
      | some c =>
        have h1 : 8 * c < 2 ^ 64 := hf c (by rw [Around.cell, hy]; exact hc)
        have h2 : (Extra.allocL a s w b n q).image y l = some (placeI c s a l) := congrArg (Option.map _) hc
        rw [h2] at hl ⊢
        exact (place_sits h1 (ha s (List.mem_cons_of_mem _ List.mem_cons_self))).mono hl
    | mark | require => exact Sits.straight (straight_cons' (straight_movRI _ zero_fits) straight_nil') hl
    | share a c | grant a c =>
      exact (hand_sits (ha c (List.mem_cons_of_mem _ List.mem_cons_self)) (hf y hy)).mono hl
    | _ => exact sits_nil

/-- The image of an instruction line is closed. -/
theorem sits_atom (a : Atom) {l hi : Nat} (hf : m.Fits a) (ha : ∀ r ∈ a.writes ++ a.reads, InReach r)
    (hs : ∀ r, InReach (size r))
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
    have hl : l + (loadBy x a i (m.cell a)).length ≤ hi := hl
    show Sits (loadBy x a i (m.cell a)) l hi
    cases hc : m.cell a with
    | some c =>
      rw [hc] at hl
      exact Sits.straight (straight_cons' (straight_movRI _ (hf c hc)) (straight_cons' (straight_load _ h0)
        (straight_cons' (straight_putI _ (ha _ mem)) straight_nil'))) hl
    | none =>
    rw [hc] at hl
    exact Sits.plain (straight_append (straight_wordAt (ha _ (more mem)) (ha _ (more (more mem))))
      (straight_cons (straight_load _ h0) (straight_cons (straight_putI _ (ha _ mem)) straight_nil))) (pl ▸ hl)
  | store a i v =>
    have hl : l + (storeBy a i v (m.cell a)).length ≤ hi := hl
    show Sits (storeBy a i v (m.cell a)) l hi
    cases hc : m.cell a with
    | some c =>
      rw [hc] at hl
      exact Sits.straight (straight_cons' (straight_movRI _ (hf c hc)) (straight_cons'
        (straight_getI _ (ha _ (more (more mem)))) (straight_cons' (straight_store _ h0) straight_nil'))) hl
    | none =>
    rw [hc] at hl
    exact Sits.plain (straight_append (straight_wordAt (ha _ mem) (ha _ (more mem)))
      (straight_cons (straight_getI _ (ha _ (more (more mem)))) (straight_cons (straight_store _ h0) straight_nil)))
      (pl ▸ hl)
  | allocS a s w => exact sits_alloc (ha _ mem) (ha _ (more mem)) (ha _ (more (more mem))) hl
  | free a =>
    have hl : l + (freeBy a (size a) (m.cell a)).length ≤ hi := hl
    show Sits (freeBy a (size a) (m.cell a)) l hi
    cases hc : m.cell a with
    | some c =>
      rw [hc] at hl
      exact Sits.straight (straight_cons' (straight_movRI _ (hf c hc)) (straight_cons' (z _) straight_nil')) hl
    | none =>
    rw [hc] at hl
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
  | more x on =>
    exact sits_more hf ha hl
  | assert r =>
    exact Sits.straight (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ straight_getI _ (ha _ mem)) fun hx =>
      (List.mem_singleton.mp hx) ▸ z _) hl
  | stop =>
    have hl : l + (m.stop l).length ≤ hi := hl
    show Sits (m.stop l) l hi
    cases hy : m.yard with
    | none =>
      rw [stop_alone hy] at hl ⊢
      exact sits_stop.mono (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ 5) l) hl)
    | some y =>
      have h : m.stop l = endI m.mark l := by
        unfold Around.stop
        rw [hy]
      rw [h] at hl ⊢
      exact end_sits.mono (Nat.le_trans (Nat.le_succ _) hl)

/-- The image of a tree is closed. -/
theorem sits_image (hR : R ≤ 2 ^ 28) (hD : tmp + D ≤ 2 ^ 28) (hs : ∀ r, InReach (size r)) : ∀ (k : KCode) (l hi : Nat),
    k.Inside R → (∀ x ∈ k.lines, x.depth ≤ D) → l + (k.image size m tmp l).length ≤ hi →
    (∀ a, KLine.atom a ∈ k.lines → m.Fits a) → Sits (k.image size m tmp l) l hi
  | .done, _, _, _, _, _, _ => sits_nil
  | .set r e k, l, hi, h, hd, hl, hf => by
    have he : e.depth ≤ D := hd (.set r e) List.mem_cons_self
    simp only [KCode.image, List.length_append] at hl ⊢
    refine Sits.append (Sits.plain (straight_append (straight_evalI e tmp
      (fun x hx => Nat.lt_of_lt_of_le (h.2.1 x hx) hR) (by omega)) (straight_cons (straight_putI _
        (Nat.lt_of_lt_of_le h.1 hR)) straight_nil)) ?_) (sits_image hR hD hs k _ hi h.2.2
          (fun x hx => hd x (List.mem_cons_of_mem _ hx)) (by omega) fun a ha => hf a (List.mem_cons_of_mem _ ha))
    rw [plain, List.length_map] at hl
    omega
  | .atom a k, l, hi, h, hd, hl, hf => by
    simp only [KCode.image, List.length_append] at hl ⊢
    exact Sits.append (sits_atom a (hf a List.mem_cons_self) (fun x hx => Nat.lt_of_lt_of_le (h.1 x hx) hR) hs
        (by omega))
      (sits_image hR hD hs k _ hi h.2 (fun x hx => hd x (List.mem_cons_of_mem _ hx)) (by omega)
        fun a ha => hf a (List.mem_cons_of_mem _ ha))
  | .cond r t k, l, hi, h, hd, hl, hf => by
    rw [length_cond] at hl
    simp only [KCode.lines, List.cons_append, List.mem_cons, List.mem_append] at hd hf
    have ht := sits_image hR hD hs t (l + 3) hi h.2.1 (fun x hx => hd x (.inr (.inl hx))) (by omega)
      fun a ha => hf a (.inr (.inl ha))
    have hk := sits_image hR hD hs k (l + 3 + (t.image size m tmp (l + 3)).length) hi h.2.2
      (fun x hx => hd x (.inr (.inr (.inr hx)))) (by omega) fun a ha => hf a (.inr (.inr (.inr ha)))
    simp only [KCode.image, List.append_assoc]
    exact Sits.append (sits_test (Nat.lt_of_lt_of_le h.1 hR) (by omega) (by omega)) (Sits.append ht hk)
  | .alt r t e k, l, hi, h, hd, hl, hf => by
    rw [length_alt] at hl
    simp only [KCode.lines, List.cons_append, List.mem_cons, List.mem_append] at hd hf
    have ht := sits_image hR hD hs t (l + 3) hi h.2.1 (fun x hx => hd x (.inr (.inl hx))) (by omega)
      fun a ha => hf a (.inr (.inl ha))
    have he := sits_image hR hD hs e (l + 3 + (t.image size m tmp (l + 3)).length + 1) hi h.2.2.1
      (fun x hx => hd x (.inr (.inr (.inr (.inl hx))))) (by omega) fun a ha => hf a (.inr (.inr (.inr (.inl ha))))
    have hk := sits_image hR hD hs k (l + 3 + (t.image size m tmp (l + 3)).length + 1 +
      (e.image size m tmp (l + 3 + (t.image size m tmp (l + 3)).length + 1)).length) hi h.2.2.2
      (fun x hx => hd x (.inr (.inr (.inr (.inr (.inr hx)))))) (by omega)
      fun a ha => hf a (.inr (.inr (.inr (.inr (.inr ha)))))
    simp only [KCode.image, List.append_assoc]
    exact Sits.append (sits_test (Nat.lt_of_lt_of_le h.1 hR) (by omega) (by omega)) (Sits.append ht
      (Sits.append (a := plain _) (sits_jmp (by omega)) (Sits.append he hk)))
  | .loop r t k, l, hi, h, hd, hl, hf => by
    rw [length_loop] at hl
    simp only [KCode.lines, List.cons_append, List.mem_cons, List.mem_append] at hd hf
    have ht := sits_image hR hD hs t (l + 3) hi h.2.1 (fun x hx => hd x (.inr (.inl hx))) (by omega)
      fun a ha => hf a (.inr (.inl ha))
    have hk := sits_image hR hD hs k (l + 3 + (t.image size m tmp (l + 3)).length + 1) hi h.2.2
      (fun x hx => hd x (.inr (.inr (.inr hx)))) (by omega) fun a ha => hf a (.inr (.inr (.inr ha)))
    simp only [KCode.image, List.append_assoc]
    exact Sits.append (sits_test (Nat.lt_of_lt_of_le h.1 hR) (by omega) (by omega)) (Sits.append ht
      (Sits.append (a := plain _) (sits_jmp (by omega)) hk))

end Gabbro.Core.Lang.M0a
