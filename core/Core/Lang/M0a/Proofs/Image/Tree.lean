module

public import Core.Lang.M0a.Proofs.Image.Closed

/-
  The image of a tree as a whole: the image of one tree after another, that it is closed, and how long it is.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core

variable {size : Nat → Nat} {m : Around} {tmp : Nat}

/-- In a program of one context the lines of the thin forms have no instruction. -/
theorem more_alone (h : m.yard = none) (x : Extra) (l : Nat) : m.more x l = [] := by
  unfold Around.more
  rw [h]

/-- In a program of one context no fence stands before its end. -/
theorem stop_alone (h : m.yard = none) (l : Nat) : m.stop l = stopI m.mark l := by
  unfold Around.stop
  rw [h]

/-- In a program of one context no register is the handle of a lock. -/
theorem cell_alone (h : m.yard = none) (a : Nat) : m.cell a = none := by
  rw [Around.cell, h]
  rfl

theorem load_alone (h : m.yard = none) (x a i l : Nat) : (Atom.load x a i).image size m l = loadI x a i :=
  congrArg (loadBy x a i) (cell_alone h a)

theorem store_alone (h : m.yard = none) (a i v l : Nat) : (Atom.store a i v).image size m l = storeI a i v :=
  congrArg (storeBy a i v) (cell_alone h a)

theorem free_alone (h : m.yard = none) (a l : Nat) : (Atom.free a).image size m l = freeI a (size a) :=
  congrArg (freeBy a (size a)) (cell_alone h a)

theorem length_alt (r : Nat) (t e k : KCode) (l : Nat) :
    let c := t.image size m tmp (l + 3)
    let d := e.image size m tmp (l + 3 + c.length + 1)
    ((KCode.alt r t e k).image size m tmp l).length =
      3 + (c.length + (1 + (d.length + (k.image size m tmp (l + 3 + c.length + 1 + d.length)).length))) := by
  simp only [KCode.image, List.length_append, show ∀ r t, (testI r t).length = 3 from fun _ _ => rfl, plain,
    List.length_map, List.length_cons, List.length_nil, Nat.add_assoc, Nat.zero_add]

theorem length_loop (r : Nat) (t k : KCode) (l : Nat) :
    let c := t.image size m tmp (l + 3)
    ((KCode.loop r t k).image size m tmp l).length =
      3 + (c.length + (1 + (k.image size m tmp (l + 3 + c.length + 1)).length)) := by
  simp only [KCode.image, List.length_append, show ∀ r t, (testI r t).length = 3 from fun _ _ => rfl, plain,
    List.length_map, List.length_cons, List.length_nil, Nat.add_assoc, Nat.zero_add]

theorem length_cond (r : Nat) (t k : KCode) (l : Nat) :
    let c := t.image size m tmp (l + 3)
    ((KCode.cond r t k).image size m tmp l).length =
      3 + (c.length + (k.image size m tmp (l + 3 + c.length)).length) := by
  simp only [KCode.image, List.length_append, show ∀ r t, (testI r t).length = 3 from fun _ _ => rfl, Nat.add_assoc]

/-- The image of a tree after another one lies behind the image of the first. -/
theorem image_app (b : KCode) : ∀ (a : KCode) (l : Nat), (a.app b).image size m tmp l =
    a.image size m tmp l ++ b.image size m tmp (l + (a.image size m tmp l).length)
  | .done, l => by simp only [KCode.app, KCode.image, List.nil_append, List.length_nil, Nat.add_zero]
  | .set _ _ k, l | .atom _ k, l => by
    simp only [KCode.app, KCode.image, image_app b k, List.append_assoc, List.length_append, Nat.add_assoc]
  | .cond _ _ k, l => by
    rw [length_cond]
    simp only [KCode.app, KCode.image, image_app b k, List.append_assoc, Nat.add_assoc]
  | .alt _ _ _ k, l => by
    rw [length_alt]
    simp only [KCode.app, KCode.image, image_app b k, List.append_assoc, Nat.add_assoc]
  | .loop _ _ k, l => by
    rw [length_loop]
    simp only [KCode.app, KCode.image, image_app b k, List.append_assoc, Nat.add_assoc]

theorem straight_wordAt {a i : Nat} (ha : InReach a) (hi : InReach i) : ∀ j ∈ wordAt a i, Straight j :=
  straight_cons (straight_getI _ ha) (straight_cons (straight_getI _ hi) (straight_cons
    (straight_movRI _ (Nat.le_of_ble_eq_true rfl)) (straight_cons (straight_alu _ _ _)
      (straight_cons (straight_alu _ _ _) straight_nil))))

theorem sits_jcc {cc : S.Cond} {t l hi : Nat} {o : Option S.SOp} (ht : t ≤ hi) (hl : l + 1 ≤ hi) :
    Sits [(.jcc cc t, o)] l hi :=
  Sits.one rfl fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ht
    · rw [List.mem_singleton.mp hq]
      exact hl

theorem sits_jmp {t l hi : Nat} {o : Option S.SOp} (ht : t ≤ hi) : Sits [(.jmp t, o)] l hi :=
  Sits.one rfl fun q hq => List.mem_singleton.mp hq ▸ ht

theorem sits_test {r t l hi : Nat} (hr : InReach r) (ht : t ≤ hi) (hl : l + 3 ≤ hi) : Sits (testI r t) l hi :=
  Sits.append (a := plain [getI .rax r, .cmp .rax .r8])
    (Sits.plain (straight_cons (straight_getI _ hr) (straight_cons (straight_cmp _ _) straight_nil))
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ 2) l) hl))
    (sits_jcc ht hl)

theorem sits_alloc {a s w l hi : Nat} (ha : InReach a) (hs : InReach s) (hw : InReach w) (hl : l + 28 ≤ hi) :
    Sits (allocI a s w l) l hi := by
  have n : ∀ {d : S.GReg} {v : Nat}, Nat.ble (v + 1) (2 ^ 64) = true → Straight (.movRI d v) :=
    fun h => straight_movRI _ (Nat.le_of_ble_eq_true h)
  have p1 : Sits (plain [getI .rdi w, .movRI .rax mapWords, .cmp .rax .rdi]) l hi :=
    Sits.plain (straight_cons (straight_getI _ hw) (straight_cons (n rfl)
      (straight_cons (straight_cmp _ _) straight_nil)))
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) l) hl)
  have p2 : Sits (plain [.movRI .rcx 8, .alu .imul .rdi .rcx, .movRI .rsi 0, .movRI .rdx 0, .movRI .rax 2, .syscall,
      .movRI .rcx offPage, .movRR .rdx .rax, .alu .and .rdx .rcx, .cmp .rdx .r8]) (l + 4) hi :=
    Sits.plain (straight_cons (n rfl) (straight_cons (straight_alu _ _ _) (straight_cons (n rfl)
      (straight_cons (n rfl) (straight_cons (n rfl) (straight_cons straight_syscall
      (straight_cons (n rfl) (straight_cons (straight_movRR _ _) (straight_cons (straight_alu _ _ _)
      (straight_cons (straight_cmp _ _) straight_nil))))))))))
      (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) l) hl)
  have p3 : Sits (plain [.movRI .rcx ownBase, .cmp .rax .rcx]) (l + 15) hi :=
    Sits.plain (straight_cons (n rfl) (straight_cons (straight_cmp _ _) straight_nil))
      (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) l) hl)
  have p4 : Sits (plain [.movRR .rcx .rax, .alu .add .rcx .rdi, .movRI .rdx (2 ^ 47), .cmp .rdx .rcx]) (l + 18) hi :=
    Sits.plain (straight_cons (straight_movRR _ _) (straight_cons (straight_alu _ _ _) (straight_cons (n rfl)
      (straight_cons (straight_cmp _ _) straight_nil))))
      (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) l) hl)
  have p5 : Sits ((.movRI .rcx 1, some (.alloc .rax .rdi 0 0 0)) :: plain [putI a .rax, putI s .rcx]) (l + 23) hi := by
    refine Sits.straight (fun x hx => ?_)
      (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) l) hl)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact n rfl
    · obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hx
      exact straight_cons (straight_putI _ ha) (straight_cons (straight_putI _ hs) straight_nil) i hi'
  have p6 : Sits (plain [putI s .r8]) (l + 27) hi := Sits.plain (straight_cons (straight_putI _ hs) straight_nil) hl
  have le : ∀ k, Nat.ble k 28 = true → l + k ≤ hi := fun k hk =>
    Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true hk) l) hl
  exact p1.append ((sits_jcc (l := l + 3) (le 27 rfl) (le 4 rfl)).append
    (p2.append ((sits_jcc (l := l + 14) (le 27 rfl) (le 15 rfl)).append
      (p3.append ((sits_jcc (l := l + 17) (le 27 rfl) (le 18 rfl)).append
        (p4.append ((sits_jcc (l := l + 22) (le 27 rfl) (le 23 rfl)).append
          (p5.append ((sits_jmp (l := l + 26) (le 28 rfl)).append p6)))))))))

end Gabbro.Core.Lang.M0a
