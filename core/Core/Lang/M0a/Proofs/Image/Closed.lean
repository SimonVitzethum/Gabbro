module

public import Core.Lang.M0a.Image.Shape
public import Core.Lang.M0a.Proofs.Image.Lines

/-
  The image of a tree is closed: every instruction has an encoding, and goes on inside the image or right behind it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref
open Gabbro.Core

/-- Every instruction of `c`, laid from address `l` on, has an encoding and goes on at an address up to `hi`. -/
def Sits (c : SCode) (l hi : Nat) : Prop :=
  ∀ (i : Nat) (x : S.SInstr × Option S.SOp), c[i]? = some x →
    x.1.encodable = true ∧ ∀ t ∈ x.1.succsClosed (l + i), t ≤ hi

theorem sits_nil {l hi : Nat} : Sits [] l hi := fun i x h => by rw [List.getElem?_nil] at h; cases h

theorem Sits.append {a b : SCode} {l hi : Nat} (ha : Sits a l hi) (hb : Sits b (l + a.length) hi) :
    Sits (a ++ b) l hi := by
  intro i x h
  by_cases hi' : i < a.length
  · rw [List.getElem?_append_left hi'] at h
    exact ha i x h
  · rw [List.getElem?_append_right (Nat.not_lt.mp hi')] at h
    have := hb _ x h
    rwa [Nat.add_assoc, Nat.add_sub_cancel' (Nat.not_lt.mp hi')] at this

/-- The instruction has an encoding and goes on right behind itself. -/
def Straight (i : S.SInstr) : Prop := i.encodable = true ∧ ∀ rip, i.succsClosed rip = [rip + 1]

theorem Sits.one {i : S.SInstr} {o : Option S.SOp} {l hi : Nat} (h : i.encodable = true)
    (ht : ∀ t ∈ i.succsClosed l, t ≤ hi) : Sits [(i, o)] l hi := by
  intro n x hx
  cases n with
  | zero => cases hx; exact ⟨h, ht⟩
  | succ n => rw [List.getElem?_cons_succ, List.getElem?_nil] at hx; cases hx

theorem Sits.cons {x : S.SInstr × Option S.SOp} {c : SCode} {l hi : Nat} (h : Sits [x] l hi) (hc : Sits c (l + 1) hi) :
    Sits (x :: c) l hi := Sits.append (a := [x]) h hc

theorem Sits.straight : ∀ {c : SCode} {l hi : Nat}, (∀ x ∈ c, Straight x.1) → l + c.length ≤ hi → Sits c l hi
  | [], _, _, _, _ => sits_nil
  | x :: c, l, hi, h, hl => by
    rw [List.length_cons] at hl
    have hx := h x List.mem_cons_self
    refine Sits.cons (Sits.one hx.1 fun t ht => ?_)
      (Sits.straight (fun y hy => h y (List.mem_cons_of_mem x hy)) (by omega))
    rw [hx.2, List.mem_singleton] at ht
    omega

theorem Sits.plain {is : List S.SInstr} {l hi : Nat} (h : ∀ i ∈ is, Straight i) (hl : l + is.length ≤ hi) :
    Sits (plain is) l hi := by
  refine Sits.straight (fun x hx => ?_) (by rw [M0a.plain, List.length_map]; exact hl)
  obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hx
  exact h i hi'

/-- A number of a register or a slot that a displacement can name. -/
def InReach (r : Nat) : Prop := r < 2 ^ 28

theorem straight_cons {i : S.SInstr} {is : List S.SInstr} (h : Straight i) (hs : ∀ i ∈ is, Straight i) :
    ∀ j ∈ i :: is, Straight j := fun j hj => (List.mem_cons.mp hj).elim (fun e => e ▸ h) (hs j)
theorem straight_nil : ∀ j ∈ ([] : List S.SInstr), Straight j := fun _ hj => absurd hj List.not_mem_nil
theorem straight_append {is js : List S.SInstr} (h : ∀ i ∈ is, Straight i) (hs : ∀ i ∈ js, Straight i) :
    ∀ j ∈ is ++ js, Straight j := fun j hj => (List.mem_append.mp hj).elim (h j) (hs j)

theorem straight_movRR (d s : S.GReg) : Straight (.movRR d s) := ⟨rfl, fun _ => rfl⟩
theorem straight_alu (o : S.AluOp) (d s : S.GReg) : Straight (.alu o d s) := ⟨rfl, fun _ => rfl⟩
theorem straight_cmp (d s : S.GReg) : Straight (.cmp d s) := ⟨rfl, fun _ => rfl⟩
theorem straight_div (s : S.GReg) : Straight (.div s) := ⟨rfl, fun _ => rfl⟩
theorem straight_setcc (d : S.GReg) (cc : S.Cond) : Straight (.setcc d cc) := ⟨rfl, fun _ => rfl⟩
theorem straight_syscall : Straight .syscall := ⟨rfl, fun _ => rfl⟩
theorem straight_movRI (d : S.GReg) {n : Nat} (h : n < 2 ^ 64) : Straight (.movRI d n) :=
  ⟨decide_eq_true h, fun _ => rfl⟩
theorem straight_word (d : S.GReg) (n : Nat) : Straight (.movRI d (S.word n)) :=
  straight_movRI d (Nat.mod_lt _ (Nat.two_pow_pos 64))
theorem encodable_disp {b : S.GReg} {n : Nat} (h : n < 2 ^ 31) : (S.Mem.mk b n).encodable = true :=
  decide_eq_true (.inl h)
theorem straight_load (d : S.GReg) {b : S.GReg} {n : Nat} (h : n < 2 ^ 31) : Straight (.load d ⟨b, n⟩) :=
  ⟨encodable_disp h, fun _ => rfl⟩
theorem straight_store (d : S.GReg) {b : S.GReg} {n : Nat} (h : n < 2 ^ 31) : Straight (.store ⟨b, n⟩ d) :=
  ⟨encodable_disp h, fun _ => rfl⟩
theorem inReach_slot {i : Nat} (h : InReach i) : 8 * i < 2 ^ 31 := by
  show 8 * i < 8 * 2 ^ 28
  exact (Nat.mul_lt_mul_left (Nat.succ_pos 7)).mpr h

/-- The place of a register is one of the machine's registers, or a slot whose number is not greater. -/
theorem cellOf_inReach {r : Nat} (h : InReach r) : ∀ i, cellOf r = .slot i → InReach i := by
  intro i hi
  rcases r with _ | _ | _ | _ | _ | r <;> cases hi
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ 5) h

theorem straight_getI (d : S.GReg) {r : Nat} (h : InReach r) : Straight (getI d r) := by
  rw [getI]
  split
  · exact straight_movRR _ _
  · rename_i i hi
    exact straight_load d (inReach_slot (cellOf_inReach h i hi))

theorem straight_putI (s : S.GReg) {r : Nat} (h : InReach r) : Straight (putI r s) := by
  rw [putI]
  split
  · exact straight_movRR _ _
  · rename_i i hi
    exact straight_store s (inReach_slot (cellOf_inReach h i hi))

theorem straight_opI (o : ArithOp) (z : Bool) : ∀ i ∈ opI o z, Straight i := by
  have h0 : ∀ d, Straight (.movRI d 0) := fun d => straight_movRI d (Nat.two_pow_pos 64)
  have hz : ∀ l : List S.SInstr, (∀ i ∈ l, Straight i) → ∀ i ∈ [S.SInstr.movRI .rsi 0, .cmp .rcx .r8, .setcc .rsi .e,
      .alu .or .rcx .rsi, .movRI .rdx 0, .div .rcx] ++ l, Straight i := fun l => straight_append
    (straight_cons (h0 _) (straight_cons (straight_cmp _ _) (straight_cons (straight_setcc _ _)
      (straight_cons (straight_alu _ _ _) (straight_cons (h0 _) (straight_cons (straight_div _) straight_nil))))))
  cases o with
  | add | sub | mul | land | lor => exact straight_cons (straight_alu _ _ _) straight_nil
  | div =>
    cases z with
    | false => exact straight_cons (h0 _) (straight_cons (straight_div _) straight_nil)
    | true =>
      exact hz [_, _, _] (straight_cons
        (straight_movRI _ (Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.le_of_ble_eq_true rfl)))
        (straight_cons (straight_alu _ _ _) (straight_cons (straight_alu _ _ _) straight_nil)))
  | mod =>
    cases z with
    | false =>
      exact straight_cons (h0 _) (straight_cons (straight_div _) (straight_cons (straight_movRR _ _) straight_nil))
    | true => exact hz [_, _] (straight_cons (straight_alu _ _ _) (straight_cons (straight_alu _ _ _) straight_nil))
  | eq | lt =>
    exact straight_cons (straight_cmp _ _) (straight_cons (h0 _) (straight_cons (straight_setcc _ _) straight_nil))

theorem straight_leafI (d : S.GReg) {e : KExpr} (he : ∀ r ∈ e.regs, InReach r) {i : S.SInstr} (h : e.leafI d = some i) :
    Straight i := by
  cases e with
  | lit n => cases h; exact straight_word d n
  | reg r => cases h; exact straight_getI d (he r List.mem_cons_self)
  | bin => cases h

theorem straight_evalI : ∀ (e : KExpr) (t : Nat), (∀ r ∈ e.regs, InReach r) → t + e.depth ≤ 2 ^ 28 →
    ∀ i ∈ e.evalI t, Straight i
  | .lit n, _, _, _ => straight_cons (straight_word _ n) straight_nil
  | .reg r, _, h, _ => straight_cons (straight_getI _ (h r List.mem_cons_self)) straight_nil
  | .bin o a b, t, h, ht => by
    rw [KExpr.depth] at ht
    have ha := straight_evalI a t (fun r hr => h r (List.mem_append_left _ hr)) (by omega)
    have hb := straight_evalI b (t + 1) (fun r hr => h r (List.mem_append_right _ hr)) (by omega)
    have hn : 8 * t < 2 ^ 31 := inReach_slot (by rw [InReach]; omega)
    rw [KExpr.evalI]
    refine straight_append (straight_append ha ?_) (straight_opI o _)
    split
    · rename_i i hi
      exact straight_cons (straight_leafI _ (fun r hr => h r (List.mem_append_right _ hr)) hi) straight_nil
    · exact straight_append (straight_cons (straight_store _ hn) hb)
        (straight_cons (straight_movRR _ _) (straight_cons (straight_load _ hn) straight_nil))

/-- Each instruction of the code has an encoding. -/
def Encoded (c : SCode) : Prop := ∀ x ∈ c, x.1.encodable = true

theorem Encoded.append {a b : SCode} (ha : Encoded a) (hb : Encoded b) : Encoded (a ++ b) :=
  fun x hx => (List.mem_append.mp hx).elim (ha x) (hb x)

theorem Sits.encoded {c : SCode} {hi : Nat} (h : Sits c l hi) : Encoded c := fun x hx => by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
  exact (h j x hj).1

end Gabbro.Core.Lang.M0a
