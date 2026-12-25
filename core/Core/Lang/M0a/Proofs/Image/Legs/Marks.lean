module

public import Core.Lang.M0a.Proofs.Image.Program

/-
  The marks and the instructions of an image: rooms, their ends, private memory and checked clauses, and neither locks,
  nor flushes, nor keys.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref
open Gabbro.Core

/-- The marks of an image. -/
def Marking (o : Option S.SOp) : Prop :=
  o = none ∨ o = some (.alloc .rax .rdi 0 0 0) ∨ o = some (.alloc .rbp .rcx 0 S.privateKind 0) ∨
    o = some (.finishRegion .rdi true) ∨ o = some (.clause .rax) ∨ o = some (.finishPrivate .rbp)

/-- The instruction locks nothing, flushes nothing and uses no key. -/
def tame : S.SInstr → Bool
  | .locked .. | .clflush .. | .mac .. | .hash .. => false
  | _ => true

/-- The instruction flushes nothing and uses no key. -/
def dry : S.SInstr → Bool
  | .clflush .. | .mac .. | .hash .. => false
  | _ => true

theorem dry_tame {i : S.SInstr} (h : tame i = true) : dry i = true := by
  cases i <;> first | rfl | cases h

/-- Every instruction of `c` is tame and has a mark of an image. -/
def Marked (c : SCode) : Prop := ∀ x ∈ c, tame x.1 = true ∧ Marking x.2

theorem marked_nil : Marked [] := fun _ h => absurd h List.not_mem_nil
theorem Marked.append {a b : SCode} (ha : Marked a) (hb : Marked b) : Marked (a ++ b) :=
  fun x hx => (List.mem_append.mp hx).elim (ha x) (hb x)
theorem Marked.cons {x : S.SInstr × Option S.SOp} {c : SCode} (h : tame x.1 = true) (hm : Marking x.2) (hc : Marked c) :
    Marked (x :: c) := fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ ⟨h, hm⟩) (hc y)

/-- Instructions without marks. -/
theorem marked_plain {is : List S.SInstr} (h : is.all tame = true) : Marked (plain is) := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact ⟨List.all_eq_true.mp h i hi, .inl rfl⟩

theorem tame_getI (d : S.GReg) (r : Nat) : tame (getI d r) = true := by
  rw [getI]
  split <;> rfl
theorem tame_putI (r : Nat) (s : S.GReg) : tame (putI r s) = true := by
  rw [putI]
  split <;> rfl
theorem tame_movRI (d : S.GReg) (n : Nat) : tame (.movRI d n) = true := rfl
theorem tame_load (d : S.GReg) (m : S.Mem) : tame (.load d m) = true := rfl
theorem tame_store (d : S.GReg) (m : S.Mem) : tame (.store m d) = true := rfl
theorem tame_alu (o : S.AluOp) (d s : S.GReg) : tame (.alu o d s) = true := rfl
theorem tame_cmp (d s : S.GReg) : tame (.cmp d s) = true := rfl
theorem tame_movRR (d s : S.GReg) : tame (.movRR d s) = true := rfl
theorem tame_jcc (c : S.Cond) (t : Nat) : tame (.jcc c t) = true := rfl
theorem tame_jmp (t : Nat) : tame (.jmp t) = true := rfl
theorem tame_syscall : tame .syscall = true := rfl
theorem tame_opI (o : ArithOp) (z : Bool) : (opI o z).all tame = true := by cases o <;> cases z <;> rfl

theorem tame_evalI : ∀ (e : KExpr) (t : Nat), (e.evalI t).all tame = true
  | .lit _, _ => rfl
  | .reg r, _ => by rw [KExpr.evalI, List.all_cons, tame_getI]; rfl
  | .bin o a b, t => by
    rw [KExpr.evalI, List.all_append, List.all_append, tame_evalI a t, tame_opI, Bool.true_and, Bool.and_true]
    cases b with
    | lit => rfl
    | reg r => exact (Bool.and_true _).trans (tame_getI _ r)
    | bin o a c =>
      show (S.SInstr.store (slotMem t) .rax :: (KExpr.bin o a c).evalI (t + 1) ++ [_, _]).all tame = true
      rw [List.all_append, List.all_cons, tame_evalI (.bin o a c) (t + 1)]
      rfl

theorem marked_prologue (n : Nat) : Marked (prologue n) := by
  refine (marked_plain rfl).append ?_
  split
  · exact marked_nil
  · exact marked_nil.cons rfl (.inr (.inr (.inl rfl)))

theorem marking_ownEnd (n : Nat) : Marking (ownEnd n).mark := by
  rw [ownEnd]
  split
  · exact .inl rfl
  · exact .inr (.inr (.inr (.inr (.inr rfl))))

variable {size : Nat → Nat} {m : Around} {tmp : Nat}

theorem marked_atom (hy : m.yard = none) (hm : Marking m.mark) (a : Atom) (l : Nat) : Marked (a.image size m l) := by
  cases a with
  | load x a i =>
    rw [load_alone hy]
    refine marked_plain ?_
    simp only [wordAt, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
      tame_getI, tame_putI, tame_movRI, tame_load, tame_store, tame_alu, tame_cmp,
      tame_movRR, tame_jcc, tame_jmp, tame_syscall,
      Bool.and_true]
  | store a i v =>
    rw [store_alone hy]
    refine marked_plain ?_
    simp only [wordAt, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
      tame_getI, tame_putI, tame_movRI, tame_load, tame_store, tame_alu, tame_cmp,
      tame_movRR, tame_jcc, tame_jmp, tame_syscall,
      Bool.and_true]
  | send | take | present | payload =>
    refine marked_plain ?_
    simp only [wordAt, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
      tame_getI, tame_putI, tame_movRI, tame_load, tame_store, tame_alu, tame_cmp,
      tame_movRR, tame_jcc, tame_jmp, tame_syscall,
      Bool.and_true]
  | allocS a s w =>
    refine Marked.append (marked_plain ?_) (.cons rfl (.inr (.inl rfl)) (marked_plain ?_)) <;>
      simp only [List.all_cons, List.all_nil, tame_getI, tame_putI,
      tame_movRI, tame_load, tame_store, tame_alu, tame_cmp,
      tame_movRR, tame_jcc, tame_jmp, tame_syscall,
      Bool.and_true]
  | free a =>
    rw [free_alone hy]
    refine Marked.append (marked_plain ?_) (.cons rfl (.inr (.inr (.inr (.inl rfl)))) (marked_plain rfl))
    simp only [List.all_cons, List.all_nil, tame_getI, tame_movRI, tame_alu, tame_cmp, tame_jcc, Bool.and_true]
  | ask => exact marked_nil
  | more x on =>
    show Marked (m.more x l)
    rw [more_alone hy]
    exact marked_nil
  | assert r => exact .cons (tame_getI _ r) (.inl rfl) (.cons rfl (.inr (.inr (.inr (.inr (.inl rfl))))) marked_nil)
  | stop =>
    show Marked (m.stop l)
    rw [stop_alone hy]
    exact Marked.append (marked_plain rfl) (.cons rfl hm (marked_plain rfl))

theorem marked_test (r t : Nat) : Marked (testI r t) := by
  refine marked_plain ?_
  simp only [List.all_cons, List.all_nil, tame_getI, tame_movRI, tame_alu, tame_cmp, tame_jcc, Bool.and_true]

theorem marked_image (hy : m.yard = none) (hm : Marking m.mark) : ∀ (k : KCode) (l : Nat), Marked (k.image size m tmp l)
  | .done, _ => marked_nil
  | .set r e k, l => by
    refine Marked.append (marked_plain ?_) (marked_image hy hm k _)
    rw [List.all_append, tame_evalI, List.all_cons, tame_putI]
    rfl
  | .atom a k, l => (marked_atom hy hm a l).append (marked_image hy hm k _)
  | .cond r t k, l => ((marked_test _ _).append (marked_image hy hm t _)).append (marked_image hy hm k _)
  | .alt r t e k, l => ((((marked_test _ _).append (marked_image hy hm t _)).append (marked_plain rfl)).append
      (marked_image hy hm e _)).append (marked_image hy hm k _)
  | .loop r b k, l => (((marked_test _ _).append (marked_image hy hm b _)).append (marked_plain rfl)).append
      (marked_image hy hm k _)

theorem marked_full (k : KCode) : Marked k.fullImage :=
  (marked_prologue _).append (marked_image rfl (marking_ownEnd _) k _)

end Gabbro.Core.Lang.M0a
