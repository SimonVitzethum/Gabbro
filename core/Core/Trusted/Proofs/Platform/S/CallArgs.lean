module

public import Core.Trusted.Proofs.Platform.S.StartTaint

/-
  A system call shows its number, every argument register and its control: the leg asks each of them for no label. A
  thread a call starts has the label of the call as its control, whatever its parent's other registers hold.
-/

@[expose] public section

namespace Gabbro.Core.S

theorem foldl_or_iff {α : Type} (f : α → Nat) (Q : Nat → Prop) (hQ : ∀ a b, Q (a ||| b) ↔ Q a ∧ Q b) :
    ∀ (es : List α) (z : Nat), Q (es.foldl (fun l e => l ||| f e) z) ↔ Q z ∧ ∀ e ∈ es, Q (f e)
  | [], _ => ⟨fun h => ⟨h, fun _ he => by cases he⟩, fun h => h.1⟩
  | a :: es, z => by
    rw [List.foldl_cons, foldl_or_iff f Q hQ es, hQ]
    refine ⟨fun h => ⟨h.1.1, fun e he => (List.mem_cons.mp he).elim (fun h' => h' ▸ h.1.2) (h.2 e)⟩, fun h =>
      ⟨⟨h.1, h.2 a List.mem_cons_self⟩, fun e he => h.2 e (List.mem_cons_of_mem a he)⟩⟩

/-- The arguments of a call have no label exactly when its number, its control and each argument register have none. -/
theorem args_zero_iff (τ : Taint) (k : Nat) : τ.args k = 0 ↔
    (τ.pc k = 0 ∧ τ.reg k .rax = 0) ∧ ∀ q ∈ [GReg.rdi, .rsi, .rdx, .r10, .r8, .r9], τ.reg k q = 0 :=
  (foldl_or_iff (τ.reg k) (· = 0) (fun _ _ => Nat.or_eq_zero_iff) _ _).trans (and_congr_left' Nat.or_eq_zero_iff)

open Classical in
/-- A thread a call starts is controlled by what the call reads: where the arguments of the call have no label, it asks
    nothing, reads no memory and the shape has no label, the child's control has none, whatever its parent left in
    other registers. -/
theorem taint_child (img : SImage) (τ : Taint) {s : SState} {k n r j : Nat} {args : List Nat} {ps : List Pending}
    (ha : τ.args k = 0) (hi : img.io.input n args = none) (hr : img.io.reads n args = none)
    (hs : τ.shape = 0) (hj : s.threads j = none) : (Taint.step img τ (s, .call k n args r ps)).pc j = 0 := by
  have h : (Taint.step img τ (s, .call k n args r ps)).pc j = 0 ||| ((((img.io.input n args).map img.decl.qlabel).getD 0
      ||| τ.args k ||| (match s.threads k, img.io.reads n args with
        | some t, some (a, len) => τ.range t k a len
        | _, _ => 0)) |||
      (if img.io.mapsKind n args ∨ (img.io.unmaps n args).isSome = true ∨ (img.io.commits n args).isSome = true ∨
        img.io.spawns n = true then τ.shape else 0)) := by
    unfold Taint.step Taint.step0 Taint.pc
    simp only [hj, Option.isNone_none, if_true]
    rfl
  rw [h, ha, hi, hr, hs]
  cases s.threads k <;> simp only [Option.map_none, Option.getD_none, ite_self, Nat.or_self]

end Gabbro.Core.S
