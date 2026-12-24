module

public import Core.Lang.M0a.Raise
public import Core.Lang.M0a.Proofs.Text.Digits
import Core.Trusted.Proofs.Decl.RoundTrip

/-
  The instruction lines of the thin forms as text: the words of a line name its statement, the statement is read back as
  the line, and it elaborates to the instruction of the line. This holds of every line, whether its form is on or not.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

theorem operandOk_reg (r : Nat) : OperandOk (opReg r) := natWord_regName r

theorem optPrintable_reg (r : Nat) : OptPrintable (some (opReg r)) :=
  ⟨operandOk_reg r, fun h => by
    have h' : 'r' = 'n' := (List.cons.inj h).1
    simp only [Char.reduceEq] at h'⟩

theorem optPrintable_none : OptPrintable none := trivial

/-- The words of an instruction line name its statement. -/
theorem parseLineWords_extra (x : Extra) : parseLineWords x.words = some x.stmt := by
  refine parse_printStmt ?_
  cases x <;> simp only [Extra.stmt, StmtPrintable, operandOk_reg, optPrintable_reg, optPrintable_none, and_true] <;>
  repeat' (first | exact trivial | apply And.intro | (intro _ h; cases h))

theorem regOfOperand_reg (r : Nat) : regOfOperand (opReg r) = some r := natWord_decimal r

theorem readOrder_order (o : MemOrder) : readOrder o.order = some o := by cases o <;> rfl

/-- The statement of an instruction line is read back as the line. -/
theorem readExtra_stmt (x : Extra) : readExtra x.stmt = some x := by
  cases x <;> simp only [Extra.stmt, readExtra, regOfOperand_reg, readOrder_order] <;> rfl

/-- An instruction line of a form that is on is read as itself, not as a line every program has. -/
theorem readAtom_extra (x : Extra) (h : x.on = true) : readAtom x.stmt = some (.more x h) := by
  have hm : readMore x.stmt = some (.more x h) := by
    rw [readMore, readExtra_stmt, Option.bind_eq_bind, Option.bind_some, dif_pos h]
  have hs : x.sole = true := (Bool.and_eq_true_iff.mp h).2
  rw [← hm]
  cases x with
  | allocL a s w l k p => cases l <;> cases k <;> cases p <;> first | rfl | cases hs
  | sendL z v l c => cases l with
    | zero => cases hs
    | succ l => rfl
  | sendR z v l c | sendBy z v l c g => cases l <;> rfl
  | loadO x a i o | storeO a i v o => cases o <;> rfl
  | _ => rfl

/-- An instruction line elaborates to its instruction. -/
theorem elaborateStmt_extra (names : List (List Char)) (addr : Nat → Nat) (x : Extra) :
    elaborateStmt names (x.stmt.relocate addr) = x.instr fun r => elaborateOperand names (opReg r) := by
  cases x <;> rfl

theorem alnum_numWord (n : Nat) : numWord n ≠ [] ∧ ∀ c ∈ numWord n, c.isAlphanum = true :=
  ⟨numWord_ne_nil n, fun c hc => by
    rw [Char.isAlphanum, (numWord_digitsValue n).2 c hc, Bool.or_true]⟩

theorem alnum_lit {w : List Char} (h : (!w.isEmpty && w.all Char.isAlphanum) = true) :
    w ≠ [] ∧ ∀ c ∈ w, c.isAlphanum = true := by
  rw [Bool.and_eq_true] at h
  refine ⟨?_, fun c hc => List.all_eq_true.mp h.2 c hc⟩
  rintro rfl
  exact Bool.false_ne_true h.1

theorem alnum_order (o : MemOrder) : wordOfOrder o.order ≠ [] ∧ ∀ c ∈ wordOfOrder o.order, c.isAlphanum = true := by
  cases o <;> exact alnum_lit rfl

/-- The words of an instruction line are of letters and digits. -/
theorem alnum_extra (x : Extra) : ∀ w ∈ x.words, w ≠ [] ∧ ∀ c ∈ w, c.isAlphanum = true := by
  have reg : ∀ r, printOperand (opReg r) ≠ [] ∧ ∀ c ∈ printOperand (opReg r), c.isAlphanum = true :=
    fun r => ⟨List.cons_ne_nil _ _, isAlphanum_regName r⟩
  cases x <;>
  simp only [Extra.words, Extra.stmt, printStmt, optSuffix, partSuffix, storeSuffix, deviceSuffix, execSuffix,
      printOptOperand, boolWord, rmwWords, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.cons_append, List.nil_append, List.append_nil,
    Bool.false_eq_true, ↓reduceIte] <;>
  repeat' (first | exact reg _ | exact alnum_numWord _ | exact alnum_order _ | exact alnum_lit rfl | apply And.intro)

end Gabbro.Core.Lang.M0a
