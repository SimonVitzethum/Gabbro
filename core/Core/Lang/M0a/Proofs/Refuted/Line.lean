module

public import Core.Lang.M0a.Proofs.Text.Core
public import Core.Staged.Decl.PrintDecl
import Core.Trusted.Proofs.Decl.PrintDeclText
import Core.Trusted.Proofs.Decl.RoundTrip

/-
  Lines of a text that writes its registers as numbers: the words of a declaration and of an instruction, and what they
  read as. Such texts are the ones the checker refuses to show that a guarantee can fail.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The operand is a number. -/
def isNumber : Operand → Bool
  | .num _ => true
  | .name _ => false

/-- The instruction writes every register as a number. -/
def Numbered (s : Stmt) : Prop := (stmtOperands s).all isNumber = true

instance (s : Stmt) : Decidable (Numbered s) := inferInstanceAs (Decidable (_ = true))

theorem Numbered.num {s : Stmt} (h : Numbered s) {o : Operand} (ho : o ∈ stmtOperands s) : ∃ n, o = .num n := by
  have := List.all_eq_true.mp h o ho
  cases o with
  | num n => exact ⟨n, rfl⟩
  | name w => cases this

theorem Alnum.num (n : Nat) : Alnum (numWord n) := alnum_numWord n

theorem Alnum.order (o : Order) : Alnum (wordOfOrder o) := by cases o <;> exact .lit rfl

theorem Alnum.arith (o : ArithOp) : Alnum (wordOfArith o) := by cases o <;> exact .lit rfl

/-- All words of the lists are of letters and digits. -/
theorem alnum_cons {w : List Char} {ws : List (List Char)} (h : Alnum w) (hs : ∀ w ∈ ws, Alnum w) :
    ∀ x ∈ w :: ws, Alnum x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx

theorem alnum_nil : ∀ x ∈ ([] : List (List Char)), Alnum x := fun _ h => absurd h List.not_mem_nil

theorem alnum_nums (ns : List Nat) : ∀ x ∈ ns.map numWord, Alnum x := by
  intro x hx
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
  exact .num n

local macro "words" : tactic =>
  `(tactic|
    repeat' first
      | exact alnum_nil
      | exact alnum_nums _
      | refine alnum_cons ?_ ?_
      | exact Alnum.num _
      | exact Alnum.order _
      | exact Alnum.arith _
      | exact Alnum.lit rfl)

/-- One of the operands of an instruction is a word of letters and digits. -/
theorem Numbered.word {s : Stmt} (h : Numbered s) {o : Operand} (ho : o ∈ stmtOperands s) :
    Alnum (printOperand o) := by
  obtain ⟨n, rfl⟩ := h.num ho
  exact .num n

theorem alnum_exec (b : Bool) : ∀ w ∈ execSuffix b, Alnum w := by cases b <;> words

theorem alnum_device (b : Bool) : ∀ w ∈ deviceSuffix b, Alnum w := by cases b <;> words

/-- The words of an instruction that writes its registers as numbers are of letters and digits. -/
theorem alnum_stmt {s : Stmt} (h : Numbered s) : ∀ w ∈ printStmt s, Alnum w := by
  have op : ∀ o ∈ stmtOperands s, Alnum (printOperand o) := fun o ho => h.word ho
  cases s
  case alloc => exact alnum_cons (.lit rfl) (alnum_cons (op _ (.head _)) (alnum_cons (op _ (.tail _ (.head _)))
    (alnum_cons (.num _) (alnum_cons (.num _) (alnum_cons (.num _) (alnum_exec _))))))
  case allocS => exact alnum_cons (.lit rfl) (alnum_cons (op _ (.head _)) (alnum_cons (op _ (.tail _ (.head _)))
    (alnum_cons (op _ (.tail _ (.tail _ (.head _))))
      (alnum_cons (.num _) (alnum_cons (.num _) (alnum_cons (.num _) (alnum_exec _)))))))
  case allocP => exact alnum_cons (.lit rfl) (alnum_cons (op _ (.head _)) (alnum_cons (op _ (.tail _ (.head _)))
    (alnum_cons (op _ (.tail _ (.tail _ (.head _))))
      (alnum_cons (.num _) (alnum_cons (.num _) (alnum_device _))))))
  case load r k off o ty w part =>
    cases part <;> simp only [printStmt, partSuffix] <;> words <;>
      exact op _ (by
        simp only [stmtOperands, Option.map, Option.toList, List.mem_append, List.mem_cons, true_or, or_true])
  case store k off v o ty w auth part =>
    cases part <;> cases auth <;> simp only [printStmt, storeSuffix, optSuffix, printOptOperand] <;> words <;>
      exact op _ (by
        simp only [stmtOperands, Option.map, Option.toList, List.mem_append, List.mem_cons, true_or, or_true])
  case rmw f r k off v o ty w part =>
    cases part <;> cases f <;>
      simp only [printStmt, partSuffix, rmwWords, List.cons_append, List.nil_append] <;> words <;>
      first
      | exact op _ (by simp only [stmtOperands, RmwOp.regs, Option.map, Option.toList, List.mem_append, List.mem_cons,
          true_or, or_true])
      | (split <;> exact .lit rfl)
  case send q p l c r auth =>
    cases auth <;> simp only [printStmt, optSuffix, boolWord] <;> words <;>
      exact op _ (by simp only [stmtOperands, Option.toList, List.mem_append, List.mem_cons, true_or, or_true])
  case grant k d auth =>
    cases auth <;> simp only [printStmt, optSuffix] <;> words <;>
      exact op _ (by simp only [stmtOperands, Option.toList, List.mem_append, List.mem_cons, true_or, or_true])
  case crypto k n p a =>
    cases n <;> cases a <;> simp only [printStmt, printOptOperand] <;> words <;>
      exact op _ (by simp only [stmtOperands, Option.toList, List.mem_append, List.mem_cons, true_or, or_true])
  all_goals
    simp only [printStmt] <;> words <;>
      exact op _ (by simp only [stmtOperands, List.mem_cons, true_or, or_true])

theorem Numbered.ok {s : Stmt} (h : Numbered s) {o : Operand} (ho : o ∈ stmtOperands s) :
    OperandOk o ∧ printOperand o ≠ "none".toList := by
  obtain ⟨n, rfl⟩ := h.num ho
  refine ⟨trivial, fun he => ?_⟩
  have h1 := (numWord_digitsValue n).2 'n' (by
    show 'n' ∈ printOperand (.num n)
    rw [he]
    exact .head _)
  cases h1

/-- An instruction that writes its registers as numbers is read back as it is. -/
theorem printable_stmt {s : Stmt} (h : Numbered s) : StmtPrintable s := by
  have op : ∀ o ∈ stmtOperands s, OperandOk o ∧ printOperand o ≠ "none".toList := fun o ho => h.ok ho
  cases s
  case load r k off o ty w part =>
    cases part <;> simp only [StmtPrintable, PartPrintable] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first
      | trivial
      | exact (op _ (by simp only [stmtOperands, Option.map, Option.toList, List.mem_append, List.mem_cons, true_or,
          or_true])).1
  case store k off v o ty w auth part =>
    cases part <;> cases auth <;> simp only [StmtPrintable, PartPrintable, OptPrintable] <;>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | trivial
      | exact op _ (by simp only [stmtOperands, Option.map, Option.toList, List.mem_append, List.mem_cons, true_or,
          or_true])
      | exact (op _ (by simp only [stmtOperands, Option.map, Option.toList, List.mem_append, List.mem_cons, true_or,
          or_true])).1
  case rmw f r k off v o ty w part =>
    refine ⟨fun e he => (op e ?_).1, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [stmtOperands, List.mem_append, he, true_or, or_true]
    all_goals
      cases part <;>
      first
      | trivial
      | exact (op _ (by simp only [stmtOperands, Option.map, Option.toList, List.mem_append, List.mem_cons, true_or,
          or_true])).1
  case send q p l c r auth =>
    cases auth <;> simp only [StmtPrintable, OptPrintable] <;> refine ⟨?_, ?_, ?_⟩ <;>
      first
      | trivial
      | exact op _ (by simp only [stmtOperands, Option.toList, List.mem_append, List.mem_cons, true_or, or_true])
      | exact (op _ (by simp only [stmtOperands, Option.toList, List.mem_append, List.mem_cons, true_or, or_true])).1
  case grant k d auth =>
    cases auth <;> simp only [StmtPrintable, OptPrintable] <;> refine ⟨?_, ?_, ?_⟩ <;>
      first
      | trivial
      | exact op _ (by simp only [stmtOperands, Option.toList, List.mem_append, List.mem_cons, true_or, or_true])
      | exact (op _ (by simp only [stmtOperands, Option.toList, List.mem_append, List.mem_cons, true_or, or_true])).1
  case crypto k n p a =>
    cases n <;> cases a <;> simp only [StmtPrintable, OptPrintable] <;> refine ⟨?_, ?_, ?_⟩ <;>
      first
      | trivial
      | exact op _ (by simp only [stmtOperands, Option.toList, List.mem_append, List.mem_cons, true_or, or_true])
      | exact (op _ (by simp only [stmtOperands, Option.toList, List.mem_append, List.mem_cons, true_or, or_true])).1
  all_goals
    simp only [StmtPrintable]
  all_goals
    repeat' apply And.intro
  all_goals
    exact (op _ (by simp only [stmtOperands, List.mem_cons, true_or, or_true])).1

/-- The line of an instruction. -/
def stmtLine (s : Stmt) : List Char := joinWords (printStmt s)

theorem classifyLine_stmt {s : Stmt} (h : Numbered s) : classifyLine (stmtLine s) = .atom s :=
  classifyLine_words (alnum_stmt h) (parse_printStmt (printable_stmt h))

/-- Elaboration needs no names where registers are numbers. -/
theorem elaborate_names {s : Stmt} (h : Numbered s) (ns ms : List (List Char)) :
    elaborateStmt ns s = elaborateStmt ms s := by
  have op : ∀ o ∈ stmtOperands s, elaborateOperand ns o = elaborateOperand ms o := fun o ho => by
    obtain ⟨n, rfl⟩ := h.num ho
    rfl
  cases s
  case load r k off o ty w part => cases part <;> simp only [stmtOperands, Option.map, Option.toList, List.append_nil,
    List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil] at op <;>
    simp only [elaborateStmt, elaborateWidth, Option.map, op]
  case store k off v o ty w auth part => cases part <;> cases auth <;> simp only [stmtOperands, Option.map,
    Option.toList, List.append_nil, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil] at op <;>
    simp only [elaborateStmt, elaborateWidth, Option.map, op]
  case rmw f r k off v o ty w part => cases part <;> cases f <;> simp only [stmtOperands, RmwOp.regs, Option.map,
    Option.toList, List.append_nil, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil] at op <;>
    simp only [elaborateStmt, elaborateWidth, RmwOp.elaborate, Option.map, op]
  case send q p l c r auth => cases auth <;> simp only [stmtOperands,
    Option.toList, List.append_nil, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil] at op <;>
    simp only [elaborateStmt, Option.map, op]
  case grant k d auth => cases auth <;> simp only [stmtOperands,
    Option.toList, List.append_nil, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil] at op <;>
    simp only [elaborateStmt, Option.map, op]
  case crypto k n p a => cases n <;> cases a <;> simp only [stmtOperands,
    Option.toList, List.append_nil, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil] at op <;>
    simp only [elaborateStmt, Option.map, op]
  case jump | fence | stop | switchDomain | lock | unlock | mark | require | flushTiming => rfl
  all_goals
    simp only [stmtOperands, List.forall_mem_cons, List.not_mem_nil] at op
    simp only [elaborateStmt, op]

/-- No name is written, so none is read wrong. -/
theorem namesRead_stmt {s : Stmt} (h : Numbered s) : namesRead (.atom s) = true := by
  show List.all (List.filterMap _ (stmtOperands s) ++ []) _ = true
  rw [List.filterMap_eq_nil_iff.mpr fun o ho => ?_]
  · rfl
  · obtain ⟨n, rfl⟩ := h.num ho
    rfl

/-- The line of an instruction is no line of the header, and does not look like one. -/
theorem headerLine_stmt {s : Stmt} (h : Numbered s) :
    headerLine (stmtLine s) = false ∧ declareLine (stmtLine s) = false := by
  have hw := wordsOf_words (alnum_stmt h)
  cases s
  case rmw f r k off v o ty w part =>
    cases f
    case cas e weak => cases weak <;> exact ⟨headerLine_false hw rfl, by rw [declareLine, stmtLine, hw]; rfl⟩
    all_goals exact ⟨headerLine_false hw rfl, by rw [declareLine, stmtLine, hw]; rfl⟩
  all_goals exact ⟨headerLine_false hw rfl, by rw [declareLine, stmtLine, hw]; rfl⟩

end Gabbro.Core.Lang.M0a
