module

public import Core.Ast.LowLevel.Accel.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Raytracing

open Gabbro.Core.Ast.LowLevel.Accel

/-- The kernel body language of raytracing hit programs. Every hit program
    (closest, any-hit, intersect, miss) is a compute-kernel-style function
    whose body is a list of guarded operations; the eight body forms are the
    only operations a hit program performs: `payload.write` and
    `payload.read` touch the linear payload, `trace.call` is one recursive
    bounce, `payload.release` frees the claim before the next bounce,
    `accept`, `ignore` and `terminate` are the three hit results, and
    `attr.read` reads the intersection attributes. -/
inductive RtHitBodyOp where
  | payloadWrite
  | payloadRead
  | traceCall
  | release
  | accept
  | ignore
  | terminate
  | attrRead
  deriving DecidableEq, Repr

/-- One guarded body operation: the control path to the operation and the
    operation itself. -/
structure RtGuardedOp where
  path : List BranchCondition
  op : RtHitBodyOp
  deriving DecidableEq, Repr

/-- The recursive trace calls of a body: one per `trace.call` operation. -/
def bodyTraceCalls : List RtGuardedOp → Nat
  | [] => 0
  | guarded :: rest =>
      match guarded.op with
      | .traceCall => 1 + bodyTraceCalls rest
      | _ => bodyTraceCalls rest

/-- Whether a body writes the payload: one `payload.write` suffices. -/
def bodyWritesPayload : List RtGuardedOp → Bool
  | [] => false
  | guarded :: rest =>
      match guarded.op with
      | .payloadWrite => true
      | _ => bodyWritesPayload rest

/-- Whether a body releases the payload claim before the next bounce. -/
def bodyReleasesPayload : List RtGuardedOp → Bool
  | [] => false
  | guarded :: rest =>
      match guarded.op with
      | .release => true
      | _ => bodyReleasesPayload rest

/-- Whether a body terminates the traversal. -/
def bodyTerminates : List RtGuardedOp → Bool
  | [] => false
  | guarded :: rest =>
      match guarded.op with
      | .terminate => true
      | _ => bodyTerminates rest

theorem bodyWritesPayload_iff (body : List RtGuardedOp) :
    bodyWritesPayload body = true ↔
      ∃ guarded ∈ body, guarded.op = .payloadWrite := by
  induction body with
  | nil =>
      simp only [bodyWritesPayload, List.not_mem_nil, false_iff]
      intro guarded hmem
      cases hmem
  | cons guarded rest ih =>
      cases hop : guarded.op with
      | payloadWrite =>
          simp only [bodyWritesPayload, hop, true_or]
          exact ⟨guarded, List.Mem.head _, hop⟩
      | payloadRead =>
          simp only [bodyWritesPayload, hop, false_or, ih]
          constructor
          · rintro ⟨g, hmem, hop2⟩
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · simp only [hop] at hop2
              cases hop2
            · exact ⟨g, hmem, hop2⟩
          · rintro ⟨g, hmem, hop2⟩
            exact ⟨g, List.mem_cons_of_mem _ hmem, hop2⟩
      | traceCall =>
          simp only [bodyWritesPayload, hop, false_or, ih]
          constructor
          · rintro ⟨g, hmem, hop2⟩
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · simp only [hop] at hop2
              cases hop2
            · exact ⟨g, hmem, hop2⟩
          · rintro ⟨g, hmem, hop2⟩
            exact ⟨g, List.mem_cons_of_mem _ hmem, hop2⟩
      | release =>
          simp only [bodyWritesPayload, hop, false_or, ih]
          constructor
          · rintro ⟨g, hmem, hop2⟩
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · simp only [hop] at hop2
              cases hop2
            · exact ⟨g, hmem, hop2⟩
          · rintro ⟨g, hmem, hop2⟩
            exact ⟨g, List.mem_cons_of_mem _ hmem, hop2⟩
      | accept =>
          simp only [bodyWritesPayload, hop, false_or, ih]
          constructor
          · rintro ⟨g, hmem, hop2⟩
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · simp only [hop] at hop2
              cases hop2
            · exact ⟨g, hmem, hop2⟩
          · rintro ⟨g, hmem, hop2⟩
            exact ⟨g, List.mem_cons_of_mem _ hmem, hop2⟩
      | ignore =>
          simp only [bodyWritesPayload, hop, false_or, ih]
          constructor
          · rintro ⟨g, hmem, hop2⟩
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · simp only [hop] at hop2
              cases hop2
            · exact ⟨g, hmem, hop2⟩
          · rintro ⟨g, hmem, hop2⟩
            exact ⟨g, List.mem_cons_of_mem _ hmem, hop2⟩
      | terminate =>
          simp only [bodyWritesPayload, hop, false_or, ih]
          constructor
          · rintro ⟨g, hmem, hop2⟩
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · simp only [hop] at hop2
              cases hop2
            · exact ⟨g, hmem, hop2⟩
          · rintro ⟨g, hmem, hop2⟩
            exact ⟨g, List.mem_cons_of_mem _ hmem, hop2⟩
      | attrRead =>
          simp only [bodyWritesPayload, hop, false_or, ih]
          constructor
          · rintro ⟨g, hmem, hop2⟩
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · simp only [hop] at hop2
              cases hop2
            · exact ⟨g, hmem, hop2⟩
          · rintro ⟨g, hmem, hop2⟩
            exact ⟨g, List.mem_cons_of_mem _ hmem, hop2⟩

theorem bodyReleasesPayload_iff (body : List RtGuardedOp) :
    bodyReleasesPayload body = true ↔
      ∃ guarded ∈ body, guarded.op = .release := by
  induction body with
  | nil =>
      simp only [bodyReleasesPayload, List.not_mem_nil, false_iff]
      intro guarded hmem
      cases hmem
  | cons guarded rest ih =>
      cases hop : guarded.op with
      | payloadWrite =>
          simp only [bodyReleasesPayload, hop, false_or, ih]
          constructor
          · rintro ⟨g, hmem, hop2⟩
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · simp only [hop] at hop2
              cases hop2
            · exact ⟨g, hmem, hop2⟩
          · rintro ⟨g, hmem, hop2⟩
            exact ⟨g, List.mem_cons_of_mem _ hmem, hop2⟩
      | payloadRead =>
          simp only [bodyReleasesPayload, hop, false_or, ih]
          constructor
          · rintro ⟨g, hmem, hop2⟩
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · simp only [hop] at hop2
              cases hop2
            · exact ⟨g, hmem, hop2⟩
          · rintro ⟨g, hmem, hop2⟩
            exact ⟨g, List.mem_cons_of_mem _ hmem, hop2⟩
      | traceCall =>
          simp only [bodyReleasesPayload, hop, false_or, ih]
          constructor
          · rintro ⟨g, hmem, hop2⟩
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · simp only [hop] at hop2
              cases hop2
            · exact ⟨g, hmem, hop2⟩
          · rintro ⟨g, hmem, hop2⟩
            exact ⟨g, List.mem_cons_of_mem _ hmem, hop2⟩
      | release =>
          simp only [bodyReleasesPayload, hop, true_or]
          exact ⟨guarded, List.Mem.head _, hop⟩
      | accept =>
          simp only [bodyReleasesPayload, hop, false_or, ih]
          constructor
          · rintro ⟨g, hmem, hop2⟩
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · simp only [hop] at hop2
              cases hop2
            · exact ⟨g, hmem, hop2⟩
          · rintro ⟨g, hmem, hop2⟩
            exact ⟨g, List.mem_cons_of_mem _ hmem, hop2⟩
      | ignore =>
          simp only [bodyReleasesPayload, hop, false_or, ih]
          constructor
          · rintro ⟨g, hmem, hop2⟩
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · simp only [hop] at hop2
              cases hop2
            · exact ⟨g, hmem, hop2⟩
          · rintro ⟨g, hmem, hop2⟩
            exact ⟨g, List.mem_cons_of_mem _ hmem, hop2⟩
      | terminate =>
          simp only [bodyReleasesPayload, hop, false_or, ih]
          constructor
          · rintro ⟨g, hmem, hop2⟩
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · simp only [hop] at hop2
              cases hop2
            · exact ⟨g, hmem, hop2⟩
          · rintro ⟨g, hmem, hop2⟩
            exact ⟨g, List.mem_cons_of_mem _ hmem, hop2⟩
      | attrRead =>
          simp only [bodyReleasesPayload, hop, false_or, ih]
          constructor
          · rintro ⟨g, hmem, hop2⟩
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · simp only [hop] at hop2
              cases hop2
            · exact ⟨g, hmem, hop2⟩
          · rintro ⟨g, hmem, hop2⟩
            exact ⟨g, List.mem_cons_of_mem _ hmem, hop2⟩

/-- Per-operation cost of the cost model: payload and trace operations cost
    two, reads and control operations cost one. -/
def rtHitOpCost : RtHitBodyOp → Nat
  | .payloadWrite => 2
  | .payloadRead => 1
  | .traceCall => 2
  | .release => 1
  | .accept => 1
  | .ignore => 1
  | .terminate => 1
  | .attrRead => 1

/-- Cost of a hit body derived from its operations. -/
def bodyCost : List RtGuardedOp → Nat
  | [] => 0
  | guarded :: rest => rtHitOpCost guarded.op + bodyCost rest

end Gabbro.Core.Ast.LowLevel.Raytracing
