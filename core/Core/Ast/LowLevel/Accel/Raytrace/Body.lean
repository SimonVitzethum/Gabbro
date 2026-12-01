module

public import Core.Ast.LowLevel.Accel.Raytrace.Syntax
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
def bodyWritesPayload (body : List RtGuardedOp) : Bool :=
  body.any (fun guarded => decide (guarded.op = .payloadWrite))

/-- Whether a body releases the payload claim before the next bounce. -/
def bodyReleasesPayload (body : List RtGuardedOp) : Bool :=
  body.any (fun guarded => decide (guarded.op = .release))

theorem bodyWritesPayload_iff (body : List RtGuardedOp) :
    bodyWritesPayload body = true ↔
      ∃ guarded ∈ body, guarded.op = .payloadWrite := by
  simp only [bodyWritesPayload, List.any_eq_true, decide_eq_true_eq]

theorem bodyReleasesPayload_iff (body : List RtGuardedOp) :
    bodyReleasesPayload body = true ↔
      ∃ guarded ∈ body, guarded.op = .release := by
  simp only [bodyReleasesPayload, List.any_eq_true, decide_eq_true_eq]

/-- Whether a body terminates the traversal. -/
def bodyTerminates (body : List RtGuardedOp) : Bool :=
  body.any (fun guarded => decide (guarded.op = .terminate))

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
