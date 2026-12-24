module

public import Core.Trusted.Platform.S.Taint

/-
  What an output system call of S sends, and the labels of what it sends besides its payload and in all.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- The bytes a system call `n` with `args` of thread `k` in the state `s` sends with it: the range of memory it
    reads, as the thread reads it (its own pending stores first). -/
def sentBytes (img : SImage) (s : SState) (k n : Nat) (args : List Nat) : List Nat :=
  match s.threads k, img.io.reads n args with
  | some t, some (a, len) => (List.range len).map fun x => t.view s.mem (a + x)
  | _, _ => []

/-- The label of the arguments of a system call of thread `k` but the argument `skip` (by its position), with
    its control. -/
def Taint.argsBut (τ : Taint) (k : Nat) (skip : Option Nat) : Nat :=
  (([GReg.rdi, .rsi, .rdx, .r10, .r8, .r9].zip (List.range 6)).filter fun p => decide (some p.2 ≠ skip)).foldl
    (fun l p => l ||| τ.reg k p.1) (τ.pc k ||| τ.reg k .rax)

/-- The label of what an output system call at `i` of thread `k` sends besides its payload: its other
    arguments, its control and the range of memory it sends. A declared release passes only its payload (the
    result of a release function) down; everything else it sends keeps its label. -/
noncomputable def STrace.releaseLabel (tr : STrace) (img : SImage) (i k : Nat) : Nat :=
  match tr[i]? with
  | some (s, .call _ n args _ _) => match s.threads k with
    | some t => (tr.taint img i).argsBut k (img.io.payloadArg n) ||| (match img.io.reads n args with
      | some (a, len) => (tr.taint img i).range t k a len
      | none => 0)
    | none => 0
  | _ => 0

/-- The label of the data an output system call at `i` of thread `k` sends: its arguments, its control, and
    the range of memory the call sends, as the thread reads it. -/
noncomputable def STrace.outLabel (tr : STrace) (img : SImage) (i k : Nat) : Nat :=
  match tr[i]? with
  | some (s, .call _ n args _ _) => match s.threads k with
    | some t => (tr.taint img i).args k ||| (match img.io.reads n args with
      | some (a, len) => (tr.taint img i).range t k a len
      | none => 0)
    | none => 0
  | _ => 0

/-- A memory access of a step: by thread `who` (or, when `outside`, by the outside party `who`), of `len` bytes
    at `addr`, writing or not, atomic or not. -/
structure STouch where
  who : Nat
  outside : Bool
  addr : Nat
  len : Nat
  writes : Bool
  atomic : Bool

/-- Every memory access a step makes: an instruction's access, a buffered store of a thread reaching
    memory (atomic where the store was; also after the thread was signalled to stop), what a system call
    reads from and fills into the memory of its thread and the stores the operating system makes
    with it, and a write or a read of an outside party. S sees each of them. A compare-exchange that fails counts as a read,
    as over A and B: nobody can tell the word it puts back from the word that was there. -/
noncomputable def STrace.touches (tr : STrace) (img : SImage) (i : Nat) : List STouch :=
  match tr[i]? with
  | some (_, .call k n args _ ps) =>
      ((img.io.reads n args).toList.map fun r => ⟨k, false, r.1, r.2, false, false⟩) ++
      ((img.io.fills n args).toList.map fun r => ⟨k, false, r.1, r.2, true, false⟩) ++
      ps.map fun p => ⟨k, false, p.addr, p.bytes.length, true, false⟩
  | some (_, .drain k p) => [⟨k, false, p.addr, p.bytes.length, true, @decide
      (∃ m a, tr.DrainOf img m i ∧ tr.access img m = some a ∧ a.atomic = true) (Classical.propDecidable _)⟩]
  | some (_, .outside party a _) => [⟨party, true, a, 1, true, true⟩]
  | some (_, .outsideRead party a) => [⟨party, true, a, 1, false, true⟩]
  | _ => (tr.access img i).toList.map fun a => ⟨a.thread, false, a.addr, 8, a.writes && !tr.failed img i, a.atomic⟩

end Gabbro.Core.S
