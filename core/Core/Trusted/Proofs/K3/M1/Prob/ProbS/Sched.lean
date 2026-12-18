module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.EndsStep

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The straight-line schedule adversary on S (assignment K3-W9): it always takes thread `0`'s
  next template step (executing the instruction at its `rip`, waiting and accepting the offer
  at a blocking input call, then calling), answering a private question with a fixed word and
  every other call as the host's totality choice. It is valid under every host keeping the
  generic contract, by the invariant of the program in question.
-/

/-- The state after thread `0` executes to `t'` in state `s` (no memory instruction). -/
def execState (s : S.SState) (t' : S.Thread) : S.SState :=
  ⟨fun j => if j = 0 then some t' else s.threads j, s.mem, s.durable, s.stale, s.starts,
    s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping⟩

/-- The answer the schedule gives to a call, from the host's totality choice at non-input
    calls, the fixed private answer at the private question, and `0` at random questions
    (the draw replaces it). -/
noncomputable def answerOf {os : S.Os} (hos : S.OsOk S.genericContract os)
    (hist : S.HostHist) (privQ privA n : Nat) (args : List Nat) (view : S.Bytes)
    (mapped : List (Nat × Nat)) :
    Nat :=
  if n = 0 then (if args.getD 0 0 = privQ then privA else 0)
  else Classical.choose (hos.total hist n args view mapped)

open Classical in
/-- The schedule's pick at a history: the next step of thread `0` from the last state. -/
noncomputable def schedPick (img : S.SImage) (os : S.Os) (hw : S.SHw)
    (hos : S.OsOk S.genericContract os) (privQ privA : Nat) (h : List S.SChoice) :
    S.SChoice :=
  let s := S.lastS os h
  match s.threads 0 with
  | none => (none, s)
  | some t =>
      if t.done = true then (none, s)
      else if img.code t.rip = some .syscall then
        if t.reg .rax = 0 then
          if t.blocked = false then
            (some (.wait 0), ⟨fun j => if j = 0 then some { t with blocked := true }
              else s.threads j, s.mem, s.durable, s.stale, s.starts, s.quot, s.flushing,
              s.mapped, s.offer, s.hist, s.stopping⟩)
          else if (0, t.reg .rax) ∈ s.offer then
            (some (.call 0 0 t.args (answerOf hos s.hist privQ privA 0 t.args (t.view s.mem)
              s.mapped) []), S.callState os hw s 0 t
              (answerOf hos s.hist privQ privA 0 t.args (t.view s.mem) s.mapped) [])
          else
            (some (.offer 0 (t.reg .rax)), { s with offer := (0, t.reg .rax) :: s.offer })
        else
          (some (.call 0 (t.reg .rax) t.args (answerOf hos s.hist privQ privA (t.reg .rax) t.args
            (t.view s.mem) s.mapped) []), S.callState os hw s 0 t
            (answerOf hos s.hist privQ privA (t.reg .rax) t.args (t.view s.mem) s.mapped) [])
      else
        match img.code t.rip with
        | some (.movRI d n) =>
            (some (.exec 0 t.rip), execState s ((t.set d n).next))
        | some (.movRR d q) =>
            (some (.exec 0 t.rip), execState s ((t.set d (t.reg q)).next))
        | some (.alu o d q) =>
            (some (.exec 0 t.rip), execState s
              ({ (t.set d (o.eval (t.reg d) (t.reg q))).next with
                flags := S.aluFlags (hw.imulFlags t.flags) o (t.reg d) (t.reg q) }))
        | some (.cmp a b) =>
            (some (.exec 0 t.rip), execState s
              ({ t.next with flags := S.cmpFlags (t.reg a) (t.reg b) }))
        | some (.jmp k) =>
            (some (.exec 0 t.rip), execState s ({ t with rip := k }))
        | some (.jcc cc k) =>
            (some (.exec 0 t.rip), execState s
              (if cc.holds t.flags then { t with rip := k } else t.next))
        | _ => (none, s)
