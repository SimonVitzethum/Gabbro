module

public import Core.Lang.M0a.Proofs.Image.Compare.Veil.Given

/-
  What the observer sees of one step, part by part.
-/

@[expose] public section

namespace Gabbro.Core.S

variable (img : SImage) (hw : SHw) (ℓ : Nat) (tr : STrace) (i time : Nat)

/-- Outputs, questions and the words threads of the observer's domains read. -/
def seenAt : List SObs := match tr[i]? with
  | some (s, SEv.call k n args _ _) => match img.io.output n args, img.io.input n args with
    | some (ch, q, v), _ =>
      if img.decl.channelLevel ch &&& ℓ = img.decl.channelLevel ch then
        (if tr.op img i = some .released ∧ ∃ c, tr.ctx img i k = some c ∧ img.decl.release c ch = true then
          [.out ch q 0 (sentBytes img s k n args) time] else [.out ch q v (sentBytes img s k n args) time])
      else []
    | none, some q => [.ask q time]
    | none, none => []
  | some (s, SEv.miss k) => (((s.threads k).bind fun t => img.io.input (t.reg .rax) t.args).map
      fun q => .ask q time).toList
  | some (s, SEv.exec k rip) => match s.threads k, img.code rip with
    | some t, some (.load _ o) =>
      match tr.domainAt img k i with
      | some d => if img.decl.level d &&& ℓ = img.decl.level d then
          [.load k (t.addr o) (read64 (t.view s.mem) (t.addr o)) time] else []
      | none => []
    | some t, some (.locked _ o _) =>
      match tr.domainAt img k i with
      | some d => if img.decl.level d &&& ℓ = img.decl.level d then
          [.load k (t.addr o) (read64 s.mem (t.addr o)) time] else []
      | none => []
    | _, _ => []
  | _ => []

/-- Stores of threads into the windows of the observer's parties. -/
def storedAt : List SObs := match tr.access img i with
  | some a =>
    if (a.writes && (sharedView img ℓ tr i).any fun p => decide (p.1 < a.addr + 8 ∧ a.addr < p.1 + p.2)) = true then
      [.store a.addr a.value time] else []
  | none => []

/-- Stores of the host into those windows. -/
def hostStoredAt : List SObs := match tr[i]? with
  | some (_, SEv.call _ _ _ _ ps) => ps.filterMap fun p =>
    if ((sharedView img ℓ tr i).any fun q => decide (q.1 < p.addr + p.bytes.length ∧ p.addr < q.1 + q.2)) = true
      then
      some (.store p.addr (p.bytes.foldr (fun b acc => b + 256 * acc) 0) time) else none
  | _ => []

/-- A window that opens, with what lies in it. -/
def givenAt : List SObs := match tr[i]? with
  | some (s, SEv.call _ n args _ _) => match img.io.grants n args with
    | some (to', b, sz, _) => if partyWithin img ℓ to' then
        .give to' b sz time :: (List.range sz).map fun o => .store (b + o) (s.mem (b + o)) time else []
    | none => []
  | _ => []

/-- Buffered stores that reach those windows. -/
def drainedAt : List SObs := match tr[i]? with
  | some (_, SEv.drain _ p) =>
    if ((sharedView img ℓ tr i).any fun q => decide (q.1 < p.addr + p.bytes.length ∧ p.addr < q.1 + q.2)) = true
      then
      [.store p.addr (p.bytes.foldr (fun b acc => b + 256 * acc) 0) time] else []
  | _ => []

/-- What the core shows. -/
def microAt : List SObs := match tr[i]? with
  | some (s, SEv.exec k rip) => match s.threads k, img.code rip with
    | some t, some ins => (ins.micro t s.mem).map (SObs.ofMicro time)
    | _, _ => []
  | some (_, SEv.flush _ a) => [.touch a time]
  | some (s, SEv.intr k) | some (s, SEv.miss k) => (s.threads k).elim [] fun t =>
      [.call (t.reg .rax) (((List.range t.args.length).filterMap fun j =>
          if img.io.blind = true ∧ img.io.payloadArg (t.reg .rax) = some j then some 0
          else t.args[j]?) ++
        (if (img.io.input (t.reg .rax) t.args).isSome = true ∧ img.io.blind = false
          then [wordMod - 4] else []) ++
        (if img.io.blind = true then [] else
          [t.reg .rcx, t.reg .rbx, t.reg .rsp, t.reg .rbp, t.reg .r11, t.reg .r12,
            t.reg .r13, t.reg .r14, t.reg .r15, hw.rflags t.flags, if t.flags.zf then 1 else 0,
            if t.flags.cf then 1 else 0, if t.flags.sf != t.flags.ov then 1 else 0]))
        time]
  | some (_, SEv.spec _ _ obs) => obs.map (SObs.ofMicro time)
  | some (_, SEv.sampled _ v) => [.sampledVal v time]
  | some (_, SEv.undRegRead _ _ v) => [.sampledVal v time]
  | some (_, SEv.undFlagsRead _ v) => [.sampledVal v time]
  | some (_, SEv.physObsCF k rip nxt) => if ℓ = 0 then [.physCF k rip nxt time] else []
  | some (s, SEv.call k n args r ps) =>
    .call n (((List.range args.length).filterMap fun j =>
        if img.io.blind = true ∧ img.io.payloadArg n = some j then some 0
        else args[j]?) ++
      (if (img.io.input n args).isSome = true ∧ img.io.blind = false then r :: ps.flatMap (·.bytes) else []) ++
      (if img.io.blind = true then [] else
        (s.threads k).elim [] fun t => [t.reg .rcx, t.reg .rbx, t.reg .rsp, t.reg .rbp, t.reg .r11, t.reg .r12,
          t.reg .r13, t.reg .r14, t.reg .r15, hw.rflags t.flags, if t.flags.zf then 1 else 0,
          if t.flags.cf then 1 else 0, if t.flags.sf != t.flags.ov then 1 else 0]))
      time ::
      ((img.io.reads n args).toList.flatMap fun r => (List.range r.2).map fun o => .touch (r.1 + o) time) ++
      ((img.io.reads n args).toList.flatMap fun r => (List.range r.2).map fun o =>
        .hostRead (r.1 + o) ((s.threads k).elim 0 fun t => t.view s.mem (r.1 + o)) time) ++
      ((img.io.fills n args).toList.flatMap fun r => (List.range r.2).map fun o => .touch (r.1 + o) time) ++
      ps.map fun p => .touch p.addr time
  | _ => []

/-- What parties outside read and touch, and the end on a division. -/
def outReadAt : List SObs := match tr[i]? with
  | some (s, SEv.outsideRead party a) =>
    .touch a time :: if partyWithin img ℓ party then [.partyLoad party a (s.mem a) time] else []
  | some (_, SEv.outside _ a _) => [.touch a time]
  | some (_, SEv.trap _) => [.trap time]
  | _ => []

theorem observations_parts : observations img hw ℓ tr = (List.range tr.length).flatMap fun i =>
    seenAt img ℓ tr i (tr.timeAt i) ++ storedAt img ℓ tr i (tr.timeAt i) ++ hostStoredAt img ℓ tr i (tr.timeAt i) ++
      givenAt img ℓ tr i (tr.timeAt i) ++ drainedAt img ℓ tr i (tr.timeAt i) ++ microAt img hw ℓ tr i (tr.timeAt i) ++
      outReadAt img ℓ tr i (tr.timeAt i) := rfl

/-- What an observer keeps whatever the time of the processor tells: all but the operands of arithmetic and the words
    that memory moves. -/
def SObs.kept : SObs → Bool
  | .aluOp .. | .valOp .. => false
  | _ => true

theorem kept_micro (time : Nat) (l : List (Nat × Nat × Nat)) : (l.map (SObs.ofMicro time)).filter SObs.kept =
    ((l.filter told2).map (SObs.ofMicro time)).filter SObs.kept := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    rw [List.map_cons, List.filter_cons]
    cases h : told2 o with
    | true => rw [List.filter_cons, if_pos h, List.map_cons, List.filter_cons, ih]
    | false =>
      have hk : ¬ (SObs.ofMicro time o).kept = true := by
        obtain ⟨a, b, d⟩ := o
        unfold told2 at h
        rcases Bool.or_eq_true_iff.mp (Bool.not_eq_eq_eq_not.mp h) with h1 | h1 <;>
          (obtain rfl : a = _ := beq_iff_eq.mp h1; exact Bool.false_ne_true)
      rw [if_neg hk, List.filter_cons, h, if_neg Bool.false_ne_true, ih]

end Gabbro.Core.S
