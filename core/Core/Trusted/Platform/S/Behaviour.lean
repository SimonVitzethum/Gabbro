module

public import Core.Trusted.Platform.S.Relational

/- What a context does in a trace of S and what it is told, start by start: the records determinism, sequential
  consistency and portability compare. -/

@[expose] public section

namespace Gabbro.Core.S

section
variable (img : SImage)

/-- The start the step `i` belongs to: the number of crashes before it. -/
def STrace.startOf (tr : STrace) (i : Nat) : Nat :=
  ((List.range i).filter fun m => match tr[m]? with
    | some (_, SEv.crash) => true
    | some (_, SEv.crashWarm) => true
    | _ => false).length

/-- The first step of the start of step `i`: the step after the last crash before it, or `0`. -/
def STrace.startBegin (tr : STrace) (i : Nat) : Nat :=
  (List.range i).foldl (fun b m => match tr[m]? with
    | some (_, SEv.crash) => m + 1
    | some (_, SEv.crashWarm) => m + 1
    | _ => b) 0

/-- The byte at `x`, as memory holds it before the step `i`, came into the start from outside it: it was left
    by an earlier start in the durable region and not written since (every other byte of a new start reads
    zero), or a fault or a party outside the image set it last. -/
def STrace.ByteFromOutside (tr : STrace) (i x : Nat) : Prop :=
  (0 < tr.startBegin i ∧ InDurable img x ∧ ∀ m, tr.startBegin i ≤ m → m < i → ¬ tr.WritesMem img m x) ∨
  ∃ m s e, tr.startBegin i ≤ m ∧ m < i ∧ tr[m]? = some (s, e) ∧
    ((∃ v, e = SEv.fault x v) ∨ ∃ p v, e = SEv.outside p x v) ∧
    ∀ m', m < m' → m' < i → ¬ tr.WritesMem img m' x

/-- What a start call answered with `r` tells: `1` where a thread starts, `0` where it fails (`OsOk.spawnFails`). -/
def spawnTold (r : Nat) : Nat := if r = 2 ^ 64 - 1 then 0 else 1

/-- One step of a context as its behaviour records it: a system call with its number, arguments, answer and the memory
    it sends (so an output is recorded with its channel, question, payload and bytes); a load with its address and the
    word it reads; a wait a signal ends and a look that finds no answer with a second list no call has; any other
    instruction with its marked operation only. -/
def stepRecord (tr : STrace) (i : Nat) : Option (Option SOpV × Nat × List Nat × Nat × List Nat) :=
  match tr[i]? with
  | some (s, SEv.call k n args r _) =>
    some (tr.op img i, n, args, if img.io.spawns n = true then spawnTold r else r, sentBytes img s k n args)
  | some (s, SEv.exec k' rip) => match s.threads k', img.code rip with
    | some t, some (.load _ o) => some (tr.op img i, t.addr o, [], read64 (t.view s.mem) (t.addr o), [])
    | some t, some (.locked _ o _) =>
      some (tr.op img i, t.addr o, [], read64 s.mem (t.addr o), [])
    | _, _ => some (tr.op img i, 0, [], 0, [])
  | some (_, SEv.intr _) => some (tr.op img i, 0, [], 0, [2])
  | some (_, SEv.miss _) => some (tr.op img i, 0, [], 0, [1])
  | _ => none

/-- What context `c` does, in order: its marked operations, system calls (outputs with what they send) and
    loaded words. -/
def behaviour (tr : STrace) (c : Nat) : List (Option SOpV × Nat × List Nat × Nat × List Nat) :=
  (List.range tr.length).filterMap fun i => match tr.thread i with
    | some k => if tr.ctx img i k = some c then stepRecord img tr i else none
    | none => none

/-- The ranges the mapping calls of the start `n` before step `i` mapped in `tr`, in order, each with its context. -/
def mappedRanges (tr : STrace) (n i : Nat) : List (Option Nat × Nat × Nat) :=
  (List.range i).filterMap fun j => if tr.startOf j = n then match tr[j]? with
    | some (s, SEv.call k m args r _) =>
      (img.io.maps m args r).map fun p => ((s.threads k).bind fun t => img.decl.ctxOf t.entry, p)
    | _ => none
    else none

/-- Where the address `a`, as `tr` has it before step `i` of the start `n`, lies in the run `tr'`, whose host may map
    elsewhere: in the last range mapped over it (after an unmap the host may map there again), at the same place of the
    range that the same mapping of the same context got in `tr'`; an address of no such range is itself. -/
def placed (tr tr' : STrace) (n i a : Nat) : Nat :=
  let rs := mappedRanges img tr n i
  ((List.range rs.length).reverse.findSome? fun j => (rs[j]?).bind fun p =>
    if p.2.1 ≤ a ∧ a < p.2.1 + max 1 p.2.2 then
      let rs' := (mappedRanges img tr' n tr'.length).filter (·.1 == p.1)
      some ((rs'[((rs.take j).filter (·.1 == p.1)).length]?).elim a fun q => q.2.1 + (a - p.2.1))
    else none).getD a

/-- The address `a` lies at step `i` in live private memory of the image: what the image keeps there are its own
    registers, addresses the host chose among them, and no behaviour of the program. -/
def InPrivate (tr : STrace) (i a : Nat) : Prop :=
  ∃ c base size l p ly, tr.op img c = some (.alloc base size l privateKind p ly) ∧ LiveAt tr img c i ∧ base ≤ a ∧
    a < base + size

/-- The word at `a` is the image's own at step `i`: private memory, or a word it keeps for a lock. -/
def OwnWord (tr : STrace) (i a : Nat) : Prop :=
  InPrivate img tr i a ∨ ∃ q ∈ img.decl.locks, q.2.1 ≤ a ∧ a < q.2.1 + q.2.2

/-- The operation with every address told by `f`. -/
def SOpV.told (f : Nat → Nat) : SOpV → SOpV
  | .alloc b s l k p ly => .alloc (f b) s l k p ly
  | .finishRegion b r => .finishRegion (f b) r
  | .give to b k w => .give to (f b) k w
  | .crypto key n p => .crypto (f key) (n.map f) p
  | .wrap key d => .wrap (f key) (f d)
  | .protect b => .protect (f b)
  | .revoke b => .revoke (f b)
  | .finishPrivate b => .finishPrivate (f b)
  | o => o

/-- The marked operation of step `i` of `tr`, its addresses as `tr'` has them. -/
def opIn (tr tr' : STrace) (n i : Nat) : Option SOpV := (tr.op img i).map (SOpV.told (placed img tr tr' n i))

/-- The arguments of the call `m` at step `i` of `tr`: an address as `tr'` has it, a thread by its context, nothing for
    a register the call ignores, every other word as it is, the payload of an output too. -/
def argsIn (tr tr' : STrace) (n i m : Nat) (args : List Nat) : List Nat :=
  args.mapIdx fun j a => match img.io.argIs m j with
    | 0 => 0
    | 2 => placed img tr tr' n i a
    | 3 => (tr.ctx img i a).elim 0 (· + 1)
    | _ => a

open Classical in
/-- What step `i` of `tr` shows of `c` in the start `n`, addresses told as in `tr'` (`placed`): marked operation, call
    arguments, the word loaded and where; a mapping answers its base, `0` on failure. A step without a mark that loads
    no word of the program shows nothing, and an `OwnWord` is not told: how often a thread looks at a lock word before
    it sleeps, and which ticket it drew, the scheduler chooses; A and B name neither. -/
noncomputable def recordIn (tr tr' : STrace) (c n i : Nat) : Option (Option SOpV × Nat × List Nat × Nat × List Nat) :=
  if tr.startOf i = n then match tr.thread i with
    | some k => if tr.ctx img i k = some c then match tr[i]? with
      | some (s, SEv.call kk m args r pps) => some (opIn img tr tr' n i, m,
          argsIn img tr tr' n i m args,
          if img.io.spawns m = true then spawnTold r else if img.io.mapsKind m args then
            match img.io.maps m args r with | some _ => placed img tr tr' n (i + 1) r + 1 | none => 0
          else r,
          sentBytes img s k m args)
      | some (s, SEv.exec k' rip) => match s.threads k', img.code rip with
        | some t, some (.load _ o) =>
          if OwnWord img tr i (t.addr o) then (opIn img tr tr' n i).map fun o => (some o, 0, [], 0, []) else
            some (opIn img tr tr' n i, placed img tr tr' n i (t.addr o), [], read64 (t.view s.mem) (t.addr o), [])
        | some t, some (.locked _ o _) =>
          if OwnWord img tr i (t.addr o) then (opIn img tr tr' n i).map fun o => (some o, 0, [], 0, []) else
            some (opIn img tr tr' n i, placed img tr tr' n i (t.addr o), [], read64 s.mem (t.addr o), [])
        | _, _ => (opIn img tr tr' n i).map fun o => (some o, 0, [], 0, [])
      | some (_, SEv.intr _) => some (opIn img tr tr' n i, 0, [], 0, [2])
      | some (_, SEv.miss _) => some (opIn img tr tr' n i, 0, [], 0, [1])
      | some other => none
      | none => none
      else none
    | none => none
    else none

/-- What context `c` does in the start `n` of `tr`. -/
noncomputable def behaviourIn (tr tr' : STrace) (c n : Nat) : List (Option SOpV × Nat × List Nat × Nat × List Nat) :=
  (List.range tr.length).filterMap (recordIn img tr tr' c n)

open Classical in
/-- What step `i` tells context `c` in start `n` of `tr`, addresses as in `tr'`: call answers and the operating system's
    stores, and words loaded with a byte from outside the start. A mapping call that brings no input tells whether it
    succeeded (`1`) or failed (`0`), which the host chooses; not its base. A signal that ends a wait and a look that
    finds no answer tell that. -/
noncomputable def inputIn (tr tr' : STrace) (c n i : Nat) : Option (Nat × List Nat × Nat × List Pending) :=
  if tr.startOf i = n then match tr[i]? with
    | some (s, SEv.call k m args r ps) =>
      if (s.threads k).bind (fun t => img.decl.ctxOf t.entry) = some c then
        some (0, [], if img.io.spawns m = true then spawnTold r
          else if (img.io.input m args).isNone ∧ img.io.mapsKind m args then
            (if (img.io.maps m args r).isSome then 1 else 0) else r,
          ps.map fun p => ⟨placed img tr tr' n i p.addr, p.bytes⟩) else none
    | some (s, SEv.exec k rip) => match s.threads k, img.code rip with
      | some t, some (.load _ o) =>
        if img.decl.ctxOf t.entry = some c ∧ ∃ x, t.addr o ≤ x ∧ x < t.addr o + 8 ∧
            (∀ p ∈ t.buf, ¬ (p.addr ≤ x ∧ x < p.addr + p.bytes.length)) ∧ tr.ByteFromOutside img i x
        then some (placed img tr tr' n i (t.addr o), [], read64 (t.view s.mem) (t.addr o), []) else none
      | some t, some (.locked _ o _) =>
        if img.decl.ctxOf t.entry = some c ∧ ∃ x, t.addr o ≤ x ∧ x < t.addr o + 8 ∧ tr.ByteFromOutside img i x
        then some (placed img tr tr' n i (t.addr o), [], read64 s.mem (t.addr o), []) else none
      | _, _ => none
    | some (s, SEv.intr k) => if (s.threads k).bind (fun t => img.decl.ctxOf t.entry) = some c
      then some (2, [], 0, []) else none
    | some (s, SEv.miss k) => if (s.threads k).bind (fun t => img.decl.ctxOf t.entry) = some c
      then some (1, [], 0, []) else none
    | _ => none
    else none

/-- What context `c` is told in the start `n` of `tr`, each input at its place, as on A and B: a step that shows
    something and tells nothing leaves a blank, so the inputs also say how often a thread polled before the answer. -/
noncomputable def toldIn (tr tr' : STrace) (c n : Nat) : List (Option (Nat × List Nat × Nat × List Pending)) :=
  (List.range tr.length).filterMap fun i => match inputIn img tr tr' c n i with
    | some v => some (some v)
    | none => (recordIn img tr tr' c n i).map fun _ => none

end

end Gabbro.Core.S
