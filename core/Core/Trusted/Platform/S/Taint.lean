module

public import Core.Trusted.Platform.S.TaintBase

/-
  The step-by-step label update of S (`Taint.step0`): how the labels of `TaintBase` change at one
  step of a run.
-/

@[expose] public section

namespace Gabbro.Core.S

open Classical in
/-- The labels after one step. A value carries the labels of everything it was computed from and the control of its
thread, and a value loaded or stored at an address also the label of the address register
    (where a secret index points tells the secret); a register holds the result of a release function when
    the hardware's keyed hash wrote it in an instruction marked as a cryptographic operation with that key
    register (so `CryptoHygiene` checks the key region), when the end of a comparison in constant time (`ctEnd`) sets it
    from the flags without a branch (`setcc` on equality of a `cmp` of two registers inside the comparison:
    one bit of equality, as A's `ctEq` — the register then holds exactly that bit only when its value before
    the `setcc` was below 256, the higher bytes being preserved), or when it copies such a register, and
    never by a mark alone (an unkeyed hash is no release); a hash carries the labels of its operands, a keyed
    hash that of its data (its key stays in its region); a comparison or arithmetic gives the flags
    their label, `setcc` gives it to its register (but the result of a revealed comparison is public), and a
      conditional jump puts it on the control of the thread
    until the thread comes to the jump's nearest join (`sJoinAt`, as A's `Code.joinAt`), or for the rest of
    the start when it has none (a jump that runs again keeps its labels and its newest answers); the answers
     each value depends on follow the same ways, an input adding its own (question, step); a store gives its label to
     the buffer and the bytes take it only when it reaches memory (a mapping or unmapping call drains the caller's
     buffer and the stores of the call, a mapping one zeroes the fresh range outside the durable range, and
     a trap drains only the trapping thread's buffer — the other buffers stay — and clears every register
     but `rsp`, the flags and the quotient; see `SStep.call`/`SStep.trap`);
     the result of a system call, and what
     the operating system stores with it, carries the arguments
    and control of the call, the range of memory the call reads and, for an input, the label the text
     declares for its question, and for a call of a mapping kind (`img.io.mapsKind n args`, whether it maps
     or fails) also the memory shape before it
     (`τ.shape`, to which the call's arguments and control then contribute when it maps, as do the arguments of a
     call that unmaps a window and the base register and control of an instruction ending a region);
     at an answered look the register that tells whether an answer came (`rdx`) carries the call's arguments and control
    only, for that is public, and what the answer says is in `rax`;
     a thread the call starts begins with the labels of the whole register file,
    the flags and the control of the starting thread in its registers and flags (`Taint.whole`: the host may copy any
    register), and with the label of the call as its control, which decides that and where it starts; a flush or a
    write-back gives durable memory the labels and answers of memory; a fault of memory or of a register changes a
    value, not where it comes from: the byte or register keeps its label, so a secret stays one in a byte a fault hit,
    and its answers, so code that masks a fault may act on the vote. A and B mark the answers of such a word, and their
    currency legs bind without faults; S binds with them, and what a corrupted value may do there is bound by
    `FaultsMasked` and by the run of A, faults included, the image has to match (`CodeModel.Matches`); a crash restores
    the memory labels of the durable bytes and clears all other memory labels (the `dur` snapshot itself is
    kept; its out-of-range entries are never read again) and starts the registers and flags anew (`Taint.start`). -/
noncomputable def Taint.step0 (img : SImage) (τ : Taint) : SState × SEv → Taint
  | (s, .exec k rip) =>
    match s.threads k, img.code rip with
    | some t, some i =>
      let τ := { τ with pcs := fun k' => if k' = k then (τ.pcs k).filter (fun e => e.2.2.1 != some rip) else τ.pcs k' }
      let c := τ.pc k
      let ca := τ.pcAns k
      let setA := fun (r : GReg) (as : List (Nat × Nat)) => fun k' q => if k' = k ∧ q = r then as else τ.ans k' q
      let setFA := fun (as : List (Nat × Nat)) => fun k' => if k' = k then as else τ.flagAns k'
      let setR := fun (r : GReg) (l : Nat) => fun k' q => if k' = k ∧ q = r then l else τ.reg k' q
      let setF := fun (l : Nat) => fun k' => if k' = k then l else τ.flag k'
      let wr := fun (a l : Nat) => fun x => if a ≤ x ∧ x < a + 8 then l else τ.mem x
      let ct : Bool := match img.ann rip with
        | some .ctBegin => true
        | some .ctEnd => false
        | _ => τ.inCt k
      let rr : Bool := match img.ann rip, i with
        | some .ctEnd, .setcc _ .e => τ.ctCmp k
        | _, _ => false
      let cc : Bool := match i with
        | .cmp _ _ => ct
        | .alu .. => false
        | .div _ | .hash .. | .mac .. => false
        | .cmpxchg .. => false
        | _ => τ.ctCmp k
      let inCt' : Nat → Bool := fun k' => if k' = k then ct else τ.inCt k'
      let ctCmp' : Nat → Bool := fun k' => if k' = k then cc else τ.ctCmp k'
      let τ := { τ with inCt := inCt', ctCmp := ctCmp' }
      let frShape : Nat := match img.ann rip with
        | some (.finishRegion b _) | some (.finishPrivate b) => τ.reg k b ||| c
        | _ => 0
      let frAns : List (Nat × Nat) := match img.ann rip with
        | some (.finishRegion b _) | some (.finishPrivate b) => τ.ans k b ++ ca
        | _ => []
      let setV := fun (r : GReg) (b : Bool) => fun k' q => if k' = k ∧ q = r then b else τ.rel k' q
      match i with
      | .movRI d _ => { τ with shape := τ.shape ||| frShape,
                               shapeAns := τ.shapeAns ++ frAns,
                               reg := setR d c, rel := setV d rr, ans := setA d ca }
      | .movRR d r =>
        { τ with shape := τ.shape ||| frShape,
                 shapeAns := τ.shapeAns ++ frAns,
                 reg := setR d (τ.reg k r ||| c), rel := setV d (τ.rel k r || rr), ans := setA d (τ.ans k r ++ ca) }
      | .load d o =>
        { τ with shape := τ.shape ||| frShape,
                 shapeAns := τ.shapeAns ++ frAns,
                 reg := setR d (τ.word t k (t.addr o) ||| τ.reg k o.base ||| c), rel := setV d rr,
                 ans := setA d (τ.ans k o.base ++ τ.wordAns t k (t.addr o) ++ ca) }
      | .store o r =>
        { τ with shape := τ.shape ||| frShape,
                 shapeAns := τ.shapeAns ++ frAns,
                 buf := fun k' => if k' = k then τ.buf k ++ [τ.reg k r ||| τ.reg k o.base ||| c] else τ.buf k',
                 bufAns := fun k' => if k' = k then τ.bufAns k ++ [τ.ans k r ++ τ.ans k o.base ++ ca] else τ.bufAns k' }
      | .alu _ d r =>
        let l := τ.reg k d ||| τ.reg k r ||| c
        let as := τ.ans k d ++ τ.ans k r ++ ca
        let lf := match i with | .alu .imul .. | .alu .and .. | .alu .or .. | .alu .xor .. => l ||| τ.flag k | _ => l
        let fa := match i with
          | .alu .imul .. | .alu .and .. | .alu .or .. | .alu .xor .. => as ++ τ.flagAns k
          | _ => as
        { τ with shape := τ.shape ||| frShape,
                 shapeAns := τ.shapeAns ++ frAns,
                 reg := setR d l, flag := setF lf, rel := setV d rr, ans := setA d as, flagAns := setFA fa }
      | .div r =>
        let l := τ.reg k r ||| τ.reg k .rax ||| τ.reg k .rdx ||| c ||| τ.flag k
        let as := τ.ans k r ++ τ.ans k .rax ++ τ.ans k .rdx ++ ca ++ τ.flagAns k
        { τ with shape := τ.shape ||| frShape,
                 shapeAns := τ.shapeAns ++ frAns,
                 reg := fun k' q => if k' = k ∧ (q = .rax ∨ q = .rdx) then l else τ.reg k' q, flag := setF l,
                 rel := fun k' q => if k' = k ∧ (q = .rax ∨ q = .rdx) then rr else τ.rel k' q,
                 ans := fun k' q => if k' = k ∧ (q = .rax ∨ q = .rdx) then as else τ.ans k' q, flagAns := setFA as,
                 quot := l }
      | .cmp a b => { τ with shape := τ.shape ||| frShape,
                             shapeAns := τ.shapeAns ++ frAns,
                             flag := setF (τ.reg k a ||| τ.reg k b ||| c),
                             flagAns := setFA (τ.ans k a ++ τ.ans k b ++ ca) }
      | .jcc _ _ =>
        let old := (((τ.pcs k).find? fun e => e.2.2.2 == rip).map Prod.fst).getD 0
        { τ with shape := τ.shape ||| frShape, shapeAns := τ.shapeAns ++ frAns, pcs := fun k' => if k' = k then
            (τ.flag k ||| old, τ.flagAns k, sJoinAt img.code rip, rip) :: (τ.pcs k).filter (fun e => e.2.2.2 != rip)
            else τ.pcs k' }
      | .xchg o r =>
        { τ with shape := τ.shape ||| frShape,
                 shapeAns := τ.shapeAns ++ frAns,
                 reg := setR r (τ.word t k (t.addr o) ||| τ.reg k o.base ||| c),
                 mem := wr (t.addr o) (τ.reg k r ||| τ.reg k o.base ||| c), rel := setV r rr,
                 ans := setA r (τ.ans k o.base ++ τ.wordAns t k (t.addr o) ++ ca),
                 memAns := fun x => if t.addr o ≤ x ∧ x < t.addr o + 8 then
                   τ.ans k r ++ τ.ans k o.base ++ ca else τ.memAns x }
      | .cmpxchg o r =>
        let l := τ.word t k (t.addr o) ||| τ.reg k r ||| τ.reg k .rax ||| τ.reg k o.base ||| c
        let as := τ.ans k r ++ τ.ans k .rax ++ τ.ans k o.base ++ τ.wordAns t k (t.addr o) ++ ca
        if read64 s.mem (t.addr o) % wordMod = t.reg .rax % wordMod then
          { τ with shape := τ.shape ||| frShape,
                   shapeAns := τ.shapeAns ++ frAns,
                   reg := setR .rax l, flag := setF l, mem := wr (t.addr o) l, rel := setV .rax rr, ans := setA .rax as,
                   flagAns := setFA as,
                   memAns := fun x => if t.addr o ≤ x ∧ x < t.addr o + 8 then
                     τ.ans k r ++ τ.ans k o.base ++ ca else τ.memAns x }
        else
          { τ with shape := τ.shape ||| frShape,
                   shapeAns := τ.shapeAns ++ frAns,
                   reg := setR .rax l, flag := setF l, rel := setV .rax rr, ans := setA .rax as,
                   flagAns := setFA as }
      | .hash d a b =>
        let l := τ.reg k a ||| τ.reg k b ||| c ||| τ.flag k
        let as := τ.ans k a ++ τ.ans k b ++ ca ++ τ.flagAns k
        { τ with shape := τ.shape ||| frShape,
                 shapeAns := τ.shapeAns ++ frAns,
                 reg := fun k' q => if k' = k ∧ (q = d ∨ q = .rcx ∨ q = .r11) then l else τ.reg k' q,
                 flag := setF l,
                 flagAns := setFA as,
                 rel := fun k' q => if k' = k ∧ (q = d ∨ q = .rcx ∨ q = .r11) then false else τ.rel k' q,
                 ans := fun k' q => if k' = k ∧ (q = d ∨ q = .rcx ∨ q = .r11) then as else τ.ans k' q }
      | .mac d kr a =>
        let keyed : Bool := match img.ann rip with
          | some (.crypto key _ p) => key == kr && decide (p < 2 ^ 63)
          | _ => false
        let l := τ.reg k a ||| τ.reg k kr ||| c ||| τ.flag k
        let u := l ||| (1 <<< 64)
        let as := τ.ans k a ++ τ.ans k kr ++ ca ++ τ.flagAns k
        { τ with shape := τ.shape ||| frShape,
                 shapeAns := τ.shapeAns ++ frAns,
                 reg := fun k' q => if k' = k ∧ q = d then l else if k' = k ∧ (q = .rcx ∨ q = .r11) then u
                   else τ.reg k' q,
                 flag := setF u,
                 flagAns := setFA as,
                 rel := fun k' q => if k' = k ∧ q = d then keyed else if k' = k ∧ (q = .rcx ∨ q = .r11) then false
                   else τ.rel k' q,
                 ans := fun k' q => if k' = k ∧ (q = d ∨ q = .rcx ∨ q = .r11) then as else τ.ans k' q }
      | .setcc d _ =>
        let keep : Bool := decide (t.reg d < 256)
        { τ with shape := τ.shape ||| frShape,
                 shapeAns := τ.shapeAns ++ frAns,
                 reg := setR d ((if rr && keep && img.reveals rip t.entry then 0 else τ.flag k) ||| τ.reg k d ||| c),
                 rel := setV d (rr && keep),
                 ans := setA d (τ.flagAns k ++ τ.ans k d ++ ca) }
      | _ => { τ with shape := τ.shape ||| frShape, shapeAns := τ.shapeAns ++ frAns }
    | _, _ => τ
  | (_, .drain k p) =>
    { τ with mem := fun x => if p.addr ≤ x ∧ x < p.addr + p.bytes.length then (τ.buf k).headD 0 else τ.mem x,
             memAns := fun x => if p.addr ≤ x ∧ x < p.addr + p.bytes.length then (τ.bufAns k).headD [] else τ.memAns x,
             buf := fun k' => if k' = k then (τ.buf k).tail else τ.buf k',
             bufAns := fun k' => if k' = k then (τ.bufAns k).tail else τ.bufAns k' }
  | (s, .intr k) =>
    let l : Nat := (s.threads k).elim (τ.whole k) fun _ => τ.args k
    let as : List (Nat × Nat) := (s.threads k).elim (τ.wholeAns k) fun t =>
      ((img.io.input (t.reg .rax) t.args).map fun q => (q, τ.now)).toList ++ τ.argsAns k
    let inp : Nat → Bool := fun q => (s.threads k).elim false fun t =>
      img.io.input (t.reg .rax) t.args == some q
    let rg : Nat → GReg → Nat := fun k' q =>
      if k' = k ∧ q = .rax then l
      else if k' = k ∧ q = .rcx then τ.pc k
      else if k' = k ∧ q = .r11 then τ.flag k ||| τ.pc k
      else τ.reg k' q
    let an : Nat → GReg → List (Nat × Nat) := fun k' q =>
      if k' = k ∧ q = .rax then as
      else if k' = k ∧ q = .rcx then τ.pcAns k
      else if k' = k ∧ q = .r11 then τ.flagAns k ++ τ.pcAns k
      else τ.ans k' q
    { τ with reg := rg, ans := an,
             rel := fun k' q => if k' = k ∧ (q = .rax ∨ q = .rcx ∨ q = .r11) then false else τ.rel k' q,
             taken := fun k' q => if k' = k ∧ inp q = true then some τ.now else τ.taken k' q }
  | (_, .miss k) =>
    { τ with reg := fun k' q => if k' = k ∧ (q = .rax ∨ q = .rdx) then τ.args k
               else if k' = k ∧ q = .rcx then τ.pc k
               else if k' = k ∧ q = .r11 then τ.flag k ||| τ.pc k else τ.reg k' q,
             ans := fun k' q => if k' = k ∧ (q = .rax ∨ q = .rdx) then τ.argsAns k
               else if k' = k ∧ q = .rcx then τ.pcAns k
               else if k' = k ∧ q = .r11 then τ.flagAns k ++ τ.pcAns k else τ.ans k' q,
             rel := fun k' q => if k' = k ∧ (q = .rax ∨ q = .rdx ∨ q = .rcx ∨ q = .r11) then false else τ.rel k' q }
  | (s, .call k n args r ps) =>
    let res : GReg → Bool := fun q => q == .rax || q == .rdx && img.io.looks n args
    let lr := match s.threads k, img.io.reads n args with
      | some t, some (a, len) => τ.range t k a len
      | _, _ => 0
    let isMap : Bool := (img.io.maps n args r).isSome
    let unmap : Bool := (img.io.unmaps n args).isSome
    let drained : Bool := img.io.drains n args r
    let l := (((img.io.input n args).map img.decl.qlabel).getD 0 ||| τ.args k ||| lr) |||
      (if img.io.mapsKind n args ∨ unmap = true ∨ img.io.spawns n = true then τ.shape else 0)
    let ra := match s.threads k, img.io.reads n args with
      | some t, some (a, len) => τ.rangeAns t k a len
      | _, _ => []
    let as := ((img.io.input n args).map fun q => (q, τ.now)).toList ++ τ.argsAns k ++ ra ++
      (if img.io.mapsKind n args ∨ unmap = true ∨ img.io.spawns n = true then τ.shapeAns else [])
    let caller : List (Pending × Nat) := match s.threads k with | some t => t.buf.zip (τ.buf k) | none => []
    let callerA : List (Pending × List (Nat × Nat)) := match s.threads k with
      | some t => t.buf.zip (τ.bufAns k) | none => []
    let applyL : (Nat → Nat) → List (Pending × Nat) → Nat → Nat := fun m bs => bs.foldl (fun m q => fun x => if q.1.addr
      ≤ x ∧ x < q.1.addr + q.1.bytes.length then q.2 else m x) m
    let applyA : (Nat → List (Nat × Nat)) → List (Pending × List (Nat × Nat)) → Nat → List (Nat × Nat) := fun m bs =>
      bs.foldl (fun m q => fun x => if q.1.addr ≤ x ∧ x < q.1.addr + q.1.bytes.length then q.2 else m x) m
    let mem1 : Nat → Nat := τ.mem
    let memAns1 : Nat → List (Nat × Nat) := τ.memAns
    let mem2 : Nat → Nat := match img.io.maps n args r with
      | some (a, len) => fun x => if a ≤ x ∧ x < a + len ∧ Taint.inDurable img x = false then 0
          else applyL (applyL mem1 caller) (ps.map fun p => (p, l)) x
      | none => if drained then applyL (applyL mem1 caller) (ps.map fun p => (p, l)) else mem1
    let memAns2 : Nat → List (Nat × Nat) := match img.io.maps n args r with
      | some (a, len) => fun x => if a ≤ x ∧ x < a + len ∧ Taint.inDurable img x = false then []
          else applyA (applyA memAns1 callerA) (ps.map fun p => (p, as)) x
      | none => if drained then applyA (applyA memAns1 callerA) (ps.map fun p => (p, as)) else memAns1
    { τ with shape := τ.shape ||| (if isMap || unmap then τ.args k ||| τ.pc k else 0) |||
                 (if (img.io.revokes n args).isSome then τ.args k else 0),
             shapeAns := τ.shapeAns ++ (if isMap || unmap then τ.argsAns k else []) ++
                 (if (img.io.revokes n args).isSome then τ.argsAns k else []),
             reg := fun k' q => if k' = k ∧ res q = true then
                 (if q = .rax then l else if img.io.keeps q = true then τ.args k else τ.whole k)
               else if k' = k ∧ q = .rcx then τ.pc k
               else if k' = k ∧ q = .r11 then τ.flag k ||| τ.pc k
               else if (k' = k ∧ img.io.keeps q = false) ∨ (s.threads k').isNone then τ.whole k
               else τ.reg k' q,
             flag := fun k' => if (k' = k ∧ img.io.keepsFlags = false) ∨ (s.threads k').isNone then τ.whole k
               else τ.flag k',
             flagAns := fun k' => if (k' = k ∧ img.io.keepsFlags = false) ∨ (s.threads k').isNone then τ.wholeAns k
               else τ.flagAns k',
             rel := fun k' q => if (k' = k ∧ (res q = true ∨ q = .rcx ∨ q = .r11 ∨ img.io.keeps q = false)) ∨
                 (s.threads k').isNone then false
               else τ.rel k' q,
             ans := fun k' q => if k' = k ∧ res q = true then as else if k' = k ∧ q = .rcx then τ.pcAns k
               else if k' = k ∧ q = .r11 then τ.flagAns k ++ τ.pcAns k
               else if (k' = k ∧ img.io.keeps q = false) ∨ (s.threads k').isNone then τ.wholeAns k
               else τ.ans k' q,
             taken := fun k' q => if k' = k ∧ img.io.input n args = some q then some τ.now
               else if (s.threads k').isNone then τ.taken k q else τ.taken k' q,
             pcs := fun k' => if (s.threads k').isNone then [(l, as, none, 0)] else τ.pcs k',
             ctCmp := fun k' => if k' = k then false else τ.ctCmp k',
             mem := mem2,
             memAns := memAns2,
             buf := fun k' => if k' = k then if drained then [] else τ.buf k ++ (wordPendings ps).map (fun _ => l)
               else τ.buf k',
             bufAns := fun k' => if k' = k then
                 if drained then [] else τ.bufAns k ++ (wordPendings ps).map (fun _ => as)
               else τ.bufAns k' }
  | (_, .flushDone k a) =>
    { τ with dur := fun x => if a ≤ x ∧ x < a + 8 ∧ Taint.inDurable img x then τ.mem x else τ.dur x,
             durAns := fun x => if a ≤ x ∧ x < a + 8 ∧ Taint.inDurable img x then τ.memAns x else τ.durAns x }
  | (_, .evict w) =>
    { τ with dur := fun x => if w * 8 ≤ x ∧ x < w * 8 + 8 ∧ Taint.inDurable img x then τ.mem x else τ.dur x,
             durAns := fun x => if w * 8 ≤ x ∧ x < w * 8 + 8 ∧ Taint.inDurable img x then τ.memAns x else τ.durAns x }
  | (_, .evictTorn w mask) =>
    { τ with dur := fun x => if w * 8 ≤ x ∧ x < w * 8 + 8 ∧ Taint.inDurable img x ∧
          (mask / 2 ^ (x - w * 8)) % 2 = 1 then τ.mem x else τ.dur x,
             durAns := fun x => if w * 8 ≤ x ∧ x < w * 8 + 8 ∧ Taint.inDurable img x ∧
          (mask / 2 ^ (x - w * 8)) % 2 = 1 then τ.memAns x else τ.durAns x }
  | (_, .flushTorn k a mask) =>
    { τ with dur := fun x => if a ≤ x ∧ x < a + 8 ∧ Taint.inDurable img x ∧
          (mask / 2 ^ (x - a)) % 2 = 1 then τ.mem x else τ.dur x,
             durAns := fun x => if a ≤ x ∧ x < a + 8 ∧ Taint.inDurable img x ∧
          (mask / 2 ^ (x - a)) % 2 = 1 then τ.memAns x else τ.durAns x }
  | (_, .crash) => { Taint.start with
      mem := fun x => if Taint.inDurable img x then τ.dur x else 0, dur := τ.dur,
      quot := τ.quot, shape := τ.shape, shapeAns := τ.shapeAns, now := τ.now,
      memAns := Taint.memAnsCrash img τ.durAns,
      durAns := Taint.memAnsCrash img τ.durAns }
  | (_, .crashWarm) => { Taint.start with
      mem := fun x => if Taint.inDurable img x then τ.dur x else 0, dur := τ.dur,
      quot := τ.quot, shape := τ.shape, shapeAns := τ.shapeAns, now := τ.now,
      memAns := Taint.memAnsCrash img τ.durAns,
      durAns := Taint.memAnsCrash img τ.durAns }
  | (_, .glitch k r _) | (_, .glitchPc k r _ _ _) =>
    { τ with rel := fun k' q => if k' = k ∧ q = r then false else τ.rel k' q }
  | (_, .outside party a _) => { τ with
      mem := fun x => if x = a then img.decl.partyLabel party else τ.mem x,
      memAns := fun x => if x = a then [] else τ.memAns x }
  | (s, .spec k sc obs) => if obs.any (fun o => o.1 == 1) then
      { τ with quot := τ.quot ||| obs.foldl (fun l o => if o.1 == 0 then
          l ||| (s.threads k).elim 0 (fun t => τ.word t k o.2.1) else l) (τ.whole k)
          ||| sc.foldl (fun l ch => l ||| τ.stepLabel ch) 0 } else τ
  | (s, .trap k) =>
    let dm : List (Pending × Nat) := match s.threads k with | some t => t.buf.zip (τ.buf k) | none => []
    let dmA : List (Pending × List (Nat × Nat)) := match s.threads k with
      | some t => t.buf.zip (τ.bufAns k) | none => []
    { τ with reg := fun _ _ => 0,
             flag := fun _ => 0, flagAns := fun _ => [],
             rel := fun _ _ => false,
             ans := fun _ _ => [],
             buf := fun k' => if k' = k then [] else τ.buf k',
             bufAns := fun k' => if k' = k then [] else τ.bufAns k',
             mem := dm.foldl (fun m q => fun x => if q.1.addr ≤ x ∧ x < q.1.addr + q.1.bytes.length then q.2 else m x)
               τ.mem,
             memAns := dmA.foldl (fun m q => fun x => if q.1.addr ≤ x ∧ x < q.1.addr + q.1.bytes.length then q.2 else m
               x) τ.memAns,
             quot := 0 }
  | (_, .stopNow j _) =>
    { τ with reg := fun k' q => if k' = j then 0 else τ.reg k' q,
             flag := fun k' => if k' = j then 0 else τ.flag k',
             flagAns := fun k' => if k' = j then [] else τ.flagAns k',
             rel := fun k' q => if k' = j then false else τ.rel k' q,
             ans := fun k' q => if k' = j then [] else τ.ans k' q }
  | (_, _) => τ

/-- The labels `m` of memory after the step `p`: where it creates a region, what a start found of the durable one there
    has the label the text gives the region, as over A and B, where a load takes the label of its cell. So the contents
    of the first start, which no step of the run stored, are no more public than the region that holds them. -/
def Taint.found (img : SImage) (p : SState × SEv) (m : Nat → Nat) : Nat → Nat :=
  match STrace.op [p] img 0 with
  | some (.alloc base size label ..) => fun x =>
    if base ≤ x ∧ x < base + size ∧ Taint.inDurable img x then m x ||| label else m x
  | _ => m

/-- The labels after one step, which is counted. -/
noncomputable def Taint.step (img : SImage) (τ : Taint) (p : SState × SEv) : Taint :=
  { Taint.step0 img τ p with now := τ.now + 1, mem := Taint.found img p (Taint.step0 img τ p).mem }

/-- The labels before the step at `n`. -/
noncomputable def STrace.taint (tr : STrace) (img : SImage) (n : Nat) : Taint := (tr.take n).foldl (Taint.step img)
  Taint.start

/-- The label of the value the step at `i` writes to memory: of the register a store or locked instruction
    writes and of its address register, with the control of its thread. -/
noncomputable def STrace.writeLabel (tr : STrace) (img : SImage) (i : Nat) : Nat :=
  match tr[i]? with
  | some (s, .exec k rip) => match s.threads k, img.code rip with
    | some _, some (.store o r) => (tr.taint img i).reg k r ||| (tr.taint img i).reg k o.base ||| (tr.taint img i).pc k
    | some _, some (.xchg o r) => (tr.taint img i).reg k r ||| (tr.taint img i).reg k o.base ||| (tr.taint img i).pc k
    | some t, some (.cmpxchg o r) =>
      (tr.taint img i).word t k (t.addr o) ||| (tr.taint img i).reg k r ||| (tr.taint img i).reg k .rax |||
        (tr.taint img i).reg k o.base ||| (tr.taint img i).pc k
    | _, _ => 0
  | _ => 0

end Gabbro.Core.S
