module

public import Core.Trusted.Platform.S.Core

/-
  Machine S, its steps: the start of a program, system calls and the steps of the machine (`SStep`). The
  instructions, the hardware and the transient runs are in `Core`.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- The first thread of a start: at address `0`, with the registers and flags `r`, `f` the environment chose. -/
def Thread.start (r : GReg → Nat) (f : Flags) : Thread := ⟨0, fun q => word (r q), f, [], false, 0⟩

/-- The state a program starts in under `os`: thread `0` at address `0` with the registers the operating system
    chose, memory and durable memory zero. -/
def SState.start (os : Os) : SState :=
  ⟨fun j => if j = 0 then some (Thread.start os.startRegs os.startFlags) else none, fun _ => 0, fun _ => 0, [], 0⟩

/-- The bytes `b` with the byte at `a` set to `v`. -/
def setByte (b : Bytes) (a v : Nat) : Bytes := fun x => if x = a then v % 256 else b x

/-- The state after thread `k` (as `t`) made a system call answered with `r` and the stores `ps`: the result in
    `rax`, the return address in `rcx` and the flags in `r11` (as `syscall` overwrites both on x86-64), the
    stores buffered, the thread ended when the call exits, the thread it forces out ended, and a new thread
    started at the least free index where the call spawns one (the call returns that index, `SStep.call`). -/
def callState (os : Os) (hw : SHw) (s : SState) (k : Nat) (t : Thread) (r : Nat) (ps : List Pending) : SState :=
  ⟨fun j => if j = k then some { (((t.set .rax r).set .rcx (hw.retAddr (t.rip + 1))).set .r11 (hw.rflags t.flags)).next with
      buf := t.buf ++ ps, done := os.exits (t.reg .rax) }
    else if os.stops (t.reg .rax) t.args = some j then (s.threads j).map fun u => { u with done := true }
    else match os.spawn (t.reg .rax) t.args with
      | some (entry, sp) => if (s.threads j).isNone ∧ (∀ j', j' < j → (s.threads j').isSome) then
          some ⟨entry, fun q => if q = .rsp then word sp else word (os.spawnRegs (t.reg .rax) t.args t.reg t.flags q),
            os.spawnFlags (t.reg .rax) t.args t.reg t.flags, [], false, entry⟩
        else s.threads j
      | none => s.threads j, s.mem, s.durable, s.stale, s.starts⟩

/-- The word a transient load of thread `k` takes from a source, if the core may forward one from there: a
    stale entry (unless it is the thread's own and a barrier fence of it came since, where the hardware makes
    `lfence` a barrier), a store in the thread's own buffer or, where the core samples its buffers, in any
    thread's, a register of any thread or a key where the core samples those, or zero. -/
def SState.sampleOf (s : SState) (hw : SHw) (k : Nat) : Src → Option Nat
  | .stale i => (s.stale[i]?).bind fun e =>
      if e.1 = some k ∧ e.2.2 = true ∧ hw.specBarrier = true then none else some e.2.1
  | .buf j p => if j = k ∨ hw.sampling = true then
      ((s.threads j).bind fun u => u.buf[p]?).map fun q => read64 (q.apply fun _ => 0) q.addr else none
  | .reg j r => if hw.sampling = true then (s.threads j).map fun u => u.reg r else none
  | .key a st => if hw.sampling = true then some (hw.keyOf a st) else none
  | .zero => some 0

/-- One step of S with the code `code`, the operating system `os` and the hardware `hw`: a thread executes an
    instruction, the oldest buffered store of a thread reaches memory, a thread makes a system call, which the
    operating system answers within its contract, a thread flushes a line to durable memory, or the cache writes
    a word back to durable memory by itself at any time (only eight aligned bytes reach durable memory at once,
    the power-fail atomicity every vendor guarantees, so a line may tear); and, where the hardware does so, the machine crashes
    (every thread, buffer and cached value is lost, the persistent memory falls back to its durable contents and all other memory to zero, and the program
    starts again), a fault sets a byte, or a fault of the processor sets a register. A store buffer holds at most
    the hardware's depth. -/

inductive SStep (code : Nat → Option SInstr) (os : Os) (hw : SHw) : SState → SEv → SState → Prop where
  | exec {s : SState} {k : Nat} {t t' : Thread} {i : SInstr} {m' : Bytes} :
      s.threads k = some t → t.done = false → code t.rip = some i → Exec hw s.starts s.mem t i t' m' →
      (∀ n, hw.bufLimit = some n → t'.buf.length ≤ n + 1) →
      SStep code os hw s (.exec k t.rip) ⟨fun j => if j = k then some t' else s.threads j, m', s.durable,
        (match i with
        | .xchg o _ | .cmpxchg o _ => (some k, read64 s.mem (t.addr o), false) :: s.stale
        | .lfence | .mfence => s.stale.map fun e => if e.1 = some k then (e.1, e.2.1, true) else e
        | _ => s.stale), s.starts⟩
  | drain {s : SState} {k : Nat} {t : Thread} {p : Pending} {rest : List Pending} :
      s.threads k = some t → t.buf = p :: rest →
      SStep code os hw s (.drain k p)
        ⟨fun j => if j = k then some { t with buf := rest } else s.threads j, p.apply s.mem, s.durable,
          (some k, read64 s.mem p.addr, false) :: s.stale, s.starts⟩
  | call {s : SState} {k r : Nat} {t : Thread} {ps : List Pending} :
      s.threads k = some t → t.done = false → code t.rip = some .syscall →
      ((os.spawn (t.reg .rax) t.args).isSome → t.buf = [] ∧
        ∀ j, (s.threads j).isNone → (∀ j', j' < j → (s.threads j').isSome) → r = j) →
      (∀ j u, os.stops (t.reg .rax) t.args = some j → j ≠ k → s.threads j = some u → u.buf = []) →
      os.answer (t.reg .rax) t.args (t.view s.mem) r ps →
      SStep code os hw s (.call k (t.reg .rax) t.args r ps) (callState os hw s k t r ps)
  | flush {s : SState} {k : Nat} {t : Thread} {o : Mem} :
      s.threads k = some t → t.done = false → code t.rip = some (.clflush o) → t.buf = [] →
      SStep code os hw s (.flush k (t.addr o))
        ⟨fun j => if j = k then some t.next else s.threads j, s.mem,
          fun x => if t.addr o / 64 * 64 ≤ x ∧ x < t.addr o / 64 * 64 + 64 ∧ os.persistent x = true then s.mem x
            else s.durable x, s.stale, s.starts⟩
  | evict {s : SState} {w : Nat} :
      SStep code os hw s (.evict w)
        ⟨s.threads, s.mem, fun x => if w * 8 ≤ x ∧ x < w * 8 + 8 ∧ os.persistent x = true then s.mem x
          else s.durable x, s.stale, s.starts⟩
  | crash {s : SState} :
      hw.crashes = true → SStep code os hw s .crash
        ⟨fun j => if j = 0 then some (Thread.start (os.restartRegs (s.starts + 1)) (os.restartFlags (s.starts + 1)))
          else none, fun x => if os.persistent x then s.durable x else 0,
          s.durable, s.stale, s.starts + 1⟩
  | fault {s : SState} {a v : Nat} :
      hw.faults = true → SStep code os hw s (.fault a v)
        ⟨s.threads, setByte s.mem a v, if os.persistent a then setByte s.durable a v else s.durable,
          (none, read64 s.mem (a / 8 * 8), false) :: s.stale, s.starts⟩
  | glitch {s : SState} {k : Nat} {t : Thread} {r : GReg} {v : Nat} :
      hw.cpuFaults = true → s.threads k = some t →
      SStep code os hw s (.glitch k r v) ⟨fun j => if j = k then some (t.set r v) else s.threads j, s.mem, s.durable, s.stale, s.starts⟩
  | spec {s : SState} {k : Nat} {t : Thread} {sc : List SpecStep} {obs : List (Nat × Nat × Nat)} :
      s.threads k = some t → t.done = false → Transient code hw (s.sampleOf hw k) s.starts t s.mem sc obs →
      SStep code os hw s (.spec k sc obs) s
  | outside {s : SState} {party a v : Nat} :
      SStep code os hw s (.outside party a v) ⟨s.threads, setByte s.mem a v, s.durable,
        (none, read64 s.mem (a / 8 * 8), false) :: s.stale, s.starts⟩
  | outsideRead {s : SState} {party a : Nat} : SStep code os hw s (.outsideRead party a) s

end Gabbro.Core.S
