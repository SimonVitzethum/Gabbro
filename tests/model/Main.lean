import Attacker

/-
  Reads test records, one per line in blank-separated words, and answers each with one line.

    litmus NAME THREADS (COUNT instr*)*                     the outcomes S allows, final registers of each thread
    isa ID instr PRE POST                                   whether S takes PRE to POST by the instruction
    attack ID PRE POST                                      the steps of the attacker of S that explain the change
    read ID ADDR VALUE PRE                                  whether the attacker of S reads this value there
    crash ID PRE POST                                       whether a crash of S leaves the memory of POST

  An instruction is an opcode and three numbers, a state `rip flags r0..r15 n (addr value durable)*`.
-/

namespace Gabbro.Tests
open Gabbro.Core.S

def regs : List GReg :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
def greg (n : Nat) : GReg := regs.getD n .rax
def alus : List AluOp := [.add, .sub, .and, .or, .xor, .imul]
def conds : List Cond := [.e, .ne, .b, .ae, .l, .ge]

abbrev P := StateT (List String) (Except String)
def tok : P String := do
  match ← get with
  | [] => throw "record ends early"
  | t :: ts => set ts; return t
def num : P Nat := do
  let t ← tok
  match t.toNat? with
  | some n => return n
  | none => throw s!"not a number: {t}"
def many {α : Type} (p : P α) : Nat → P (List α)
  | 0 => return []
  | n + 1 => return (← p) :: (← many p n)

def instr : P SInstr := do
  let o ← tok; let a ← num; let b ← num; let c ← num
  match o with
  | "movi" => return .movRI (greg a) b
  | "mov" => return .movRR (greg a) (greg b)
  | "load" => return .load (greg a) ⟨greg b, c⟩
  | "store" => return .store ⟨greg b, c⟩ (greg a)
  | "alu" => return .alu (alus.getD a .add) (greg b) (greg c)
  | "div" => return .div (greg a)
  | "cmp" => return .cmp (greg a) (greg b)
  | "jmp" => return .jmp a
  | "jcc" => return .jcc (conds.getD a .e) b
  | "xchg" => return .xchg ⟨greg b, c⟩ (greg a)
  | "cmpxchg" => return .cmpxchg ⟨greg b, c⟩ (greg a)
  | "mfence" => return .mfence
  | "lfence" => return .lfence
  | "setcc" => return .setcc (greg a) (conds.getD b .e)
  | _ => throw s!"unknown instruction {o}"

structure Obs where
  rip : Nat
  flags : Nat
  reg : List Nat
  mem : List (Nat × Nat × Nat)
def obs : P Obs := do
  let rip ← num; let flags ← num; let reg ← many num 16; let n ← num
  return ⟨rip, flags, reg, ← many (do return (← num, ← num, ← num)) n⟩

def look (l : List (Nat × Nat)) (a : Nat) : Nat := ((l.find? fun p => p.1 == a).map (·.2)).getD 0
def regIx (r : GReg) : Nat := (regs.findIdx? (· == r)).getD 0

def Obs.state (o : Obs) : SState where
  threads := fun j => if j = 0 then some ⟨o.rip, fun r => o.reg.getD (regIx r) 0, flagsOfNat o.flags, [], false, 0,
    false⟩ else none
  mem := look (o.mem.map fun x => (x.1, x.2.1))
  durable := look (o.mem.map fun x => (x.1, x.2.2))

/-- What the state differs in from an observation. -/
def diff (s : SState) (o : Obs) : List String :=
  match s.threads 0 with
  | none => ["thread"]
  | some t =>
    (if t.rip = o.rip then [] else [s!"rip:{t.rip}"]) ++
    (if t.flags.rflagsWord = (flagsOfNat o.flags).rflagsWord then [] else [s!"flags:{t.flags.rflagsWord}"]) ++
    ((List.range 16).filterMap fun i => if t.reg (greg i) = o.reg.getD i 0 then none else
      some s!"r{i}:{t.reg (greg i)}") ++
    o.mem.filterMap fun x => if s.mem x.1 % 256 = x.2.1 ∧ s.durable x.1 = x.2.2 then none else some s!"byte:{x.1}"

/-- Every buffered store reaches memory. -/
def drains : Nat → SState → SState
  | 0, s => s
  | n + 1, s => match stepDrain s 0 with
    | some s' => drains n s'
    | none => s

/-- An operating system all of whose memory is persistent, so that every durable byte may change. -/
def osOpen : Os where
  answer := fun _ _ _ _ _ _ _ => True
  spawn := fun _ _ _ => none
  exits := fun _ => false
  persistent := fun _ => true
  startRegs := fun _ => 0
  startFlags := flagsOfNat 0
  spawnRegs := fun _ _ _ _ _ => 0
  spawnFlags := fun _ _ _ f => f

/-- The cache writes the words back whose durable bytes the observation shows as memory holds them now. -/
def evicts (s : SState) (o : Obs) : SState :=
  (o.mem.filterMap fun x => if s.durable x.1 = x.2.2 then none else some (x.1 / 8)).eraseDups.foldl
    (fun s w => (attack osOpen hwOpen s (.evict w)).getD s) s

def isa : P String := do
  let id ← tok; let i ← instr; let pre ← obs; let post ← obs
  let u := (0, 0, flagsOfNat post.flags)
  match stepExec (fun a => if a = pre.rip then some i else none) hwOpen pre.state 0 u with
  | none => return s!"isa {id} DIFFERS no step"
  | some s => match diff (evicts (drains 4 s) post) post with
    | [] => return s!"isa {id} ok"
    | d => return s!"isa {id} DIFFERS {" ".intercalate d}"

def Attack.name : Attack → String
  | .undWrite .. => "undWrite" | .undSet .. => "undSet" | .undRip .. => "undRip"
  | .undFlagsSet .. => "undFlagsSet" | .undRead .. => "undRead" | .evictTorn .. => "evictTorn"
  | .crash => "crash" | .aliasPage .. => "aliasPage" | .evict .. => "evict"

/-- The steps that make the change: durable bytes by a write that is evicted, then memory, then the registers. -/
def explain (pre post : Obs) : List Attack :=
  let both := pre.mem.zip post.mem
  (both.flatMap fun (x, y) => if x.2.2 = y.2.2 then [] else
      [.undWrite y.1 y.2.2, .evictTorn (y.1 / 8) (2 ^ (y.1 % 8)), .undWrite y.1 x.2.1]) ++
    (both.flatMap fun (x, y) => if x.2.1 = y.2.1 then [] else [.undWrite y.1 y.2.1]) ++
    ((List.range 16).flatMap fun i => if pre.reg.getD i 0 = post.reg.getD i 0 then [] else
      [.undSet 0 (greg i) (post.reg.getD i 0)]) ++
    (if pre.flags = post.flags then [] else [.undFlagsSet 0 post.flags]) ++
    (if pre.rip = post.rip then [] else [.undRip 0 post.rip])

def attackCmd : P String := do
  let id ← tok; let pre ← obs; let post ← obs
  let steps := explain pre post
  match steps.foldlM (attack osOpen hwOpen) pre.state with
  | none => return s!"attack {id} UNEXPLAINED no step"
  | some s => match diff s post with
    | [] =>
      let names := (steps.map fun a => s!"{a.name}/{",".intercalate ((gate (a.event s)).map toString)}").eraseDups
      return s!"attack {id} ok {" ".intercalate names}"
    | d => return s!"attack {id} UNEXPLAINED {" ".intercalate d}"

def readCmd : P String := do
  let id ← tok; let a ← num; let v ← num; let pre ← obs
  match attack osOpen hwOpen pre.state (.undRead a) with
  | some s => return if s.mem a = v then s!"read {id} ok undRead/24" else s!"read {id} UNEXPLAINED {s.mem a}"
  | none => return s!"read {id} UNEXPLAINED no step"

/-- A crash where the bytes from `2 ^ 32` on are persistent: those must be as S leaves them, a volatile byte that is
    not cleared is named. -/
def crashCmd : P String := do
  let id ← tok; let pre ← obs; let post ← obs
  match attack { osOpen with persistent := fun a => decide (2 ^ 32 ≤ a) } hwOpen pre.state .crash with
  | none => return s!"crash {id} UNEXPLAINED no step"
  | some s =>
    let bad := post.mem.filter fun x => ¬ (s.mem x.1 % 256 = x.2.1 ∧ s.durable x.1 = x.2.2)
    if bad.any fun x => decide (2 ^ 32 ≤ x.1) then return s!"crash {id} UNEXPLAINED persistent bytes"
    return s!"crash {id} ok crash/8{if bad.isEmpty then "" else " volatile-kept"}"

/-- A litmus program: each thread at its own block of code addresses, all registers zero. -/
def litmus : P String := do
  let id ← tok; let n ← num
  let ts ← many (do many instr (← num)) n
  let code := fun a => (ts.getD (a / 100) [])[a % 100]?
  let s₀ : SState :=
    { threads := fun j => if j < n then some ⟨100 * j, fun _ => 0, flagsOfNat 0, [], false, 100 * j, false⟩
        else none, mem := fun _ => 0, durable := fun _ => 0 }
  let used := [0, 1, 2, 3]
  let cells := (List.range 4).map (4096 + 64 * ·)
  let key := fun (s : SState) => ((List.range n).map fun j => match s.threads j with
    | some t => (t.rip, t.flags.rflagsWord, used.map fun r => t.reg (greg r), t.buf.map fun (p : Pending) => (p.addr, p.bytes))
    | none => (0, 0, [], []), cells.map (read64 s.mem))
  let ends := finals key code { hwOpen with noUndeclaredAccess := true } n 64 [s₀]
  let out := ends.map fun s => ",".intercalate (((List.range n).flatMap fun j => match s.threads j with
    | some t => used.map fun r => toString (t.reg (greg r))
    | none => []) ++ cells.map fun a => toString (read64 s.mem a))
  return s!"litmus {id} {" ".intercalate out.eraseDups}"

partial def loop (h : IO.FS.Stream) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then return
  match (l.splitOn " ").map (fun s => (s.trimAscii).toString) |>.filter (· ≠ "") with
  | [] => pure ()
  | c :: ws =>
    let p := match c with
      | "isa" => isa | "attack" => attackCmd | "read" => readCmd | "crash" => crashCmd | "litmus" => litmus | _ => throw s!"unknown record {c}"
    match p ws with
    | .ok (r, _) => IO.println r
    | .error e => IO.println s!"error {e}"
  loop h

end Gabbro.Tests

def main : IO Unit := do Gabbro.Tests.loop (← IO.getStdin)
