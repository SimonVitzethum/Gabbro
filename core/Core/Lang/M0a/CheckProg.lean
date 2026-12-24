module

public import Core.Lang.M0a.CheckBody

/-
  The checker of a whole program: its declarations, its names, and its body from the start.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The names of `std.core`. -/
def coreNames : List String :=
  ["Apart", "Busy", "Empty", "Failed", "Fault", "Malformed", "NotStarted", "OutOfMemory", "Outside", "Overflow",
   "Quarantined", "Rejected", "Sequence", "Spent", "Stale", "Timeout", "Unsupported", "accelerator", "align_of",
   "appender", "atomic", "atomic_word", "be", "bf16", "bits_as", "block", "bool", "bytes_of", "channel", "cleared",
   "common", "convert", "copying", "costs_of", "decode", "decode_mut", "device", "device_address", "device_part",
   "domain", "driver", "durable", "durable_contents", "duration", "either", "ended", "erase", "executable",
   "execution", "f16", "f32", "f64", "f8", "f8_wide", "firmware_table", "floating", "flushed", "fma", "grid",
   "grid_id", "group", "group_id", "group_memory", "handle", "instant", "integer", "interrupt", "inverted", "isize",
   "key", "key_purpose", "lane", "lane_id", "lane_scope", "lent", "less_one", "level", "link", "lock_level",
   "lock_use", "locked", "memory", "messages", "never", "number", "offsets", "optional", "order", "outside_call",
   "own", "pages", "party", "pending", "per_context", "per_cpu", "per_cpu_copies", "pipeline", "plain", "platform",
   "policy", "pool", "precision", "protected", "protection", "provides", "published", "question", "rank", "register",
   "register_access", "register_value", "register_word", "retired", "reveal", "right", "rw_locked", "same_bits",
   "saturate", "scan_kind", "secret", "select", "session", "signed_pending", "signed_question", "size_of", "slot",
   "small", "space", "spin_locked", "started", "static_choice", "subgroup", "subgroup_id", "system_register",
   "tag_context", "traffic_keys", "unit", "units", "unwritten", "usage", "usize", "view", "wire", "workers",
   "wrap", "writer", "zeroable"]

/-- The names no text gives: those of `std.core` and the integer types. -/
def ownNames : List Name :=
  coreNames.map String.toList ++
    (List.range 128).flatMap fun n => [('i' :: Nat.toDigits 10 (n + 1)), ('u' :: Nat.toDigits 10 (n + 1))]

/-- The names the declarations and the entry give. -/
def Prog.given (p : Prog) : List Name :=
  p.domains.map Prod.fst ++ p.parties ++ p.links.map Link.name ++ [p.entry] ++ p.workers.map Worker.name ++
    p.locks.map LockDecl.name

/-- The declarations as the statements of a context need them that has the places of the locks `ls` and may have `m`
    words of memory. -/
def Prog.declsOf (p : Prog) (ls : List (LockDecl × Nat)) (m : Nat) : Decls where
  usesMemory := p.usesMemory
  memory := m
  channels := (p.links.filter fun l => !l.isQuestion).map Link.name
  questions := (p.links.filter fun l => l.isQuestion).map Link.name
  others := p.domains.map Prod.fst ++ p.parties ++ [p.entry] ++ p.locks.map LockDecl.name
  workers := p.workers.map Worker.name
  locks := ls.map fun l => (l.1.name, l.2)
  own := ownNames

/-- The refusal of the name `x` that is none of those asked for. -/
def Prog.notOne (p : Prog) (x : Name) : Refusal :=
  if p.given.contains x then .typeMismatch else .nameUnknown

/-- Each static variable names after `after` only those before it; `xs` are the names of those before the first. -/
def staticsOrdered : List Name → List Static → Bool
  | _, [] => true
  | xs, s :: l => s.after.all xs.contains && staticsOrdered (s.name :: xs) l

/-- Each lock names after `after` only locks before it and names of `xs`, those of the static variables. -/
def locksOrdered : List Name → List LockDecl → Bool
  | _, [] => true
  | xs, s :: l => s.after.all xs.contains && locksOrdered (s.name :: xs) l

/-- The declarations of the thin forms are in order: each is a static variable, a lock or a worker; the static variables
    rely on earlier ones, the locks on these and on earlier locks,
      and some context takes each lock; each worker is in the domain,
        and started at least once and at no more places than it may run at
    once. A handle stands for one context, so no two starts give the same name. Only the entry starts contexts. -/
def Prog.itemsOk (p : Prog) : Res Unit := do
  need (p.items.all fun i => i.static?.isSome || i.worker?.isSome || i.lock?.isSome) .notInModel
  need (staticsOrdered [] p.statics) .nameUnknown
  need (locksOrdered (p.statics.map Static.name) p.locks) .nameUnknown
  need (p.locks.all fun l => decide (l.value < wordBound)) .overflowPossible
  need (p.locks.all fun l => p.main.takes.contains l.name || p.crew.any fun b => b.takes.contains l.name)
    .declarationUnused
  p.workers.forM fun w => need ((p.domains.map Prod.fst).contains w.home) (p.notOne w.home)
  p.workers.forM fun w => need ((p.body.started.map Prod.snd).contains w.name) .declarationUnused
  p.workers.forM fun w => need (((p.body.started.map Prod.snd).count w.name) ≤ w.count) .budgetExceeded
  need (decide (p.links.map Link.name ++ p.locks.map LockDecl.name ++ p.body.started.map Prod.fst).Nodup) .nameTwice
  need (p.crew.all fun b => b.started.isEmpty) .notInModel

/-- The body of every context of the program has the property. -/
def Prog.crewAll (p : Prog) (f : Body → Bool) : Bool := f p.main && p.crew.all f

/-- The channels and questions some context of the program uses. -/
def Prog.used (p : Prog) : List Name := p.main.exchanges ++ p.crew.flatMap Body.exchanges

/-- The declarations are in order. -/
def Prog.header (p : Prog) : Res Unit := do
  need (p.given.all fun x => !ownNames.contains x) .nameShadowed
  need (decide p.given.Nodup) .nameTwice
  need (p.domains.length == 1 && !p.parties.isEmpty) .notInModel
  need ((p.domains.map Prod.fst).contains p.home) (p.notOne p.home)
  p.links.forM fun l => need (p.parties.contains l.party) (p.notOne l.party)
  need (p.parties.all (p.links.map Link.party).contains) .declarationUnused
  need ((p.links.map Link.name).all p.used.contains) .declarationUnused
  need (p.crewAll fun b => decide b.asked.Nodup && b.placesOk false) .notInModel
  p.itemsOk

/-- The place at the entry. -/
def Place.start : Place := ⟨.start, [], []⟩

/-- The number of allocations in a block. -/
def Body.allocs : Body → Nat
  | .done | .ret => 0
  | .letNum _ _ _ _ k | .setNum _ _ k | .letLoad _ _ _ _ k | .setLoad _ _ _ k | .store _ _ _ k | .free _ k
  | .send _ _ k | .ask _ _ _ k | .assert _ k => k.allocs
  | .alloc _ _ _ h k => h.allocs + k.allocs + 1
  | .poll _ _ _ _ b k | .ite _ b k | .loop _ _ _ b k => b.allocs + k.allocs
  | .alt _ t e k => t.allocs + e.allocs + k.allocs
  | .more _ _ _ _ b e k => b.allocs + e.allocs + k.allocs

/-- The memory the body `b` needs if it needs `m` words at its first `n` allocations: with that much the checker goes
    on to the next allocation without room, at most once for each. The context has the places of the locks `ls`. -/
def Prog.needs (p : Prog) (ls : List (LockDecl × Nat)) (b : Body) : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m => match b.check (p.declsOf ls m) .start with
    | .error (.memoryNeeded m') => p.needs ls b n m'
    | _ => m

/-- The `memory` of the domain. -/
def Prog.memory (p : Prog) : Nat := (p.domains.map Prod.snd).headD 0

/-- The words a context with the body `b` may take that the entry starts: as many as it needs. -/
def Prog.roomOf (p : Prog) (b : Body) : Nat := p.needs (p.heldBy b) b (b.allocs + 1) 0

/-- The words the contexts the entry starts may take together. -/
def Prog.crewRoom (p : Prog) : Nat := (p.crew.map p.roomOf).sum

/-- The declarations as the statements of the entry need them: it may take what the other contexts leave. -/
def Prog.decls (p : Prog) : Decls := p.declsOf p.latches (p.memory - p.crewRoom)

/-- What the checker of the entry says; where the `memory` is too small it names what the whole program needs. -/
def Prog.ways (p : Prog) : Res (List Place) :=
  match p.main.check p.decls .start with
  | .error (.memoryNeeded m) => .error (.memoryNeeded (p.needs p.latches p.main p.main.allocs m + p.crewRoom))
  | r => r

/-- No value lives at the end of any of the ways. -/
def noneLives (ways : List Place) : Bool := ways.all fun w => w.vars.all fun s => !s.living

/-- The body `b` of a context the entry starts is in order. -/
def Prog.checkCrew (p : Prog) (b : Body) : Res Unit := do
  let ways ← b.check (p.declsOf (p.heldBy b) (p.roomOf b)) .start
  need (noneLives ways) .valueLeaked

/-- The program is in order; what the checker of a program decides. -/
def Prog.check (p : Prog) : Res Unit := do
  let ways ← p.ways
  need (noneLives ways) .valueLeaked
  p.crew.forM p.checkCrew
  need (p.crewRoom ≤ p.memory) (.memoryNeeded p.crewRoom)
  p.header

end Gabbro.Core.Lang.M0a
