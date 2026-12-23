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
  p.domains.map Prod.fst ++ p.parties ++ p.links.map Link.name ++ [p.entry]

/-- The declarations as the statements need them. -/
def Prog.decls (p : Prog) : Decls where
  usesMemory := p.usesMemory
  memory := (p.domains.map Prod.snd).headD 0
  channels := (p.links.filter fun l => !l.isQuestion).map Link.name
  questions := (p.links.filter fun l => l.isQuestion).map Link.name
  others := p.domains.map Prod.fst ++ p.parties ++ [p.entry]
  own := ownNames

/-- The refusal of the name `x` that is none of those asked for. -/
def Prog.notOne (p : Prog) (x : Name) : Refusal :=
  if p.given.contains x then .typeMismatch else .nameUnknown

/-- The declarations are in order. -/
def Prog.header (p : Prog) : Res Unit := do
  need (p.given.all fun x => !ownNames.contains x) .nameShadowed
  need (decide p.given.Nodup) .nameTwice
  need (p.domains.length == 1 && !p.parties.isEmpty) .notInModel
  need ((p.domains.map Prod.fst).contains p.home) (p.notOne p.home)
  p.links.forM fun l => need (p.parties.contains l.party) (p.notOne l.party)
  need (p.parties.all (p.links.map Link.party).contains) .declarationUnused
  need ((p.links.map Link.name).all p.body.exchanges.contains) .declarationUnused
  need (decide p.body.asked.Nodup && p.body.placesOk false) .notInModel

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

/-- The `memory` the whole program needs if it needs `m` at its first `n` allocations: with that much the checker goes
    on to the next allocation without room, at most once for each. -/
def Prog.needs (p : Prog) : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m => match p.body.check { p.decls with memory := m } .start with
    | .error (.memoryNeeded m') => p.needs n m'
    | _ => m

/-- What the checker of the body says; where the `memory` is too small it names what the whole program needs. -/
def Prog.ways (p : Prog) : Res (List Place) :=
  match p.body.check p.decls .start with
  | .error (.memoryNeeded m) => .error (.memoryNeeded (p.needs p.body.allocs m))
  | r => r

/-- The program is in order; what the checker of a program decides. -/
def Prog.check (p : Prog) : Res Unit := do
  let ways ← p.ways
  need (ways.all fun w => w.vars.all fun s => !s.living) .valueLeaked
  p.header

end Gabbro.Core.Lang.M0a
