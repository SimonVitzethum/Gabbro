/-
  File:      stage0/Stage0/Senke/Bild/Lauf.lean
  Subject:   Prefixes of an image run (image theorem, piece T1). The correctness theorems of Stage 0 are
             existential: from a state, SOME run reaches the outcome (`Star`). A run of the image answers system
             calls through the kernel relation and floating requests through the CPU relation, so it is not unique
             in general. A step whose request tree is answered by the memory alone (`RunM`) is unique
             (`RunM.det`). Hence a run of memory-only steps (`StarM`) that starts where an existential run starts
             either is still in front of that run's end or has passed it (`StarM.weiche`), and it never steps past
             a system call (`StarM.vor_halt`). This is what lets a big-step outcome speak about every prefix.
-/
module
public import Runner.IR.Seq
@[expose] public section

namespace Gabbro.Stage0.Senke.BildLauf

open Runner Runner.IR

variable [Kern]

/-- Keep the same floating contracts while withholding host responses
    from a local reference execution. -/
def _root_.Runner.IR.Kern.withoutSyscalls (kernel : Kern) : Kern :=
  { kernel with ans := fun _ _ _ _ => False }

/-- A request tree answered by the memory alone: no system call, no floating request. -/
inductive RunM : Res T → Mem → T → Mem → Prop
  | next {t : T} {m : Mem} : RunM (.next t) m t m
  | ask {o : Op} {k : Ans → Res T} {m m' m'' : Mem} {a : Ans} {t : T} :
      memAns m o = some (a, m') → RunM (k a) m' t m'' → RunM (.ask o k) m t m''

/-- A memory-only run is a run. -/
theorem RunM.run {r : Res T} {m m1 : Mem} {t : T} (h : RunM r m t m1) : Run r m t m1 := by
  induction h with
  | next => exact .next
  | ask ho _ ih => exact .ask ho ih

theorem RunM.read8 {address : W} {value : B} {before after : Mem} {resume : W → Res T} {target : T}
    (read : before.rd8 address = some value) (tail : RunM (resume (value.setWidth 64)) before target after) :
    RunM (rd8 address resume) before target after := by
  refine .ask (a := some (value.setWidth 64, 0)) (m' := before) (by simp [memAns, read]) ?_
  simpa only [opt_some, BitVec.setWidth_setWidth_of_le value (k := 8) (l := 64) (by decide),
    BitVec.setWidth_eq] using tail

theorem RunM.read32 {address : W} {value : BitVec 32} {before after : Mem}
    {resume : BitVec 32 → Res T} {target : T}
    (read : before.rd32 address = some value) (tail : RunM (resume value) before target after) :
    RunM (rd32 address resume) before target after := by
  refine .ask (a := some (value.setWidth 64, 0)) (m' := before) (by simp [memAns, read]) ?_
  simpa only [opt_some, BitVec.setWidth_setWidth_of_le value (k := 32) (l := 64) (by decide),
    BitVec.setWidth_eq] using tail

theorem RunM.read64 {address value : W} {before after : Mem} {resume : W → Res T} {target : T}
    (read : before.rd64 address = some value) (tail : RunM (resume value) before target after) :
    RunM (rd64 address resume) before target after :=
  .ask (a := some (value, 0)) (m' := before) (by simp [memAns, read]) tail

theorem RunM.write64 {address word : W} {before after : Mem} {target : T}
    (write : before.wr64 address word = some after) :
    RunM (wr64 address word target) before target after :=
  .ask (a := some (0, 0)) (m' := after) (by simp [memAns, write]) .next

theorem RunM.fetch {entry target : T} {before after : Mem} {opcode : Nat} {a b c : BitVec 32}
    (instruction : InsAt before entry.pc opcode a b c) (small : opcode < 256)
    (tail : RunM (op opcode entry) before target after) : RunM (step entry) before target after := by
  refine RunM.read8 instruction.op ?_
  have exactOpcode : ((BitVec.ofNat 8 opcode).setWidth 64).toNat = opcode := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [exactOpcode]
  exact tail

/-- Materializing an immediate uses only the instruction and slot permissions. -/
theorem RunM.constant {entry : T} {before after : Mem} {dest value pad : BitVec 32}
    (instruction : InsAt before entry.pc 1 dest value pad)
    (written : before.wr64 (slot entry.fp (sx dest)) (sx value) = some after) :
    RunM (step entry) before (nxt entry) after := by
  apply RunM.fetch instruction (by decide)
  change RunM (f2 entry (ret1 entry)) before (nxt entry) after
  unfold f2 ret1 f1
  exact RunM.read32 instruction.f2 (RunM.read32 instruction.f1 (RunM.write64 written))

/-- A binary slot instruction has a memory-only execution through its result store. -/
theorem RunM.binary {entry : T} {before after : Mem} {opcode : Nat} {dest left right : BitVec 32}
    {g : W → W → Option W} {a b result : W}
    (instruction : InsAt before entry.pc opcode dest left right) (small : opcode < 256)
    (operation : op opcode = bin g)
    (readLeft : before.rd64 (slot entry.fp (sx left)) = some a)
    (readRight : before.rd64 (slot entry.fp (sx right)) = some b)
    (evaluated : g a b = some result)
    (written : before.wr64 (slot entry.fp (sx dest)) result = some after) :
    RunM (step entry) before (nxt entry) after := by
  apply RunM.fetch instruction small
  rw [operation]
  unfold bin ld f2 f3
  refine RunM.read32 instruction.f2
    (RunM.read64 readLeft (RunM.read32 instruction.f3 (RunM.read64 readRight ?_)))
  simp only [evaluated, opt_some, ret1, f1]
  exact RunM.read32 instruction.f1 (RunM.write64 written)

/-- A conditional branch reads its operand and leaves memory intact. -/
theorem RunM.branch {entry : T} {memory : Mem} {operand offset pad : BitVec 32} {word : W}
    (instruction : InsAt memory entry.pc 19 operand offset pad)
    (read : memory.rd64 (slot entry.fp (sx operand)) = some word) :
    RunM (step entry) memory (if word = 0 then ⟨entry.pc + sx offset, entry.fp⟩ else nxt entry) memory := by
  apply RunM.fetch instruction (by decide)
  simp only [op]
  refine RunM.read32 instruction.f1 ?_
  simp only [ld]
  refine RunM.read64 read ?_
  by_cases zero : word = 0
  · simp only [zero, ↓reduceIte]
    exact RunM.read32 instruction.f2 .next
  · simp only [zero, ↓reduceIte]
    exact .next

/-- **A memory-only step is the only step**: every run of the same request tree from the same memory ends in the
    same state and memory. -/
theorem RunM.det {r : Res T} {m m1 : Mem} {t : T} (h : RunM r m t m1) :
    ∀ {t' : T} {m2 : Mem}, Run r m t' m2 → t' = t ∧ m2 = m1 := by
  induction h with
  | next =>
    intro t' m2 h'
    cases h'
    exact ⟨rfl, rfl⟩
  | ask ho _ ih =>
    intro t' m2 h'
    cases h' with
    | ask ho' hk' =>
      rw [ho] at ho'
      simp only [Option.some.injEq, Prod.mk.injEq] at ho'
      obtain ⟨rfl, rfl⟩ := ho'
      exact ih hk'
    | sys _ _ => simp only [memAns, reduceCtorEq] at ho
    | fp _ _ => simp only [memAns, reduceCtorEq] at ho

/-- A memory-only step never reaches a system call. -/
theorem RunM.nicht_runTo {r : Res T} {m m1 : Mem} {t : T} (h : RunM r m t m1) :
    ∀ {q : Req}, RunTo r m q → False := by
  induction h with
  | next =>
    intro q hq
    cases hq
  | ask ho _ ih =>
    intro q hq
    cases hq with
    | sys => simp only [memAns, reduceCtorEq] at ho
    | ask ho' hk =>
      rw [ho] at ho'
      simp only [Option.some.injEq, Prod.mk.injEq] at ho'
      obtain ⟨rfl, rfl⟩ := ho'
      exact ih hk
    | fp _ _ => simp only [memAns, reduceCtorEq] at ho

/-- `n` instructions, each answered by the memory alone. -/
inductive StarM : Nat → T → Mem → T → Mem → Prop
  | refl (t : T) (m : Mem) : StarM 0 t m t m
  | next {n : Nat} {t t' t'' : T} {m m' m'' : Mem} :
      RunM (step t) m t' m' → StarM n t' m' t'' m'' → StarM (n + 1) t m t'' m''

theorem StarM.star {n : Nat} {t t' : T} {m m' : Mem} (h : StarM n t m t' m') : Star t m t' m' := by
  induction h with
  | refl => exact .refl _ _
  | next hs _ ih => exact .next hs.run ih

theorem StarM.trans {n k : Nat} {entry middle finish : T} {before next after : Mem}
    (first : StarM n entry before middle next) (last : StarM k middle next finish after) :
    StarM (n + k) entry before finish after := by
  induction first with
  | refl => simpa only [Nat.zero_add] using last
  | @next n _ _ _ _ _ _ instruction _ ih =>
    rw [show n + 1 + k = n + k + 1 by omega]
    exact .next instruction (ih last)

/-- **The fork**: a memory-only run of `n` steps from where some run starts is either still in front of that run's
    end (the end is reachable from it) or has passed the end (it continues the end by memory-only steps). -/
theorem StarM.weiche {n : Nat} {t t1 : T} {m m1 : Mem} (h : StarM n t m t1 m1) :
    ∀ {t2 : T} {m2 : Mem}, Star t m t2 m2 → Star t1 m1 t2 m2 ∨ ∃ k, StarM k t2 m2 t1 m1 := by
  induction h with
  | refl => intro t2 m2 h'; exact Or.inl h'
  | next hs hrest ih =>
    intro t2 m2 h'
    cases h' with
    | refl => exact Or.inr ⟨_, StarM.next hs hrest⟩
    | next hr hrest' =>
      obtain ⟨rfl, rfl⟩ := hs.det hr
      exact ih hrest'

/-- A memory-only run from a state that asks the kernel stays there. -/
theorem StarM.halt {n : Nat} {t t1 : T} {m m1 : Mem} {q : Req} (h : StarM n t m t1 m1) (hq : StopAt t m q) :
    t1 = t ∧ m1 = m := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | next hs _ => exact (hs.nicht_runTo hq).elim

/-- **A memory-only run never passes a stop**: from where a run reaches a system call, every memory-only prefix
    lies in front of it. -/
theorem StarM.vor_halt {n : Nat} {t t1 ts : T} {m m1 ms : Mem} {q : Req} (h : StarM n t m t1 m1)
    (hs : Star t m ts ms) (hq : StopAt ts ms q) : Star t1 m1 ts ms := by
  rcases h.weiche hs with h1 | ⟨k, hk⟩
  · exact h1
  · obtain ⟨rfl, rfl⟩ := hk.halt hq
    exact .refl _ _

/-- Counted reference instructions in the Lean IR. This index counts
    completed instructions even when a reference receives a floating
    answer. It is used in proofs and is absent from the emitted image. -/
inductive IRReference : Nat → T → Mem → T → Mem → Prop
  | start (pointer : T) (memory : Mem) : IRReference 0 pointer memory pointer memory
  | extend {n : Nat} {entry mid finish : T} {before next after : Mem} :
      Run (step entry) before mid next → IRReference n mid next finish after →
      IRReference (n + 1) entry before finish after

theorem IRReference.of_star {entry finish : T} {before after : Mem}
    (run : Star entry before finish after) :
    ∃ count, IRReference count entry before finish after := by
  induction run with
  | refl => exact ⟨0, .start _ _⟩
  | next first _ ih =>
    obtain ⟨count, tail⟩ := ih
    exact ⟨count + 1, .extend first tail⟩

theorem IRReference.of_memory {count : Nat} {entry finish : T} {before after : Mem}
    (run : StarM count entry before finish after) : IRReference count entry before finish after := by
  induction run with
  | refl => exact .start _ _
  | next step _ remaining => exact .extend step.run remaining

/-- Consecutive verified regions compose at their exact instruction
    pointer and memory, including internal native answers. -/
theorem IRReference.append {first second : Nat} {entry middle target : T} {before atMiddle finish : Mem}
    (initial : IRReference first entry before middle atMiddle)
    (suffix : IRReference second middle atMiddle target finish) :
    IRReference (first + second) entry before target finish := by
  induction initial with
  | start => simpa only [Nat.zero_add] using suffix
  | extend instruction _ ih =>
    simpa only [Nat.succ_add] using IRReference.extend instruction (ih suffix)

/-- An arbitrary memory-only prefix consumes that many reference
    instructions with identical intermediate memories. The remaining
    reference is valid even if it is about to ask for a floating answer. -/
theorem StarM.consume_reference {taken count : Nat} {entry middle finish : T}
    {before current after : Mem} (part : StarM taken entry before middle current) :
    IRReference count entry before finish after → taken ≤ count →
    IRReference (count - taken) middle current finish after := by
  induction part generalizing count with
  | refl =>
    intro reference _
    simpa only [Nat.sub_zero] using reference
  | next head _ tail =>
    intro reference within
    cases reference with
    | start => exact (Nat.not_succ_le_zero _ within).elim
    | extend first remaining =>
      obtain ⟨rfl, rfl⟩ := head.det first
      simpa only [Nat.succ_sub_succ_eq_sub] using tail remaining (Nat.le_of_succ_le_succ within)

/-- Every longer actual memory run has an exact cut at the reference
    length. Both parts use the original Lean IR semantics. -/
theorem StarM.cut {count : Nat} {entry finish : T} {before after : Mem}
    (actual : StarM count entry before finish after) :
    ∀ used, used ≤ count →
      ∃ (pointer : T) (memory : Mem), StarM used entry before pointer memory ∧
        StarM (count - used) pointer memory finish after := by
  induction actual with
  | refl =>
    intro used within
    have empty := Nat.eq_zero_of_le_zero within
    subst used
    exact ⟨_, _, .refl _ _, .refl _ _⟩
  | next executed remaining ih =>
    intro used within
    cases used with
    | zero => exact ⟨_, _, .refl _ _, .next executed remaining⟩
    | succ used =>
      obtain ⟨pointer, memory, head, tail⟩ := ih used (Nat.le_of_succ_le_succ within)
      exact ⟨pointer, memory, .next executed head, by simpa only [Nat.succ_sub_succ_eq_sub] using tail⟩

end Gabbro.Stage0.Senke.BildLauf

namespace Gabbro.Stage0.Senke.BildMehr

open Runner Runner.IR

/-- A request tree answered by the memory alone, part of the way: from `r` at `m` to the rest `r'` at `m'`. -/
inductive RunP : Res T → Mem → Res T → Mem → Prop
  | refl (r : Res T) (m : Mem) : RunP r m r m
  | ask {o : Op} {k : Ans → Res T} {m m' m'' : Mem} {a : Ans} {r : Res T} :
      memAns m o = some (a, m') → RunP (k a) m' r m'' → RunP (.ask o k) m r m''

theorem RunP.read8 {before after : Mem} {address : W} {byte : B}
    {resume : W → Res T} {finish : Res T} (read : before.rd8 address = some byte)
    (tail : RunP (resume (byte.setWidth 64)) before finish after) :
    RunP (rd8 address resume) before finish after := by
  refine .ask (a := some (byte.setWidth 64, 0)) (m' := before) (by simp [memAns, read]) ?_
  simpa only [opt_some, BitVec.setWidth_setWidth_of_le byte (k := 8) (l := 64) (by decide),
    BitVec.setWidth_eq] using tail

theorem RunP.read32 {before after : Mem} {address : W} {word : BitVec 32}
    {resume : BitVec 32 → Res T} {finish : Res T} (read : before.rd32 address = some word)
    (tail : RunP (resume word) before finish after) :
    RunP (rd32 address resume) before finish after := by
  refine .ask (a := some (word.setWidth 64, 0)) (m' := before) (by simp [memAns, read]) ?_
  simpa only [opt_some, BitVec.setWidth_setWidth_of_le word (k := 32) (l := 64) (by decide),
    BitVec.setWidth_eq] using tail

theorem RunP.read64 {before after : Mem} {address word : W}
    {resume : W → Res T} {finish : Res T} (read : before.rd64 address = some word)
    (tail : RunP (resume word) before finish after) :
    RunP (rd64 address resume) before finish after := by
  exact .ask (a := some (word, 0)) (m' := before) (by simp [memAns, read]) tail

/-- A pure memory prefix ending at a system request supplies a
    reference to that exact request without consulting the host. -/
theorem RunP.to_system [Kern] {control last : Res T} {before after : Mem}
    (executed : RunP control before last after) :
    ∀ {request : Req} {resume : Ans → Res T},
      last = .ask (.sys request) resume → RunTo control before request := by
  induction executed with
  | refl =>
    intro request resume ready
    rw [ready]
    exact .sys
  | ask response _ ih =>
    intro request resume ready
    exact .ask response (ih ready)

theorem RunP.before_run [Kern] {control boundary : Res T} {before middle after : Mem} {target : T}
    (executed : RunP control before boundary middle) (suffix : Run boundary middle target after) :
    Run control before target after := by
  induction executed with
  | refl => exact suffix
  | ask answered _ ih => exact .ask answered (ih suffix)

/-- Memory-only prefixes agree on the complete terminal control and
    memory when both reach an unserved system request. -/
theorem RunP.system_boundary {control active : Res T} {before after : Mem}
    (executed : RunP control before active after) :
    ∀ {observed expected : Req} {actualResume expectedResume : Ans → Res T} {reference : Mem},
      active = .ask (.sys observed) actualResume →
      RunP control before (.ask (.sys expected) expectedResume) reference →
      active = .ask (.sys expected) expectedResume ∧ after = reference := by
  induction executed with
  | refl =>
    intro observed expected actualResume expectedResume reference active compared
    rw [active] at compared
    cases compared with
    | refl => exact ⟨active, rfl⟩
    | ask impossible _ => cases impossible
  | ask answered _ ih =>
    intro observed expected actualResume expectedResume reference active compared
    cases compared with
    | refl => cases answered
    | ask other remaining =>
      rw [answered] at other
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj other)
      exact ih active remaining

/-- Decode the exact Linux-style system request from the encoded slots. -/
theorem RunP.system_instruction {pointer : T} {memory : Mem} {dest args pad : BitVec 32}
    (instruction : InsAt memory pointer.pc 23 dest args pad) {packet : Req}
    (number : memory.rd64 (slot pointer.fp (sx args)) = some packet.nr)
    (arg1 : memory.rd64 (slot pointer.fp (sx args) + 8) = some packet.a1)
    (arg2 : memory.rd64 (slot pointer.fp (sx args) + 16) = some packet.a2)
    (arg3 : memory.rd64 (slot pointer.fp (sx args) + 24) = some packet.a3)
    (arg4 : memory.rd64 (slot pointer.fp (sx args) + 32) = some packet.a4)
    (arg5 : memory.rd64 (slot pointer.fp (sx args) + 40) = some packet.a5)
    (arg6 : memory.rd64 (slot pointer.fp (sx args) + 48) = some packet.a6) :
    RunP (step pointer) memory (.ask (.sys packet) fun answer =>
      opt answer fun result => wr64 (slot pointer.fp (sx dest)) result.1 (nxt pointer)) memory := by
  unfold step
  refine RunP.read8 instruction.op ?_
  change RunP (op 23 pointer) memory _ memory
  simp only [op]
  refine RunP.read32 instruction.f1 (RunP.read32 instruction.f2 ?_)
  simp only [ld]
  refine RunP.read64 number (RunP.read64 arg1 (RunP.read64 arg2 ?_))
  refine RunP.read64 arg3 (RunP.read64 arg4 (RunP.read64 arg5 ?_))
  exact RunP.read64 arg6 (.refl _ _)

end Gabbro.Stage0.Senke.BildMehr
