/-
  File:      stage0/Stage0/Senke/Bild/Mehr/Fuss.lean
  Subject:   Footprints of the threads and the shared memory (multi-thread image theorem, package MT1). Every live
             runner thread carries a `Solo`: its state `r`, its solo memory `m` (where its own run stands), the bytes
             `F` its current segment may touch and the bytes `Wr` it may write. `Verschmolzen m S`: each solo memory
             agrees with the shared memory `m` on its footprint, a thread writes inside its footprint, and what one
             thread may write no other thread may touch (code, the dispatch table and read-only data may lie in
             several footprints, they are in no write set). `verschmolzen_ask`: the memory answers a request of
             thread `i` that lies in its footprint (in its write set if it writes) in the shared memory as in `i`'s
             solo memory, and afterwards the shared memory and every thread's solo memory are related again; the
             shared memory changed inside `i`'s write set only.
-/
module
public import Stage0.Senke.Bild.Mehr.Lokal
public import Stage0.Senke.Bild.Mehr.Solo
@[expose] public section

namespace Gabbro.Stage0.Senke.BildMehr

open Gabbro.Stage0.Senke.BildLauf Runner Runner.IR

/-- What one runner thread carries. -/
structure Solo where
  r : Res T
  m : Mem
  F : W → Prop
  Wr : W → Prop

/-- Thread `i`'s entry replaced by `s`. -/
def setzeS (S : Nat → Option Solo) (i : Nat) (s : Solo) (j : Nat) : Option Solo := if j = i then some s else S j

theorem setzeS_self (S : Nat → Option Solo) (i : Nat) (s : Solo) : setzeS S i s i = some s := by
  show (if i = i then some s else S i) = some s
  exact if_pos rfl

theorem setzeS_ne (S : Nat → Option Solo) {i j : Nat} (s : Solo) (h : j ≠ i) : setzeS S i s j = S j := by
  show (if j = i then some s else S j) = S j
  exact if_neg h

/-- An entry after the replacement: the new one at `i`, the old one elsewhere. -/
theorem setzeS_fall {S : Nat → Option Solo} {i j : Nat} {s u : Solo} (h : setzeS S i s j = some u) :
    (j = i ∧ u = s) ∨ (j ≠ i ∧ S j = some u) := by
  by_cases hj : j = i
  · rw [hj, setzeS_self] at h
    exact Or.inl ⟨hj, (Option.some.inj h).symm⟩
  · rw [setzeS_ne S s hj] at h
    exact Or.inr ⟨hj, h⟩

/-- A replacement with the same footprint and write set: every entry has an old one with the same sets. -/
theorem setzeS_fuss {S : Nat → Option Solo} {i j : Nat} {s s' u : Solo} (hi : S i = some s) (hF : s'.F = s.F)
    (hW : s'.Wr = s.Wr) (h : setzeS S i s' j = some u) : ∃ u0, S j = some u0 ∧ u.F = u0.F ∧ u.Wr = u0.Wr := by
  rcases setzeS_fall h with ⟨rfl, rfl⟩ | ⟨_, h⟩
  · exact ⟨s, hi, hF, hW⟩
  · exact ⟨u, h, rfl, rfl⟩

/-- **The memory part of the relation.** -/
structure Verschmolzen (m : Mem) (S : Nat → Option Solo) : Prop where
  gleich : ∀ i s, S i = some s → GleichAuf s.F m s.m
  wrF : ∀ i s, S i = some s → ∀ y, s.Wr y → s.F y
  getrennt : ∀ i j s u, i ≠ j → S i = some s → S j = some u → ∀ y, s.Wr y → ¬ u.F y

/-- The request of a thread lies in its footprint, and in its write set if it writes: the step is not a lock or an
    atomic step (lock words and shared atomics lie in no thread's private footprint). -/
def ImFuss (s : Solo) : Prop :=
  ∀ o k, s.r = .ask o k → (∀ y, fussOp o y → s.F y) ∧ (schreibtOp o = true → ∀ y, fussOp o y → s.Wr y)

/-- Only answered requests must be local. The last control can be the
    first request whose shared effect must be published. -/
inductive ScopedRunP (allowed : Res T → Prop) : Res T → Mem → Res T → Mem → Prop where
  | refl (control : Res T) (memory : Mem) : ScopedRunP allowed control memory control memory
  | ask {op : Op} {resume : Ans → Res T} {answer : Ans} {before middle after : Mem} {endControl : Res T} :
      allowed (.ask op resume) → memAns before op = some (answer, middle) →
      ScopedRunP allowed (resume answer) middle endControl after →
      ScopedRunP allowed (.ask op resume) before endControl after

theorem ScopedRunP.run {allowed : Res T → Prop} {start current : Res T} {before after : Mem}
    (ran : ScopedRunP allowed start before current after) : RunP start before current after := by
  induction ran with
  | refl => exact .refl _ _
  | ask _ reply _ ih => exact .ask reply ih

theorem ScopedRunP.of_prefix {allowed : Res T → Prop} {start target : Res T} {before after : Mem}
    (run : RunP start before target after)
    (scope : ∀ {control memory}, RunP start before control memory → allowed control) :
    ScopedRunP allowed start before target after := by
  induction run with
  | refl => exact .refl _ _
  | ask replied _ ih => exact .ask (scope (.refl _ _)) replied (ih (fun rest => scope (.ask replied rest)))

theorem ScopedRunP.current {reads writes : W → Prop} {control : Res T} {target : T} {before after : Mem}
    (run : ScopedRunP (MemoryScopedControl reads writes) control before (.next target) after) :
    MemoryScopedControl reads writes control := by
  cases run with
  | refl => trivial
  | ask scope _ _ => exact scope

theorem ScopedRunP.read8 {allowed : Res T → Prop} {before after : Mem} {address : W}
    {byte : B} {resume : W → Res T} {finish : Res T}
    (inside : allowed (rd8 address resume)) (read : before.rd8 address = some byte)
    (tail : ScopedRunP allowed (resume (byte.setWidth 64)) before finish after) :
    ScopedRunP allowed (rd8 address resume) before finish after := by
  refine .ask (answer := some (byte.setWidth 64, 0)) (middle := before) inside (by simp [memAns, read]) ?_
  simpa only [opt_some, BitVec.setWidth_setWidth_of_le byte (k := 8) (l := 64) (by decide),
    BitVec.setWidth_eq] using tail

theorem ScopedRunP.read32 {allowed : Res T → Prop} {before after : Mem} {address : W}
    {word : BitVec 32} {resume : BitVec 32 → Res T} {finish : Res T}
    (inside : allowed (rd32 address resume)) (read : before.rd32 address = some word)
    (tail : ScopedRunP allowed (resume word) before finish after) :
    ScopedRunP allowed (rd32 address resume) before finish after := by
  refine .ask (answer := some (word.setWidth 64, 0)) (middle := before) inside (by simp [memAns, read]) ?_
  simpa only [opt_some, BitVec.setWidth_setWidth_of_le word (k := 32) (l := 64) (by decide),
    BitVec.setWidth_eq] using tail

theorem ScopedRunP.read64 {allowed : Res T → Prop} {before after : Mem} {address word : W}
    {resume : W → Res T} {finish : Res T}
    (inside : allowed (rd64 address resume)) (read : before.rd64 address = some word)
    (tail : ScopedRunP allowed (resume word) before finish after) :
    ScopedRunP allowed (rd64 address resume) before finish after :=
  .ask (answer := some (word, 0)) (middle := before) inside (by simp [memAns, read]) tail

/-- The immediate's own code and destination account for every request
    answered by its private execution. -/
theorem constantInstruction_scoped {pointer : T} {memory : Mem} {dest value pad : BitVec 32}
    {allowed : Res T → Prop}
    (instruction : InsAt memory pointer.pc 1 dest value pad)
    (writable : Mem.all memory.wr (slot pointer.fp (sx dest)) 8 = true)
    (opcode : ∀ resume, allowed (rd8 pointer.pc resume))
    (operand : ∀ offset : W, offset = 4 ∨ offset = 8 → ∀ resume, allowed (rd32 (pointer.pc + offset) resume))
    (store : ∀ resume, allowed (.ask (.wr (slot pointer.fp (sx dest)) (sx value)) resume)) :
    ScopedRunP allowed (step pointer) memory (.next (nxt pointer))
      (Mem.write memory (slot pointer.fp (sx dest)) 8 (sx value).toNat) := by
  unfold step
  refine ScopedRunP.read8 (opcode _) instruction.op ?_
  change ScopedRunP allowed (op 1 pointer) _ _ _
  simp only [op, f2, ret1, f1]
  refine ScopedRunP.read32 (operand 8 (.inr rfl) _) instruction.f2 ?_
  refine ScopedRunP.read32 (operand 4 (.inl rfl) _) instruction.f1 ?_
  unfold wr64
  refine .ask (answer := some (0, 0)) (store _) (by rw [memAns_wr, Mem.wr64_some writable]) ?_
  exact .refl _ _

/-- Local execution cannot consume the first request that is outside
    the scope of its segment. -/
theorem ScopedRunP.before_boundary {allowed : Res T → Prop} {start current : Res T} {before after : Mem}
    (ran : ScopedRunP allowed start before current after) :
    ∀ {boundary : Res T} {memory : Mem}, ScopedRunP allowed start before boundary memory →
      ¬ allowed boundary → ScopedRunP allowed current after boundary memory := by
  induction ran with
  | refl => exact fun exactPath _ => exactPath
  | ask allowedStep replied _ ih =>
    intro boundary memory reference outside
    cases reference with
    | refl => exact (outside allowedStep).elim
    | ask _ expected rest =>
      rw [replied] at expected
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj expected)
      exact ih rest outside

theorem ScopedRunP.at_boundary {allowed : Res T → Prop} {start current boundary : Res T}
    {before after memory : Mem} (ran : ScopedRunP allowed start before current after)
    (reference : ScopedRunP allowed start before boundary memory)
    (currentOutside : ¬ allowed current) (boundaryOutside : ¬ allowed boundary) :
    current = boundary ∧ after = memory := by
  cases ran.before_boundary reference boundaryOutside with
  | refl => exact ⟨rfl, rfl⟩
  | ask allowedStep => exact (currentOutside allowedStep).elim

theorem ScopedRunP.snoc {allowed : Res T → Prop} {start control : Res T} {before current : Mem}
    (ran : ScopedRunP allowed start before control current) :
    ∀ {request : Op} {resume : Ans → Res T}, control = .ask request resume →
      allowed (.ask request resume) → ∀ {answer : Ans} {after : Mem},
      memAns current request = some (answer, after) → ScopedRunP allowed start before (resume answer) after := by
  induction ran with
  | refl =>
    intro request resume same inside answer after answered
    cases same
    exact .ask inside answered (.refl _ _)
  | ask allowedStep reply _ ih =>
    intro request resume same inside answer after answered
    exact .ask allowedStep reply (ih same inside answered)

/-- All requests answered in each completed instruction lie in the
    issuing thread's scope. -/
inductive ScopedStarM (allowed : Res T → Prop) : Nat → T → Mem → T → Mem → Prop where
  | refl (pointer : T) (memory : Mem) : ScopedStarM allowed 0 pointer memory pointer memory
  | next {count : Nat} {start middle target : T} {before atMiddle after : Mem} :
      ScopedRunP allowed (step start) before (.next middle) atMiddle →
      ScopedStarM allowed count middle atMiddle target after →
      ScopedStarM allowed (count + 1) start before target after

theorem ScopedStarM.run [Kern] {allowed : Res T → Prop} {count : Nat} {start target : T} {before after : Mem}
    (ran : ScopedStarM allowed count start before target after) :
    StarM count start before target after := by
  induction ran with
  | refl => exact .refl _ _
  | next first _ ih => exact .next (runP_runM first.run rfl) ih

theorem ScopedStarM.snoc {allowed : Res T → Prop} {count : Nat} {start middle target : T}
    {before atMiddle after : Mem} (ran : ScopedStarM allowed count start before middle atMiddle)
    (last : ScopedRunP allowed (step middle) atMiddle (.next target) after) :
    ScopedStarM allowed (count + 1) start before target after := by
  induction ran with
  | refl => exact .next last (.refl _ _)
  | next first _ ih => exact .next first (ih last)

theorem ScopedStarM.cut {allowed : Res T → Prop} {count : Nat} {start target : T} {before after : Mem}
    (ran : ScopedStarM allowed count start before target after) :
    ∀ taken, taken ≤ count → ∃ middle atMiddle,
      ScopedStarM allowed taken start before middle atMiddle ∧
      ScopedStarM allowed (count - taken) middle atMiddle target after := by
  induction ran with
  | refl =>
    intro taken fits
    have empty := Nat.eq_zero_of_le_zero fits
    subst taken
    exact ⟨_, _, .refl _ _, .refl _ _⟩
  | next first tail ih =>
    intro taken fits
    cases taken with
    | zero => exact ⟨_, _, .refl _ _, .next first tail⟩
    | succ n =>
      obtain ⟨middle, atMiddle, initial, last⟩ := ih n (Nat.le_of_succ_le_succ fits)
      exact ⟨middle, atMiddle, .next first initial, by simpa only [Nat.succ_sub_succ_eq_sub] using last⟩

private theorem ScopedStarM.at_blocked_request [Kern] {allowed : Res T → Prop}
    {count : Nat} {start target : T} {before atTarget : Mem} {stop : Res T} {stopMemory : Mem}
    (reference : ScopedStarM allowed count start before target atTarget)
    (last : ScopedRunP allowed (step target) atTarget stop stopMemory) (blocked : ¬ allowed stop)
    (atPointer : ∀ pointer, allowed (.next pointer)) :
    ∀ {used pointer memory current now}, ScopedStarM allowed used start before pointer memory →
      ScopedRunP allowed (step pointer) memory current now → ¬ allowed current →
        current = stop ∧ now = stopMemory := by
  induction reference with
  | refl =>
    intro used pointer memory current now actual unfinished outside
    cases actual with
    | refl => exact unfinished.at_boundary last outside blocked
    | next first _ =>
      cases first.before_boundary last blocked with
      | refl => exact (blocked (atPointer _)).elim
  | next first _ ih =>
    intro used pointer memory current now actual unfinished outside
    cases actual with
    | refl =>
      cases first.before_boundary unfinished outside with
      | refl => exact (outside (atPointer _)).elim
    | next actualFirst tail =>
      have known := runP_runM first.run rfl
      have executed := runP_runM actualFirst.run rfl
      obtain ⟨rfl, rfl⟩ := known.det executed.run
      exact ih last tail unfinished outside

/-- A registered solo prefix with its scope retained at every answer.
    It may stop at a shared request but cannot answer that request. -/
def ScopedSoloLauf (entry : T) (initial : Mem) (s : Solo) : Prop :=
  let scope := MemoryScopedControl s.F s.Wr
  ∃ (count : Nat) (pointer : T) (memory : Mem),
    ScopedStarM scope count entry initial pointer memory ∧
      ((s.r = .next pointer ∧ s.m = memory) ∨ ScopedRunP scope (step pointer) memory s.r s.m)

theorem ScopedSoloLauf.at_blocked_request [Kern] {count : Nat} {start target : T}
    {initial atTarget stopMemory : Mem} {stop : Res T} {s : Solo}
    (reference : ScopedStarM (MemoryScopedControl s.F s.Wr) count start initial target atTarget)
    (last : ScopedRunP (MemoryScopedControl s.F s.Wr) (step target) atTarget stop stopMemory)
    (blocked : ¬ MemoryScopedControl s.F s.Wr stop)
    (actual : ScopedSoloLauf start initial s) (outside : ¬ MemoryScopedControl s.F s.Wr s.r) :
    s.r = stop ∧ s.m = stopMemory := by
  obtain ⟨used, pointer, memory, completed, ⟨ready, _⟩ | pending⟩ := actual
  · exact (outside (ready.symm ▸ trivial)).elim
  · exact reference.at_blocked_request last blocked (fun _ => trivial) completed pending outside

theorem ScopedSoloLauf.run [Kern] {entry : T} {initial : Mem} {s : Solo}
    (ran : ScopedSoloLauf entry initial s) : SoloLauf entry initial s.r s.m := by
  obtain ⟨count, pointer, memory, completed, ready | waiting⟩ := ran
  · exact ⟨count, pointer, memory, completed.run, .inl ready⟩
  · exact ⟨count, pointer, memory, completed.run, .inr waiting.run⟩

theorem ScopedSoloLauf.start {entry : T} {initial : Mem} {s : Solo}
    (pointer : s.r = .next entry) (memory : s.m = initial) : ScopedSoloLauf entry initial s :=
  ⟨0, entry, initial, .refl _ _, .inl ⟨pointer, memory⟩⟩

theorem ScopedSoloLauf.priv {entry pointer : T} {initial : Mem} {s : Solo}
    (ran : ScopedSoloLauf entry initial s) (ready : s.r = .next pointer) :
    ScopedSoloLauf entry initial { s with r := step pointer } := by
  obtain ⟨count, current, memory, completed, ⟨atPointer, sameMemory⟩ | waiting⟩ := ran
  · have same := Res.next.inj (atPointer.symm.trans ready)
    subst current
    subst memory
    exact ⟨count, pointer, s.m, completed, .inr (.refl _ _)⟩
  · rw [ready] at waiting
    exact ⟨count + 1, pointer, s.m, completed.snoc waiting, .inr (.refl _ _)⟩

theorem ScopedSoloLauf.ask {entry : T} {initial after : Mem} {s : Solo}
    {request : Op} {resume : Ans → Res T} {answer : Ans}
    (ran : ScopedSoloLauf entry initial s) (ready : s.r = .ask request resume) (scope : ImFuss s)
    (answered : memAns s.m request = some (answer, after)) :
    ScopedSoloLauf entry initial { s with r := resume answer, m := after } := by
  obtain ⟨count, pointer, memory, completed, ⟨impossible, _⟩ | waiting⟩ := ran
  · rw [ready] at impossible
    cases impossible
  · rw [ready] at waiting
    have kind : istSpeicherOp request = true := by cases request <;> first | rfl | cases answered
    exact ⟨count, pointer, memory, completed, .inr (waiting.snoc rfl ⟨kind, scope request resume ready⟩ answered)⟩

/-- The cut at a proved body boundary keeps the scoped suffix and
    its actual destination, including when an instruction branches. -/
theorem ScopedSoloLauf.cut_after [Kern] {count : Nat} {start : T} {before : Mem} {s : Solo}
    {valid : T → Mem → Prop} {inside : Res T → Prop}
    (atPointer : ∀ pointer, inside (.next pointer))
    (complete : ∀ {pointer memory}, StarM count start before pointer memory → valid pointer memory)
    (unfinished : ∀ {used pointer memory control after}, StarM used start before pointer memory →
      used < count → RunP (step pointer) memory control after → inside control)
    (ran : ScopedSoloLauf start before s) :
    inside s.r ∨ ∃ finish boundary, StarM count start before finish boundary ∧
      ScopedSoloLauf finish boundary s ∧ valid finish boundary := by
  obtain ⟨used, pointer, memory, completed, pending⟩ := ran
  rcases Nat.lt_or_ge used count with within | enough
  · rcases pending with ⟨ready, _⟩ | requests
    · rw [ready]
      exact .inl (atPointer _)
    · exact .inl (unfinished completed.run within requests.run)
  · obtain ⟨middle, atBoundary, initial, last⟩ := completed.cut count enough
    exact .inr ⟨middle, atBoundary, initial.run, ⟨used - count, pointer, memory, last, pending⟩, complete initial.run⟩

theorem ScopedSoloLauf.split_after [Kern] {count : Nat} {start finish : T} {before : Mem} {s : Solo}
    {valid : Mem → Prop} {inside : Res T → Prop}
    (atPointer : ∀ pointer, inside (.next pointer))
    (complete : ∀ {pointer memory}, StarM count start before pointer memory → pointer = finish ∧ valid memory)
    (unfinished : ∀ {used pointer memory control after}, StarM used start before pointer memory →
      used < count → RunP (step pointer) memory control after → inside control)
    (ran : ScopedSoloLauf start before s) :
    inside s.r ∨ ∃ boundary, StarM count start before finish boundary ∧
      ScopedSoloLauf finish boundary s ∧ valid boundary := by
  rcases ran.cut_after atPointer complete unfinished with internal | ⟨_, boundary, verified, tail, rfl, valid⟩
  · exact .inl internal
  · exact .inr ⟨boundary, verified, tail, valid⟩

/-- An answer may advance GX before the private code delivering its
    value has finished. Every remaining memory request up to the
    verified source boundary stays within the registered scope. -/
def SlotLauf [Kern] (entry : T) (memory : Mem) (s : Solo) : Prop :=
  ScopedSoloLauf entry memory s ∨
    Blind s.r ∧ ∃ count pointer middle,
      ScopedRunP (MemoryScopedControl s.F s.Wr) s.r s.m (.next pointer) middle ∧
      ScopedStarM (MemoryScopedControl s.F s.Wr) count pointer middle entry memory

/-- A non-private control cannot be part of the unpublished remainder
    of a previously linearized shared instruction. -/
theorem SlotLauf.blocked [Kern] {entry : T} {memory : Mem} {s : Solo}
    (run : SlotLauf entry memory s) (outside : ¬ MemoryScopedControl s.F s.Wr s.r) :
    ScopedSoloLauf entry memory s := by
  rcases run with executed | ⟨_, _, _, _, remaining, _⟩
  · exact executed
  · exact (outside remaining.current).elim

private theorem RunP.no_end_before_host {start residual : Res T} {before after : Mem}
    (path : RunP start before residual after) :
    ∀ {request : Req}, RunTo start before request → Runner.Mach.Res.ende residual = none := by
  induction path with
  | refl =>
    intro request stopped
    cases stopped <;> rfl
  | ask answered _ ih =>
    intro request stopped
    cases stopped with
    | sys | fp => cases answered
    | ask reference rest =>
      rw [answered] at reference
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj reference)
      exact ih rest

/-- A certified terminating reference excludes fault and unknown
    controls at every memory-only prefix of that execution. -/
theorem SoloLauf.no_end_before_stop [kernel : Kern] {start target : T} {before after atTarget : Mem}
    {control : Res T} {request : Req}
    (path : SoloLauf start before control after)
    (reference : @Star kernel.withoutSyscalls start before target atTarget)
    (stopped : StopAt target atTarget request) :
    Runner.Mach.Res.ende control = none := by
  letI : Kern := kernel.withoutSyscalls
  obtain ⟨_, _, _, ran, ⟨rfl, _⟩ | pending⟩ := path
  · rfl
  rcases ran.weiche reference with forward | ⟨_, passed⟩
  · cases forward with
    | refl => exact RunP.no_end_before_host pending stopped
    | next first _ =>
      cases pending.remaining_run first <;> rfl
  · obtain ⟨rfl, rfl⟩ := passed.halt stopped
    exact RunP.no_end_before_host pending stopped

/-- A registration either follows the certified prefix or is still
    copying the private result of a shared operation. Both are safe. -/
theorem SlotLauf.no_end_before_stop [kernel : Kern] {start target : T} {before atTarget : Mem} {s : Solo}
    {request : Req} (path : SlotLauf start before s)
    (reference : @Star kernel.withoutSyscalls start before target atTarget)
    (stopped : StopAt target atTarget request) : Runner.Mach.Res.ende s.r = none := by
  rcases path with progress | ⟨_, _, _, _, remaining, _⟩
  · exact progress.run.no_end_before_stop reference stopped
  · have inside := remaining.current
    cases ready : s.r with
    | next | ask => rfl
    | fault | unk =>
      rw [ready] at inside
      exact False.elim inside

theorem SlotLauf.blind [Kern] {entry : T} {memory : Mem} {s : Solo}
    (run : SlotLauf entry memory s) : Blind s.r := by
  rcases run with past | ⟨blind, _⟩
  · exact past.run.blind
  · exact blind

theorem SlotLauf.atPointer [Kern] {entry pointer : T} {memory : Mem} {s : Solo}
    (run : SlotLauf entry memory s) (ready : s.r = .next pointer) :
    SoloLauf entry memory (.next pointer) s.m ∨
      ∃ count, ScopedStarM (MemoryScopedControl s.F s.Wr) count pointer s.m entry memory := by
  rcases run with past | ⟨_, count, _, _, pending, tail⟩
  · exact .inl (ready ▸ past.run)
  · rw [ready] at pending
    cases pending
    exact .inr ⟨count, tail⟩

theorem SlotLauf.priv [Kern] {entry pointer : T} {memory : Mem} {s : Solo}
    (run : SlotLauf entry memory s) (ready : s.r = .next pointer) :
    SlotLauf entry memory { s with r := step pointer } := by
  rcases run with past | ⟨_, _, _, _, pending, tail⟩
  · exact .inl (past.priv ready)
  · rw [ready] at pending
    cases pending
    cases tail with
    | refl => exact .inl ((ScopedSoloLauf.start ready rfl).priv ready)
    | next first tail => exact .inr ⟨blind_step pointer, _, _, _, first, tail⟩

theorem SlotLauf.ask [Kern] {entry : T} {memory after : Mem} {s : Solo}
    {request : Op} {resume : Ans → Res T} {answer : Ans}
    (run : SlotLauf entry memory s) (ready : s.r = .ask request resume) (scope : ImFuss s)
    (answered : memAns s.m request = some (answer, after)) :
    SlotLauf entry memory { s with r := resume answer, m := after } := by
  rcases run with past | ⟨blind, _, _, _, pending, tail⟩
  · exact .inl (past.ask ready scope answered)
  · rw [ready] at pending
    cases pending with
    | ask _ expected remaining =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (answered.symm.trans expected))
      exact .inr ⟨(ready ▸ blind).weiter answer, _, _, _, remaining, tail⟩

/-- The footprints and write sets alone decide `wrF` and `getrennt`: a replacement that keeps them keeps both. -/
theorem verschmolzen_sets {m m' : Mem} {S : Nat → Option Solo} (hV : Verschmolzen m S) {i : Nat} {s s' : Solo}
    (hi : S i = some s) (hF : s'.F = s.F) (hW : s'.Wr = s.Wr)
    (hg : ∀ j u, setzeS S i s' j = some u → GleichAuf u.F m' u.m) : Verschmolzen m' (setzeS S i s') where
  gleich := hg
  wrF := by
    intro j u hu y hy
    obtain ⟨u0, hu0, e1, e2⟩ := setzeS_fuss hi hF hW hu
    rw [e1]
    rw [e2] at hy
    exact hV.wrF j u0 hu0 y hy
  getrennt := by
    intro j1 j2 u1 u2 hne hu1 hu2 y hy
    obtain ⟨v1, hv1, _, e1⟩ := setzeS_fuss hi hF hW hu1
    obtain ⟨v2, hv2, e2, _⟩ := setzeS_fuss hi hF hW hu2
    rw [e2]
    rw [e1] at hy
    exact hV.getrennt j1 j2 v1 v2 hne hv1 hv2 y hy

/-- **The memory step of a thread inside its footprint.** The memory answers the request of thread `i` in the
    shared memory `m` as in `i`'s solo memory (`m2'`), the relation holds again with `i`'s new state and solo memory,
    and the shared memory changed inside `i`'s write set only. -/
theorem verschmolzen_ask {m m' : Mem} {S : Nat → Option Solo} (hV : Verschmolzen m S) {i : Nat} {s : Solo}
    (hi : S i = some s) {o : Op} {k : Ans → Res T} (hr : s.r = .ask o k) (hF : ImFuss s) {a : Ans}
    (hm : memAns m o = some (a, m')) :
    ∃ m2', memAns s.m o = some (a, m2') ∧
      Verschmolzen m' (setzeS S i { s with r := k a, m := m2' }) ∧ ∀ y, ¬ s.Wr y → GleichAt m' m y := by
  obtain ⟨hFo, hWo⟩ := hF o k hr
  have hg : GleichAuf (fussOp o) m s.m := fun y hy => hV.gleich i s hi y (hFo y hy)
  obtain ⟨m2', hm2, hg'⟩ := memAns_gleich hg hm
  have hn1 := memAns_nurIn hm
  have hn2 := memAns_nurIn hm2
  have hau : ∀ y, ¬ s.Wr y → GleichAt m' m y := fun y hy => memAns_aussen hm hWo y hy
  refine ⟨m2', hm2, verschmolzen_sets (s' := { s with r := k a, m := m2' }) hV hi rfl rfl ?_, hau⟩
  intro j u hu y hy
  rcases setzeS_fall hu with ⟨rfl, rfl⟩ | ⟨hj, hu⟩
  · by_cases ho : fussOp o y
    · exact hg' y ho
    · exact ((hn1.gleichAt ho).trans (hV.gleich _ s hi y hy)).trans (hn2.gleichAt ho).symm
  · exact (hau y fun hw => hV.getrennt i j s u (Ne.symm hj) hi hu y hw hy).trans (hV.gleich j u hu y hy)

/-- A replacement that keeps the solo memory and the sets keeps the relation (the start of an instruction). -/
theorem verschmolzen_gleich {m : Mem} {S : Nat → Option Solo} (hV : Verschmolzen m S) {i : Nat} {s s' : Solo}
    (hi : S i = some s) (hF : s'.F = s.F) (hW : s'.Wr = s.Wr) (hM : s'.m = s.m) :
    Verschmolzen m (setzeS S i s') := by
  refine verschmolzen_sets hV hi hF hW ?_
  intro j u hu y hy
  rcases setzeS_fall hu with ⟨rfl, rfl⟩ | ⟨_, hu⟩
  · rw [hM]
    rw [hF] at hy
    exact hV.gleich _ s hi y hy
  · exact hV.gleich j u hu y hy

end Gabbro.Stage0.Senke.BildMehr
