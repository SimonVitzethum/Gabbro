module

public import Core.Trusted.Platform.S.TraceOut

/-
  The host contract: the named assumption about the operating system a program runs under on S. A program
  text selects one contract of the catalogue (`declare os N`), as it selects hardware rows; the model of the
  language supplies none of it, and a number the catalogue does not hold selects none. A contract says which
  system calls are inputs, outputs, mappings of memory (one of them at an address the program passes), the
  start of a thread and the exit of a thread. An operating system keeps it when it answers every call; answers
  an input with any value the outside chooses, whatever memory holds (the outside is free, as in A and B);
  answers every other call from its arguments and the memory the call reads, nothing else; stores only into the
  memory the call names; starts a thread exactly for the start call, at the address and with the stack the
  program passes, whether a start succeeds being a function of the call and its arguments in this model;
  ends the calling thread exactly for the exit call; forces out the thread a stop call names,
  completely before the call returns (a host whose stop only signals the thread, as `tgkill`, keeps no
  contract with a stop call), and has no step for a stop that names the calling thread itself; opens and
  closes windows exactly for the window calls; maps at the address the program passes for the fixed mapping;
  and, along a run, maps fresh memory: zero, and apart from every other mapping of the same start.
  FreshMaps (below) is a premise on traces, not a field of `OsOk`: an operating system that maps stale
  content breaks no `OsOk` field, only that premise, which every S leg that needs it carries.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- A host contract: the classification of the system calls, and the calls that start and end a thread. -/
structure OsContract where
  io : SysIO
  spawnCall : Nat
  exitCall : Nat
  /-- The addresses the operating system backs with persistent memory. -/
  persistent : Nat → Bool := fun _ => false

/-- The memory `v` and `v'` agree wherever the call `n` with `args` reads under the contract `c`. -/
def SameReads (c : OsContract) (n : Nat) (args : List Nat) (v v' : Bytes) : Prop :=
  ∀ a b len, c.io.reads n args = some (b, len) → b ≤ a → a < b + len → v a = v' a

/-- The operating system `os` keeps the contract `c`. -/
structure OsOk (c : OsContract) (os : Os) : Prop where
  /-- Every call is answered. -/
  total : ∀ n args view, ∃ r ps, os.answer n args view r ps
  /-- Every answer is a word: the operating system returns it in a 64-bit register. -/
  answerWord : ∀ n args view r ps, os.answer n args view r ps → r < 2 ^ 64
  /-- An input may be answered with every word and every content of stores it may make, whatever memory
      holds: the outside chooses the answer, and the operating system passes it on. -/
  inputsFree : ∀ n args view view' r r' ps ps', (c.io.input n args).isSome → os.answer n args view r ps → r' < 2 ^ 64 →
    (ps'.map (fun p => (p.addr, p.bytes.length)) = ps.map (fun p => (p.addr, p.bytes.length)) ∨ ps' = []) →
    os.answer n args view' r' ps'
  /-- Every other answer depends on memory only where the call reads it. -/
  readsOnly : ∀ n args v v' r ps, c.io.input n args = none → SameReads c n args v v' → os.answer n args v r ps →
    os.answer n args v' r ps
  /-- The operating system stores only into the range of memory the call names. -/
  stores : ∀ n args view r ps, os.answer n args view r ps → ∀ p ∈ ps, ∃ a len,
    c.io.fills n args = some (a, len) ∧ a ≤ p.addr ∧ p.addr + p.bytes.length ≤ a + len
  /-- Only the start call starts a thread, at the address and with the stack pointer the program passes as
      its first two arguments; it may fail and start none. -/
  spawns : ∀ n args e sp, os.spawn n args = some (e, sp) → n = c.spawnCall ∧ e = args.getD 0 0 ∧ sp = args.getD 1 0
  /-- Exactly the exit call ends the calling thread. -/
  exits : ∀ n, os.exits n = true ↔ n = c.exitCall
  /-- Exactly the stop calls force out a thread, the one their first argument names (a stop that names the
      calling thread has no step: the thread waits for ever, as on A). -/
  stops : ∀ n args k, os.stops n args = some k ↔ c.io.stops n = true ∧ k = args.getD 0 0
  /-- The start call may return any word: the machine returns the index of the thread it starts. -/
  spawnAnswers : ∀ n args view r, (os.spawn n args).isSome → r < 2 ^ 64 → ∃ ps, os.answer n args view r ps
  /-- A start call that starts no thread returns `-1` (as a word), which no thread index reaches. -/
  spawnFails : ∀ n args view r ps, c.io.spawns n = true → os.spawn n args = none → os.answer n args view r ps →
    r = 2 ^ 64 - 1
  /-- A stop call returns zero. -/
  stopAnswer : ∀ n args view r ps, c.io.stops n = true → os.answer n args view r ps → r = 0
  /-- A fixed mapping maps at the address the program passes, or fails. -/
  mapsFixed : ∀ n args view r ps, c.io.fixed n = true → os.answer n args view r ps →
    r = args.getD 0 0 ∨ c.io.maps n args r = none
  /-- The operating system backs exactly the addresses the contract names with persistent memory. -/
  persists : ∀ x, os.persistent x = c.persistent x
  /-- Where the output path is blind, the host answers an output alike whatever its payload in the
      arguments, at the same view; a payload the host reads from memory is part of the view and may
      still shape the answer. -/
  blindAnswers : ∀ n args args' view r ps, c.io.blind = true → (c.io.output n args).isSome = true →
    args.length = args'.length → (∀ j, c.io.payloadArg n ≠ some j → args[j]? = args'[j]?) →
    os.answer n args view r ps → os.answer n args' view r ps
  /-- A call that closes a window returns zero and closes it before it returns: a host whose unmapping may
      fail, or completes later, keeps no contract with a revoke call. -/
  revokeAnswer : ∀ n args view r ps, (c.io.revokes n args).isSome = true → os.answer n args view r ps → r = 0
  /-- A call keeps the registers and the flags the contract says it keeps. -/
  keepsRegs : ∀ n args regs f r, c.io.keeps r = true → os.callRegs n args regs f r = regs r
  keepsFlags : ∀ n args regs f, c.io.keepsFlags = true → os.callFlags n args regs f = f

/-- The range `[a, a + len)` is the durable region `dur` declares (in words of eight bytes). -/
def IsDurable (dur : Option (Nat × Nat)) (a len : Nat) : Prop := ∃ b n, dur = some (b, n) ∧ a = 8 * b ∧ len = 8 * n

/-- Along the trace, the operating system keeps the part of the contract that spans calls: every mapping maps
    memory that reads zero right after the call, but a mapping of the durable region `dur`, which keeps what
    memory holds there (what durable memory kept over a crash); and a mapping whose address it chooses overlaps
    no earlier mapping of the same start. That a mapping at an address the program chooses overlaps none is
    the program's duty, a leg (`MemSafe`), not part of this premise. -/
def FreshMaps (io : SysIO) (dur : Option (Nat × Nat)) (tr : STrace) : Prop :=
  (∀ i s k n args r ps a len, tr[i]? = some (s, SEv.call k n args r ps) → io.maps n args r = some (a, len) →
    ∀ s' e, tr[i + 1]? = some (s', e) → ∀ x, a ≤ x → x < a + len →
      (¬ IsDurable dur a len → s'.mem x = 0) ∧ (IsDurable dur a len → s'.mem x = s.mem x)) ∧
  ∀ i j s s' k k' n n' args args' r r' ps ps' a len a' len', i < j → ¬ CrashBetween tr i j →
    tr[i]? = some (s, SEv.call k n args r ps) → tr[j]? = some (s', SEv.call k' n' args' r' ps') →
    io.maps n args r = some (a, len) → io.maps n' args' r' = some (a', len') → io.fixed n' = false →
    a + len ≤ a' ∨ a' + len' ≤ a

/-- The generic contract: call `0` asks the question `rdi` and returns the answer in `rax`; call `1` sends
    `rdx` on channel `rdi` as an answer to question `rsi`, with the memory `[r10, r10 + r8)`; call `2` maps
    `rdi` bytes at the address it returns; call `3` starts a thread at `rdi` with the stack `rsi`; call `4`
    ends the calling thread; call `5` maps `rsi` bytes at the address `rdi`; call `6` opens to party `rdi` a
    window onto `rdx` bytes at `rsi`, writable when `r10` is not zero, and call `7` closes the window of party
    `rdi` at `rsi`; call `8` forces out the thread `rdi` before it returns (a stop of the calling thread has
    no step; S blocks per thread, A per context, so a program whose threads share a context and stop each
    other does not run on S as on A, `SRealises`). Every call keeps every register but `rax`, `rcx` and
    `r11`, and the flags (as Linux keeps them on x86-64). A mapping succeeds only with a page-aligned result inside the user range
    `[2 ^ 32, 2 ^ 47)` (the image lies below it); any other result is a failure, which maps nothing. Every
    other call is no call of the contract (which `S.EffectsFaithful` refuses). -/
def genericContract : OsContract where
  io :=
    { output := fun n args => if n = 1 then some (args.getD 0 0, args.getD 1 0, args.getD 2 0) else none
      payloadArg := fun n => if n = 1 then some 2 else none
      input := fun n args => if n = 0 then some (args.getD 0 0) else none
      maps := fun n args r => if (n = 2 ∨ n = 5 ∧ r = args.getD 0 0) ∧ 2 ^ 32 ≤ r ∧ r % 4096 = 0 ∧
          r + args.getD (if n = 2 then 0 else 1) 0 ≤ 2 ^ 47 then some (r, args.getD (if n = 2 then 0 else 1) 0)
        else none
      reads := fun n args => if n = 1 then some (args.getD 3 0, args.getD 4 0) else none
      fills := fun _ _ => none
      mapsKind := fun n _ => n = 2 ∨ n = 5
      fixed := fun n => decide (n = 5)
      grants := fun n args => if n = 6 then some (args.getD 0 0, args.getD 1 0, args.getD 2 0, args.getD 3 0 != 0)
        else none
      revokes := fun n args => if n = 7 then some (args.getD 0 0, args.getD 1 0) else none
      spawns := fun n => decide (n = 3)
      stops := fun n => decide (n = 8) }
  spawnCall := 3
  exitCall := 4

/-- The generic contract with a blind output path (`SysIO.blind`): the host hands an output's payload to the
    channel's party only and handles it in time and footprint independent of its value. -/
def blindContract : OsContract := { genericContract with io := { genericContract.io with blind := true } }

/-- The catalogue of host contracts a program text may select: number `0` is the generic contract, number `1`
    the generic contract with a blind output path, and no other number selects one, so a program that names
    another is refused (`Goal.GabbroGoal`). -/
def osCatalogue : Nat → Option OsContract
  | 0 => some genericContract
  | 1 => some blindContract
  | _ => none

/-- The host the generic contract describes, concretely: it answers input calls freely, output calls from
    their arguments (payload argument excluded) and the bytes of the range it reads, spawn calls with any
    word, fixed-mapping calls with the requested address modulo `2^64`, and every other call with zero;
    it never stores, starts a thread exactly for the start call at the passed entry and stack, exits exactly
    for the exit call, stops exactly for the stop call naming its first argument, and backs no persistent
    memory. It keeps the generic contract, blind output path included: its output answer never reads the
    payload argument. -/
def genericOs : Os where
  answer := fun n args view r ps => ps = [] ∧
    if n = 0 then r < 2 ^ 64
    else if n = 1 then r = (args.getD 0 0 + args.getD 1 0 +
        ((List.range (args.getD 4 0)).map (fun i => view (args.getD 3 0 + i))).sum) % 2 ^ 64
    else if n = 3 then r < 2 ^ 64
    else if n = 5 then r = args.getD 0 0 % 2 ^ 64
    else r = 0
  spawn := fun n args => if n = 3 then some (args.getD 0 0, args.getD 1 0) else none
  exits := fun n => decide (n = 4)
  persistent := fun _ => false
  startRegs := fun _ => 0
  startFlags := ⟨false, false, false, 0⟩
  spawnRegs := fun _ _ _ _ _ => 0
  spawnFlags := fun _ _ _ _ => ⟨false, false, false, 0⟩
  stops := fun n args => if n = 8 then some (args.getD 0 0) else none

theorem osOk_genericOs : OsOk genericContract genericOs ∧ OsOk blindContract genericOs := by
  have hpos : 0 < 2 ^ 64 := Nat.lt_of_lt_of_le (by decide) (Nat.le_self_pow (Nat.ne_of_gt (by decide : 64 > 0)) 2)
  have hg : OsOk genericContract genericOs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n args view
      by_cases h0 : n = 0
      · exact ⟨0, [], rfl, by rw [if_pos h0]; exact hpos⟩
      · by_cases h1 : n = 1
        · exact ⟨_, [], rfl, by rw [if_neg h0, if_pos h1]⟩
        · by_cases h3 : n = 3
          · exact ⟨0, [], rfl, by rw [if_neg h0, if_neg h1, if_pos h3]; exact hpos⟩
          · by_cases h5 : n = 5
            · exact ⟨_, [], rfl, by rw [if_neg h0, if_neg h1, if_neg h3, if_pos h5]⟩
            · exact ⟨0, [], rfl, by rw [if_neg h0, if_neg h1, if_neg h3, if_neg h5]⟩
    · intro n args view r ps h
      obtain ⟨-, hcond⟩ := h
      by_cases h0 : n = 0
      · rwa [if_pos h0] at hcond
      · by_cases h1 : n = 1
        · rw [if_neg h0, if_pos h1] at hcond; rw [hcond]; exact Nat.mod_lt _ hpos
        · by_cases h3 : n = 3
          · rwa [if_neg h0, if_neg h1, if_pos h3] at hcond
          · by_cases h5 : n = 5
            · rw [if_neg h0, if_neg h1, if_neg h3, if_pos h5] at hcond; rw [hcond]; exact Nat.mod_lt _ hpos
            · rw [if_neg h0, if_neg h1, if_neg h3, if_neg h5] at hcond; rw [hcond]; exact hpos
    · intro n args view view' r r' ps ps' hinput hanswer hr' hps'
      have hn0 : n = 0 := by
        by_contra hn
        change (if n = 0 then some (args.getD 0 0) else none).isSome = true at hinput
        rw [if_neg hn] at hinput; cases hinput
      subst hn0
      obtain ⟨hps, -⟩ := hanswer
      subst hps
      have hps' : ps' = [] := by
        rcases hps' with h | h
        · exact List.map_eq_nil_iff.mp h
        · exact h
      subst hps'
      exact ⟨rfl, by rw [if_pos rfl]; exact hr'⟩
    · intro n args v v' r ps hinput hsame hanswer
      have hn0 : n ≠ 0 := by
        intro hn; subst hn
        change (if 0 = 0 then some (args.getD 0 0) else none) = none at hinput
        cases hinput
      obtain ⟨rfl, hcond⟩ := hanswer
      refine ⟨rfl, ?_⟩
      by_cases h1 : n = 1
      · subst h1
        rw [if_neg hn0, if_pos rfl] at hcond ⊢
        have hsum : (List.range (args.getD 4 0)).map (fun i => v (args.getD 3 0 + i)) =
            (List.range (args.getD 4 0)).map (fun i => v' (args.getD 3 0 + i)) := by
          have key : ∀ len, len ≤ args.getD 4 0 →
              (List.range len).map (fun i => v (args.getD 3 0 + i)) =
                (List.range len).map (fun i => v' (args.getD 3 0 + i)) := by
            intro len
            induction len with
            | zero => intro _; rfl
            | succ len ih =>
              intro hlen
              have hx : v (args.getD 3 0 + len) = v' (args.getD 3 0 + len) :=
                hsame _ _ _ rfl (Nat.le_add_right _ _) (Nat.add_lt_add_left hlen _)
              simp only [List.range_succ, List.map_append, List.map_singleton,
                ih (Nat.le_of_succ_le hlen), hx]
          exact key _ le_rfl
        rw [hcond, hsum]
      · by_cases h3 : n = 3
        · subst h3; rwa [if_neg hn0, if_neg h1, if_pos rfl] at hcond
        · by_cases h5 : n = 5
          · subst h5; rwa [if_neg hn0, if_neg h1, if_neg h3, if_pos rfl] at hcond
          · rw [if_neg hn0, if_neg h1, if_neg h3, if_neg h5] at hcond ⊢; exact hcond
    · intro n args view r ps hanswer p hp
      obtain ⟨rfl, -⟩ := hanswer
      exact absurd hp List.not_mem_nil
    · intro n args e sp h
      by_cases h3 : n = 3
      · subst h3
        change (if 3 = 3 then some (args.getD 0 0, args.getD 1 0) else none) = some (e, sp) at h
        rw [if_pos rfl] at h
        injection h with h'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        exact ⟨rfl, rfl, rfl⟩
      · change (if n = 3 then some (args.getD 0 0, args.getD 1 0) else none) = some (e, sp) at h
        rw [if_neg h3] at h; cases h
    · intro n
      show decide (n = 4) = true ↔ n = 4
      simp only [decide_eq_true_eq]
    · intro n args k
      by_cases h8 : n = 8
      · subst h8
        show (if 8 = 8 then some (args.getD 0 0) else none) = some k ↔
          decide (8 = 8) = true ∧ k = args.getD 0 0
        rw [if_pos rfl]
        constructor
        · intro h; injection h with hk; exact ⟨rfl, hk.symm⟩
        · rintro ⟨-, hk⟩; rw [hk]
      · show (if n = 8 then some (args.getD 0 0) else none) = some k ↔
          decide (n = 8) = true ∧ k = args.getD 0 0
        rw [if_neg h8]
        constructor
        · intro h; cases h
        · rintro ⟨h1, -⟩
          rw [decide_eq_false_iff_not.mpr h8] at h1; cases h1
    · intro n args view r hspawn hr
      have hn3 : n = 3 := by
        by_contra hn
        change (if n = 3 then some (args.getD 0 0, args.getD 1 0) else none).isSome = true at hspawn
        rw [if_neg hn] at hspawn; cases hspawn
      subst hn3
      exact ⟨[], rfl, by rw [if_neg (Nat.ne_of_gt (by decide : 3 > 0)), if_neg (Nat.ne_of_gt (by decide : 3 > 1)), if_pos rfl]; exact hr⟩
    · intro n args view r ps hspawns hspawn hanswer
      change decide (n = 3) = true at hspawns
      rw [decide_eq_true_eq] at hspawns
      subst hspawns
      change (if 3 = 3 then some (args.getD 0 0, args.getD 1 0) else none) = none at hspawn
      rw [if_pos rfl] at hspawn; cases hspawn
    · intro n args view r ps hstops hanswer
      change decide (n = 8) = true at hstops
      rw [decide_eq_true_eq] at hstops
      subst hstops
      obtain ⟨-, hcond⟩ := hanswer
      rwa [if_neg (Nat.ne_of_gt (by decide : 8 > 0)), if_neg (Nat.ne_of_gt (by decide : 8 > 1)),
        if_neg (Nat.ne_of_gt (by decide : 8 > 3)), if_neg (Nat.ne_of_gt (by decide : 8 > 5))] at hcond
    · intro n args view r ps hfixed hanswer
      change decide (n = 5) = true at hfixed
      rw [decide_eq_true_eq] at hfixed
      subst hfixed
      obtain ⟨-, hcond⟩ := hanswer
      rw [if_neg (Nat.ne_of_gt (by decide : 5 > 0)), if_neg (Nat.ne_of_gt (by decide : 5 > 1)),
        if_neg (Nat.ne_of_gt (by decide : 5 > 3)), if_pos rfl] at hcond
      by_cases hlt : args.getD 0 0 < 2 ^ 64
      · left; rwa [Nat.mod_eq_of_lt hlt] at hcond
      · right
        have hrlt : r < 2 ^ 64 := by rw [hcond]; exact Nat.mod_lt _ hpos
        have hne : r ≠ args.getD 0 0 := by
          intro h
          rw [hcond] at h
          exact hlt (h ▸ Nat.mod_lt _ hpos)
        show (if (5 = 2 ∨ 5 = 5 ∧ r = args.getD 0 0) ∧ 2 ^ 32 ≤ r ∧ r % 4096 = 0 ∧
            r + args.getD (if 5 = 2 then 0 else 1) 0 ≤ 2 ^ 47
          then some (r, args.getD (if 5 = 2 then 0 else 1) 0) else none) = none
        rw [if_neg]
        intro hc
        rcases hc.1 with h | ⟨-, hr⟩
        · exact absurd h (Nat.ne_of_gt (by decide : 5 > 2))
        · exact hne hr
    · intro x; rfl
    · intro n args args' view r ps hblind _ hlen hagree hanswer
      cases hblind
    · intro n args view r ps hrevoke hanswer
      have hn7 : n = 7 := by
        by_contra hn
        change (if n = 7 then some (args.getD 0 0, args.getD 1 0) else none).isSome = true at hrevoke
        rw [if_neg hn] at hrevoke; cases hrevoke
      subst hn7
      obtain ⟨-, hcond⟩ := hanswer
      rwa [if_neg (Nat.ne_of_gt (by decide : 7 > 0)), if_neg (Nat.ne_of_gt (by decide : 7 > 1)),
        if_neg (Nat.ne_of_gt (by decide : 7 > 3)), if_neg (Nat.ne_of_gt (by decide : 7 > 5))] at hcond
    · intro n args regs f r _
      rfl
    · intro n args regs f _
      rfl
  refine ⟨hg, ⟨hg.total, hg.answerWord, hg.inputsFree, hg.readsOnly, hg.stores, hg.spawns, hg.exits,
    hg.stops, hg.spawnAnswers, hg.spawnFails, hg.stopAnswer, hg.mapsFixed, hg.persists, ?_,
    hg.revokeAnswer, hg.keepsRegs, hg.keepsFlags⟩⟩
  intro n args args' view r ps hblind houtput hlen hagree hanswer
  have hn1 : n = 1 := by
    by_contra hn
    change (if n = 1 then some (args.getD 0 0, args.getD 1 0, args.getD 2 0) else none).isSome = true at houtput
    rw [if_neg hn] at houtput; cases houtput
  subst hn1
  obtain ⟨hps, hcond⟩ := hanswer
  subst hps
  have hn0 : (1 : Nat) ≠ 0 := Nat.ne_of_gt (by decide : 1 > 0)
  rw [if_neg hn0, if_pos rfl] at hcond
  refine ⟨rfl, ?_⟩
  rw [if_neg hn0, if_pos rfl, hcond]
  have heq : ∀ j, j ≠ 2 → args.getD j 0 = args'.getD j 0 := by
    intro j hj
    have h := hagree j (by
      intro hc
      change (some 2) = some j at hc
      injection hc with hc2
      exact hj hc2.symm)
    show (args[j]?).getD 0 = (args'[j]?).getD 0
    rw [h]
  rw [heq 0 (Nat.ne_of_lt (by decide : 0 < 2)), heq 1 (Nat.ne_of_lt (by decide : 1 < 2)), heq 3 (Nat.ne_of_gt (by decide : 3 > 2)), heq 4 (Nat.ne_of_gt (by decide : 4 > 2))]

/-- A contract over either catalogue `io` (whose start and exit calls are the catalogue's `3` and `4`) is
    kept by the generic host with the contract's own persistent range: every field transfers from the
    catalogue proof, only `persists` reads the range. -/
theorem osOk_erfuellbar (c : OsContract)
    (hc : c.io = genericContract.io ∨ c.io = blindContract.io)
    (h3 : c.spawnCall = 3) (h4 : c.exitCall = 4) : ∃ os, OsOk c os := by
  have transfer : ∀ {c₀ : OsContract}, OsOk c₀ genericOs → c.io = c₀.io →
      c₀.spawnCall = 3 → c₀.exitCall = 4 →
      OsOk c { genericOs with persistent := c.persistent } := by
    intro c₀ hg hio h3₀ h4₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hg.total
    · exact hg.answerWord
    · intro n args view view' r r' ps ps' hinput hanswer hr' hps'
      rw [hio] at hinput
      exact hg.inputsFree n args view view' r r' ps ps' hinput hanswer hr' hps'
    · intro n args v v' r ps hinput hsame hanswer
      rw [hio] at hinput
      have hsame' : SameReads c₀ n args v v' := by
        intro a b len hr hab hlt
        exact hsame a b len (by rwa [← hio] at hr) hab hlt
      exact hg.readsOnly n args v v' r ps hinput hsame' hanswer
    · intro n args view r ps hanswer p hp
      rw [hio]
      exact hg.stores n args view r ps hanswer p hp
    · intro n args e sp h
      have h' := hg.spawns n args e sp h
      rw [h3₀] at h'
      rw [h3]
      exact h'
    · intro n
      have h := hg.exits n
      rw [h4₀] at h
      rw [h4]
      exact h
    · intro n args k
      have h := hg.stops n args k
      rw [← hio] at h
      exact h
    · exact hg.spawnAnswers
    · intro n args view r ps h1 h2 hanswer
      rw [hio] at h1
      exact hg.spawnFails n args view r ps h1 h2 hanswer
    · intro n args view r ps h1 hanswer
      rw [hio] at h1
      exact hg.stopAnswer n args view r ps h1 hanswer
    · intro n args view r ps h1 hanswer
      rw [hio] at h1
      rw [hio]
      exact hg.mapsFixed n args view r ps h1 hanswer
    · intro x; rfl
    · intro n args args' view r ps hblind houtput hlen hagree hanswer
      rw [hio] at hblind houtput hagree
      exact hg.blindAnswers n args args' view r ps hblind houtput hlen hagree hanswer
    · intro n args view r ps h1 hanswer
      rw [hio] at h1
      exact hg.revokeAnswer n args view r ps h1 hanswer
    · intro n args regs f r _
      rfl
    · intro n args regs f _
      rfl
  rcases hc with hc | hc
  · exact ⟨_, transfer osOk_genericOs.1 hc rfl rfl⟩
  · exact ⟨_, transfer osOk_genericOs.2 hc rfl rfl⟩

end Gabbro.Core.S
