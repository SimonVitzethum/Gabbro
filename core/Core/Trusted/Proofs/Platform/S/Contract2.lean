module

public import Mathlib.Logic.Relation
public import Core.Trusted.Platform.S.Contract
public import Core.Trusted.Platform.S.Legs
public import Core.Trusted.Platform.S.Machine
public import Core.Trusted.Proofs.Platform.S.Contract

@[expose] public section

namespace Gabbro.Core.S


/-- A contract over either catalogue `io` (whose start and exit calls are the catalogue's `3` and `4`) is
    kept by the generic host with the contract's own persistent range: every field transfers from the
    catalogue proof, only `persists` reads the range. -/
theorem osOk_generic (c : OsContract)
    (hc : c.io = genericContract.io ∨ c.io = blindContract.io)
    (h3 : c.spawnCall = 3) (h4 : c.exitCall = 4) :
    OsOk c { genericOs with persistent := c.persistent, signals := c.signals, loaded := c.loaded } := by
  have transfer : ∀ {c₀ : OsContract}, OsOk c₀ genericOs → c.io = c₀.io →
      c₀.spawnCall = 3 → c₀.exitCall = 4 → c₀.io.input = genericContract.io.input →
      c₀.io.times = genericContract.io.times →
      OsOk c { genericOs with persistent := c.persistent, signals := c.signals, loaded := c.loaded } := by
    intro c₀ hg hio h3₀ h4₀ hinput0 htimes
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hg.total
    · exact hg.answerWord
    · intro hist n args view view' mapped r r' ps ps' hinput hanswer hcovered hr' hbytes hps'
      rw [hio] at hinput
      have hcovered0 : ∀ a len, c₀.io.reads n args = some (a, len) → covered mapped a len = true :=
        fun a len hr => hcovered a len (by rw [hio]; exact hr)
      exact hg.inputsFree hist n args view view' mapped r r' ps ps' hinput hanswer hcovered0 hr' hbytes hps'
    · intro hist n args v v' mapped r ps hinput hsame hanswer
      rw [hio] at hinput
      have hsame' : SameReads c₀ n args v v' := by
        intro a b len hr hab hlt
        exact hsame a b len (by rwa [← hio] at hr) hab hlt
      exact hg.readsOnly hist n args v v' mapped r ps hinput hsame' hanswer
    · intro hist n args view mapped r ps hanswer p hp
      rw [hio]
      exact hg.stores hist n args view mapped r ps hanswer p hp
    · intro hist n args e sp h
      have h' := hg.spawns hist n args e sp h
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
    · intro hist n args view mapped r ps h1 h2 hanswer
      rw [hio] at h1
      exact hg.spawnFails hist n args view mapped r ps h1 h2 hanswer
    · intro hist n args view mapped r ps h1 hanswer
      rw [hio] at h1
      exact hg.stopAnswer hist n args view mapped r ps h1 hanswer
    · intro hist n args view mapped r ps h1 hanswer hr
      rw [hio] at h1
      rw [hio]
      exact hg.mapsFixed hist n args view mapped r ps h1 hanswer hr
    · intro x; rfl
    · intro hist hist' n args args' view mapped r ps heq hblind houtput hlen hagree hanswer
      rw [hio] at hblind houtput hagree
      simp only [HistBlindEq] at heq
      rw [hio] at heq
      exact hg.blindAnswers hist hist' n args args' view mapped r ps heq hblind houtput hlen hagree hanswer
    · intro _ _ _ _ _ _; rfl
    · intro hist n args view mapped r ps h1 hanswer
      rw [hio] at h1
      exact hg.revokeAnswer hist n args view mapped r ps h1 hanswer
    · intro n args regs f r _
      rfl
    · intro n args regs f _
      rfl
    · intro n args r
      show genericOs.maps n args r = c.io.maps n args r
      rw [hio]; exact hg.mapsAgree n args r
    · intro n
      show genericOs.fixed n = c.io.fixed n
      rw [hio]; exact hg.fixedAgree n
    · intro n args
      show genericOs.blocks n args = c.io.blocks n args
      rw [hio]; exact hg.blocksAgree n args
    · intro hist n args view mapped r ps a len a' len' hanswer hmaps hmem
      exact hg.disjointMaps hist n args view mapped r ps a len a' len' hanswer hmaps hmem
    · intro _
      refine ⟨rfl, ?_⟩
      intro hist hist' n args view view' mapped mapped' r ps hinput hanswer
      rw [hio, hinput0] at hinput
      have hn0 : n = 0 ∨ n = 9 := by
        by_contra hn
        change (if n = 0 then some (args.getD 0 0) else if n = 9 ∧ args.getD 2 0 ≠ 0 then
          some (args.getD 0 0) else none).isSome = true at hinput
        rw [if_neg fun h => hn (.inl h), if_neg fun h => hn (.inr h.1)] at hinput; cases hinput
      obtain ⟨hps, hcond⟩ := hanswer
      refine ⟨hps, ?_⟩
      rcases hn0 with rfl | rfl
      · rw [if_pos rfl]; exact hcond
      · rw [if_neg (Nat.ne_of_gt (by decide : 9 > 0)), if_neg (Nat.ne_of_gt (by decide : 9 > 1)),
          if_neg (Nat.ne_of_gt (by decide : 9 > 2)), if_neg (Nat.ne_of_gt (by decide : 9 > 3)),
          if_neg (Nat.ne_of_gt (by decide : 9 > 5)), if_pos rfl] at hcond ⊢
        exact hcond
    · intro _
      rfl
    · intro _
      exact ⟨rfl, Nat.zero_lt_one⟩
    · intro hb n args hout
      rw [hio] at hb hout ⊢
      exact hg.blindPayload hb n args hout
    · intro hist n args view mapped r ps a len hanswer hreads hcov
      rw [hio] at hreads
      exact hg.faultAnswer hist n args view mapped r ps a len hanswer hreads hcov
    · rfl
    · intro hist n args view mapped r ps hanswer hfills p hp
      rw [hio] at hfills
      exact hg.fillFault hist n args view mapped r ps hanswer hfills p hp
    · intro n args
      rw [hio]
      exact hg.looksAgree n args
    · intro n args
      rw [hio]
      exact hg.unmapsAgree n args
    · rfl
    · intro n args
      rw [hio]
      exact hg.awaitsAgree n args
    · refine fun _ => ⟨2, Nat.two_pos, fun hist n args view mapped r ps hn h => ?_⟩
      have h1 : c.io.times = genericContract.io.times := by rw [hio, htimes]
      have h2 : readings c.io hist (args.getD 0 0) = readings genericContract.io hist (args.getD 0 0) := by
        rw [readings, readings, h1]
      rw [h2]
      exact genericOs_time (h1 ▸ hn) h
  rcases hc with hc | hc
  · exact transfer osOk_genericOs.1 hc rfl rfl rfl rfl
  · exact transfer osOk_genericOs.2 hc rfl rfl rfl rfl

theorem osOk_erfuellbar (c : OsContract)
    (hc : c.io = genericContract.io ∨ c.io = blindContract.io)
    (h3 : c.spawnCall = 3) (h4 : c.exitCall = 4) : ∃ os, OsOk c os := ⟨_, osOk_generic c hc h3 h4⟩

/-- A host short of threads: as `genericOs`, but a start call made after an odd number of calls starts no
    thread and returns `-1`. -/
def fullOs : Os :=
  { genericOs with
    spawn := fun hist n args => if hist.length % 2 = 1 then none else genericOs.spawn hist n args
    answer := fun hist n args view mapped r ps => genericOs.answer hist n args view mapped r ps ∧
      (n = 3 → hist.length % 2 = 1 → r = 2 ^ 64 - 1) }

/-- Satisfiable: a host that keeps either catalogue contract and starts a thread for one start call and
    none for an equal later one, so a program meets both outcomes of a start under one host. -/
theorem osOk_spawnFails_erfuellbar : ∃ os, OsOk genericContract os ∧ OsOk blindContract os ∧
    ∃ hist hist' : HostHist, ∃ args e, os.spawn hist genericContract.spawnCall args = some e ∧
      os.spawn hist' genericContract.spawnCall args = none := by
  have key : ∀ c₀, c₀ = genericContract ∨ c₀ = blindContract → OsOk c₀ genericOs → OsOk c₀ fullOs := by
    intro c₀ hc hg
    have hin : ∀ n args, (c₀.io.input n args).isSome = true → n ≠ 3 := by
      intro n args h h3
      subst h3
      rcases hc with rfl | rfl <;> cases h
    refine ⟨?_, fun hist n args view mapped r ps h => hg.answerWord hist n args view mapped r ps h.1,
      ?_, ?_, fun hist n args view mapped r ps h => hg.stores hist n args view mapped r ps h.1, ?_,
      hg.exits, hg.stops, ?_, ?_,
      fun hist n args view mapped r ps h1 h => hg.stopAnswer hist n args view mapped r ps h1 h.1,
      fun hist n args view mapped r ps h1 h => hg.mapsFixed hist n args view mapped r ps h1 h.1,
      hg.persists, ?_, ?_,
      fun hist n args view mapped r ps h1 h => hg.revokeAnswer hist n args view mapped r ps h1 h.1,
      hg.keepsRegs, hg.keepsFlags, hg.mapsAgree, hg.fixedAgree, hg.blocksAgree,
      fun hist n args view mapped r ps a len a' len' h =>
        hg.disjointMaps hist n args view mapped r ps a len a' len' h.1,
      ?_, hg.zeroesMaps, hg.fairSched, hg.blindPayload,
      fun hist n args view mapped r ps a len h => hg.faultAnswer hist n args view mapped r ps a len h.1,
      hg.signalsAgree, fun hist n args view mapped r ps h => hg.fillFault hist n args view mapped r ps h.1,
      hg.looksAgree, hg.unmapsAgree, hg.loads, hg.awaitsAgree, fun h => by rcases hc with rfl | rfl <;> cases h⟩
    · intro hist n args view mapped
      by_cases h3 : n = 3
      · subst h3
        exact ⟨2 ^ 64 - 1, [], ⟨rfl, Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos⟩, fun _ _ => rfl⟩
      · obtain ⟨r, ps, h⟩ := hg.total hist n args view mapped
        exact ⟨r, ps, h, fun h' => absurd h' h3⟩
    · intro hist n args view view' mapped r r' ps ps' hinput h h2 h3 h4 h5
      exact ⟨hg.inputsFree hist n args view view' mapped r r' ps ps' hinput h.1 h2 h3 h4 h5,
        fun h' => absurd h' (hin n args hinput)⟩
    · intro hist n args v v' mapped r ps hinput hsame h
      exact ⟨hg.readsOnly hist n args v v' mapped r ps hinput hsame h.1, h.2⟩
    · intro hist n args e sp h
      change (if hist.length % 2 = 1 then none else genericOs.spawn hist n args) = _ at h
      split at h
      · cases h
      · exact hg.spawns hist n args e sp h
    · intro hist n args view mapped r h hr
      change (if hist.length % 2 = 1 then none else genericOs.spawn hist n args).isSome = true at h
      split at h
      · cases h
      · rename_i hodd
        obtain ⟨ps, hps⟩ := hg.spawnAnswers hist n args view mapped r h hr
        exact ⟨ps, hps, fun _ h' => absurd h' hodd⟩
    · intro hist n args view mapped r ps hn h ha
      have hn3 : n = 3 := by
        have hn' : decide (n = 3) = true := by rcases hc with rfl | rfl <;> exact hn
        rwa [decide_eq_true_eq] at hn'
      change (if hist.length % 2 = 1 then none else genericOs.spawn hist n args) = none at h
      split at h
      · exact ha.2 hn3 ‹_›
      · exact hg.spawnFails hist n args view mapped r ps hn h ha.1
    · intro hist hist' n args args' view mapped r ps heq hb hi hl ha h
      have hlen : hist.length = hist'.length := by
        have := congrArg List.length heq
        rwa [List.length_map, List.length_map] at this
      exact ⟨hg.blindAnswers hist hist' n args args' view mapped r ps heq hb hi hl ha h.1, hlen ▸ h.2⟩
    · intro hist hist' n args heq hb
      have hlen : hist.length = hist'.length := by
        have := congrArg List.length heq
        rwa [List.length_map, List.length_map] at this
      show (if hist.length % 2 = 1 then none else genericOs.spawn hist n args) =
        if hist'.length % 2 = 1 then none else genericOs.spawn hist' n args
      rw [hlen, hg.blindSpawns hist hist' n args heq hb]
    · intro h
      rcases hc with rfl | rfl <;> cases h
  exact ⟨fullOs, key _ (Or.inl rfl) osOk_genericOs.1, key _ (Or.inr rfl) osOk_genericOs.2,
    [], [default], [], (0, 0), rfl, rfl⟩

/-- Satisfiable: a thread at the look `9` of the generic contract, with `rdx` not zero, finds no answer. -/
theorem miss_erfuellbar (k : Nat) : ∃ s s', SStep (fun _ => some SInstr.syscall) genericOs shwZero s (.miss k) s' :=
  ⟨{ SState.start genericOs with
      threads := fun _ => some { Thread.start genericOs.startRegs genericOs.startFlags with
        reg := fun q => if q = .rax then 9 else if q = .rdx then 1 else 0 } },
    _, SStep.miss rfl rfl rfl rfl List.not_mem_nil⟩

/-- The blocking wait is satisfiable: the first thread of the generic host, at call `0` (a blocking input of
    the generic contract), waits. -/
theorem wait_erfuellbar : ∃ s e s', SStep (fun a => if a = 0 then some SInstr.syscall else none)
    genericOs shwZero s e s' ∧ e = .wait 0 :=
  ⟨SState.start genericOs, .wait 0, _, SStep.wait rfl rfl rfl rfl rfl List.not_mem_nil, rfl⟩

/-- Satisfiable: an outside act makes the blocking call `0` of the first thread ready (`SStep.outsideOffer`),
    with the offer outstanding in the state after it. -/
theorem offer_erfuellbar : ∃ s s', SStep (fun _ => some SInstr.syscall) genericOs shwZero s
    (.offer 0 0) s' ∧ s'.offer = [(0, 0)] :=
  ⟨SState.start genericOs, _,
    @SStep.outsideOffer _ genericOs shwZero (SState.start genericOs) 0
      (Thread.start genericOs.startRegs genericOs.startFlags) rfl rfl rfl rfl List.not_mem_nil, rfl⟩

/-- Satisfiable: a blocked thread whose exact call an offer has made ready answers it (`SStep.call` with its
    offer premise): the offer is consumed and the thread is unblocked in the state after it. -/
theorem call_offer_erfuellbar : ∃ s s', SStep (fun _ => some SInstr.syscall) genericOs shwZero s
    (.call 0 0 [0, 0, 0, 0, 0, 0] 0 []) s' ∧ s'.offer = [] ∧
    ((s'.threads 0).map Thread.blocked) = some false := by
  have hpos : (0 : Nat) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (by omega) (Nat.le_self_pow (Nat.ne_of_gt (by omega : 64 > 0)) 2)
  refine ⟨{ (SState.start genericOs) with
      threads := fun j => if j = 0 then
        some { (Thread.start genericOs.startRegs genericOs.startFlags) with blocked := true } else none,
      offer := [(0, 0)] }, _,
    @SStep.call _ genericOs shwZero _ 0 0
      { (Thread.start genericOs.startRegs genericOs.startFlags) with blocked := true } []
      rfl rfl rfl ?_ ?_ ?_ ?_ hpos ?_ ?_ List.not_mem_nil (genericOs_awaits (by decide)), rfl, rfl⟩
  · show genericOs.stops 0 [0, 0, 0, 0, 0, 0] ≠ some 0
    change (if (0 : Nat) = 8 then some ([0, 0, 0, 0, 0, 0].getD 0 0) else none) ≠ some 0
    rw [if_neg (by decide : ¬ ((0 : Nat) = 8))]
    intro h; cases h
  · intro h
    change (if (0 : Nat) = 3 then some ([0, 0, 0, 0, 0, 0].getD 0 0, [0, 0, 0, 0, 0, 0].getD 1 0) else none).isSome = true at h
    rw [if_neg (by decide : ¬ ((0 : Nat) = 3))] at h; cases h
  · intro n h
    change (none : Option Nat) = some n at h; cases h
  · intro _
    exact ⟨rfl, List.Mem.head _⟩
  · intro p hp; cases hp
  · refine ⟨rfl, ?_⟩
    change (0 : Nat) < 2 ^ 64; exact hpos

/-- Satisfiable: the generic host answers a mapping call `2` successfully in a case that occurs — with no
    range mapped yet, the address `2 ^ 32` for `4096` bytes is aligned, disjoint from the (empty) mapped
    ranges, ends by `2 ^ 47`, and the contract maps it. -/
theorem genericOs_call2_erfuellbar : ∃ args r ps, genericOs.answer [] 2 args (fun _ => 0) [] r ps ∧
    r ≠ 0 ∧ ps = [] ∧ genericOs.maps 2 args r = some (r, args.getD 0 0) := by
  refine ⟨[2 ^ 32, 4096], 2 ^ 32, [], ?_, by omega, rfl, ?_⟩
  · refine ⟨rfl, ?_⟩
    rw [if_neg (by decide : ¬ ((2 : Nat) = 0)), if_neg (by decide : ¬ ((2 : Nat) = 1)), if_pos rfl]
    have hle : (2 : Nat) ^ 32 + [2 ^ 32, 4096].getD 0 0 ≤ 2 ^ 47 := by
      show (2 : Nat) ^ 32 + (2 : Nat) ^ 32 ≤ 2 ^ 47
      omega
    exact Or.inl ⟨2 ^ 32, le_rfl, by omega, hle,
      fun a' len' hmem => (List.not_mem_nil hmem).elim, rfl⟩
  · have hc : (2 = 2 ∨ 2 = 5 ∧ (2 : Nat) ^ 32 = [2 ^ 32, 4096].getD 0 0) ∧
        2 ^ 32 ≤ (2 : Nat) ^ 32 ∧ (2 : Nat) ^ 32 % 4096 = 0 ∧
        (2 : Nat) ^ 32 + [2 ^ 32, 4096].getD (if (2 : Nat) = 2 then 0 else 1) 0 ≤ 2 ^ 47 := by
      refine ⟨Or.inl rfl, le_rfl, by omega, ?_⟩
      show (2 : Nat) ^ 32 + (2 : Nat) ^ 32 ≤ 2 ^ 47
      omega
    show (if (2 = 2 ∨ 2 = 5 ∧ (2 : Nat) ^ 32 = [2 ^ 32, 4096].getD 0 0) ∧ 2 ^ 32 ≤ (2 : Nat) ^ 32 ∧
        (2 : Nat) ^ 32 % 4096 = 0 ∧
        (2 : Nat) ^ 32 + [2 ^ 32, 4096].getD (if (2 : Nat) = 2 then 0 else 1) 0 ≤ 2 ^ 47
      then some ((2 : Nat) ^ 32, [2 ^ 32, 4096].getD (if (2 : Nat) = 2 then 0 else 1) 0) else none) =
      some ((2 : Nat) ^ 32, [2 ^ 32, 4096].getD 0 0)
    rw [if_pos hc, if_pos rfl]

/-- Satisfiable: a thread fetching where the image holds nothing, or an instruction with no encoding on
    x86-64 (a displacement of `2 ^ 63`), traps and ends every thread (`SStep.udTrap`, step `.trap 0`),
    with every register and its flags cleared, as a faulting division does. -/
theorem udTrap_erfuellbar : ∃ s s', SStep (fun _ => none) genericOs shwZero s (.trap 0) s' ∧
      (∀ j t, s'.threads j = some t → t.done = true ∧ (∀ r, r ≠ .rsp → t.reg r = 0) ∧
        t.flags = cmpFlags 0 0) ∧
    ∃ s s', SStep (fun _ => some (.load .rax ⟨.rax, 2 ^ 63⟩)) genericOs shwZero s (.trap 0) s' ∧
      ∀ j t, s'.threads j = some t → (∀ r, r ≠ .rsp → t.reg r = 0) ∧ t.flags = cmpFlags 0 0 := by
  have henc : SInstr.encodable (.load .rax ⟨.rax, 2 ^ 63⟩) = false := rfl
  refine ⟨SState.start genericOs, _, SStep.udTrap rfl rfl rfl (Or.inl rfl) List.not_mem_nil, ?_,
    SState.start genericOs, _, SStep.udTrap rfl rfl rfl (Or.inr ⟨_, rfl, henc⟩) List.not_mem_nil, ?_⟩
  · intro j t hj
    change ((SState.start genericOs).threads j).map (fun u => { u with done := true, buf := if j = 0 then [] else u.buf, reg := fun _ => 0, flags := cmpFlags 0 0 }) = some t at hj
    cases h : (SState.start genericOs).threads j with
    | none => rw [h] at hj; cases hj
    | some u =>
      have hj0 : j = 0 := by
        by_contra hj0
        change (if j = 0 then some (Thread.start genericOs.startRegs genericOs.startFlags)
          else none) = some u at h
        rw [if_neg hj0] at h; cases h
      rw [h, Option.map_some] at hj
      injection hj with hj'
      rw [← hj']
      exact ⟨rfl, fun r hr => rfl, rfl⟩
  · intro j t hj
    change ((SState.start genericOs).threads j).map (fun u => { u with done := true, buf := if j = 0 then [] else u.buf, reg := fun _ => 0, flags := cmpFlags 0 0 }) = some t at hj
    cases h : (SState.start genericOs).threads j with
    | none => rw [h] at hj; cases hj
    | some u =>
      have hj0 : j = 0 := by
        by_contra hj0
        change (if j = 0 then some (Thread.start genericOs.startRegs genericOs.startFlags)
          else none) = some u at h
        rw [if_neg hj0] at h; cases h
      rw [h, Option.map_some] at hj
      injection hj with hj'
      rw [← hj']
      exact ⟨fun r hr => by
        rfl, rfl⟩

/-- Satisfiable: a load to an address outside every mapped range (none is mapped at the start)
    traps (`SStep.memTrap`, step `.trap 0`) and ends every thread with registers and flags cleared,
    as `udTrap` does. -/
theorem memTrap_erfuellbar : ∃ s s', SStep
    (fun _ => some (.load .rax { base := .rax, disp := 0 })) genericOs shwZero s (.trap 0) s' ∧
    ∀ j t, s'.threads j = some t → t.done = true ∧ (∀ r, r ≠ .rsp → t.reg r = 0) ∧
      t.flags = cmpFlags 0 0 := by
  have hbad : badAddr (SState.start genericOs)
      ((Thread.start genericOs.startRegs genericOs.startFlags).addr ({ base := .rax, disp := 0 } : Mem)) :=
    Or.inr fun ⟨b, len, hb, hle, hlt⟩ => List.not_mem_nil hb
  refine ⟨SState.start genericOs, _, SStep.memTrap rfl rfl rfl rfl (Or.inl ⟨.rax, rfl⟩) hbad
    List.not_mem_nil, ?_⟩
  intro j t hj
  change ((SState.start genericOs).threads j).map (fun u => { u with
                done := true, buf := if j = 0 then [] else u.buf,
                reg := fun _ => 0, flags := cmpFlags 0 0 }) = some t at hj
  cases h : (SState.start genericOs).threads j with
  | none => rw [h] at hj; cases hj
  | some u =>
    have hj0 : j = 0 := by
      by_contra hj0
      change (if j = 0 then some (Thread.start genericOs.startRegs genericOs.startFlags)
                else none) = some u at h
      rw [if_neg hj0] at h; cases h
    rw [h, Option.map_some] at hj
    injection hj with hj'
    rw [← hj']
    exact ⟨rfl, fun r hr => rfl, rfl⟩

/-- Satisfiable: a signal ends the blocking call of the first thread (`SStep.intr`, step `.intr 0`)
    with `-EINTR` in `rax`, unblocked, past the `syscall`. -/
theorem intr_erfuellbar : ∃ s s', SStep (fun _ => some SInstr.syscall) genericOs shwZero s
      (.intr 0) s' ∧ ((s'.threads 0).map Thread.blocked = some false) ∧
    ((s'.threads 0).map (fun t => t.reg .rax) = some (wordMod - 4)) := by
  refine ⟨{ SState.start genericOs with
      threads := fun j => if j = 0 then
        some { Thread.start genericOs.startRegs genericOs.startFlags with blocked := true } else none },
    _, SStep.intr rfl rfl rfl rfl rfl rfl List.not_mem_nil, rfl, rfl⟩

/-- Satisfiable: a call whose read range lies outside every mapped range is answered `-EFAULT`
    without stores (`SStep.call` with `genericOs`, answer `2 ^ 64 - 14`). -/
theorem efault_erfuellbar : ∃ s s', SStep (fun _ => some SInstr.syscall) genericOs shwZero s
      (.call 0 1 [0, 0, 0, 0, 8, 0] (2 ^ 64 - 14) []) s' := by
  have hpos : (0 : Nat) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (by omega) (Nat.le_self_pow (Nat.ne_of_gt (by omega : 64 > 0)) 2)
  refine ⟨{ SState.start genericOs with
      threads := fun j => if j = 0 then
        some (((Thread.start genericOs.startRegs genericOs.startFlags).set .rax 1).set .r8 8) else none },
    _, @SStep.call _ genericOs shwZero _ 0 (2 ^ 64 - 14)
      (((Thread.start genericOs.startRegs genericOs.startFlags).set .rax 1).set .r8 8) []
      rfl rfl rfl ?_ ?_ ?_ ?_ (Nat.sub_lt hpos (by decide)) ?_ ?_ List.not_mem_nil (genericOs_awaits (by decide))⟩
  · show genericOs.stops 1 [0, 0, 0, 0, 8, 0] ≠ some 0
    change (if (1 : Nat) = 8 then some ([0, 0, 0, 0, 8, 0].getD 0 0) else none) ≠ some 0
    rw [if_neg (by decide : ¬ ((1 : Nat) = 8))]
    intro h; cases h
  · intro h
    change (if (1 : Nat) = 3 then some ([0, 0, 0, 0, 8, 0].getD 0 0, [0, 0, 0, 0, 8, 0].getD 1 0)
      else none).isSome = true at h
    rw [if_neg (by decide : ¬ ((1 : Nat) = 3))] at h; cases h
  · intro n h
    change (none : Option Nat) = some n at h; cases h
  · intro hb; change (false = true) at hb; cases hb
  · intro p hp; cases hp
  · exact ⟨rfl, rfl⟩

/-- The end-state legs at the trace end are satisfiable on the empty trace, with any final state. -/
theorem noLeak_erasure_erfuellbar (img : SImage) (s : SState) : NoLeak [] img s ∧ Erasure [] img s := by
  have hends : ∀ i k, ¬ (STrace.ends [] i k ∨ STrace.endsEnd [] s i k) := by
    intro i k h
    rcases h with (⟨_, _, _, _, _, _, htr, -, -⟩ | ⟨_, _, htr, -, -⟩ | ⟨_, _, htr, -, -⟩) |
      (⟨_, _, _, _, _, _, htr, -, -, -⟩ | ⟨_, _, htr, -, -, -⟩ | ⟨_, _, htr, -, -, -⟩) <;>
      rw [List.getElem?_nil] at htr <;> cases htr
  constructor
  · constructor
    · intro i k base h
      rcases h with ⟨h, _⟩ | ⟨_, h, _⟩
      · exact (hends i k h).elim
      · cases h
    · intro i k h
      rcases h with h | h | ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, h, _⟩
      · exact (hends i k (Or.inl h)).elim
      · exact (hends i k (Or.inr h)).elim
      · rw [List.getElem?_nil] at h
        cases h
      · cases h
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro f base c size label hf
      rcases hf with ⟨_, hf⟩ | hf | hf <;> cases hf
    · intro f base c size label hf
      cases hf
    · intro i st k n args r ps htr
      rw [List.getElem?_nil] at htr; cases htr
    · intro i k kt st htr
      rw [List.getElem?_nil] at htr; cases htr
    · intro i k d' hthread
      cases hthread

/-- A dead thread still holding one buffered store, for `sampleBufDead_erfuellbar`. -/
def deadBufThread : Thread :=
  { Thread.start genericOs.startRegs genericOs.startFlags with done := true, buf := [⟨0, [7]⟩] }

/-- Satisfiable: a dead thread's buffered store is sampleable until it has drained, as a live thread's is. -/
theorem sampleBufDead_erfuellbar : ∃ (s : SState) (hw : SHw),
    (s.sampleOf hw 0 none (.buf 0 0 0)).isSome = true ∧
    ∃ t, s.threads 0 = some t ∧ t.done = true ∧ t.buf ≠ [] := by
  refine ⟨{ SState.start genericOs with threads := fun j => if j = 0 then some deadBufThread else none },
    { shwZero with sampling := true }, rfl, deadBufThread, rfl, rfl, ?_⟩
  intro h; cases h

/-- An answer arrives on a processor of every store-buffer depth: a call a thread with an empty store buffer makes
    on one hardware is made with the same answer, the same stores of the host and the same state after it on every
    other one that differs in the depth of the buffer. -/
theorem SStep.call_every_depth {code : Nat → Option SInstr} {os : Os} {hw : SHw} {s s' : SState} {k n r : Nat}
    {args : List Nat} {ps : List Pending} {t : Thread} (d : Option Nat) (ht : s.threads k = some t)
    (hb : t.buf = []) (h : SStep code os hw s (.call k n args r ps) s') :
    SStep code os { hw with bufLimit := d } s (.call k n args r ps) s' := by
  cases h with
  | call h1 h2 h3 h4 h5 _ h7 h8 h9 h10 h11 h12 =>
    rw [ht] at h1; cases h1
    exact .call ht h2 h3 h4 h5 (fun m _ => by rw [hb]; exact Nat.zero_le _) h7 h8 h9 h10 h11 h12

/-- A thread may finish every earlier store before a call: the buffer drains in as many steps as it holds stores. -/
theorem drains_before_call {code : Nat → Option SInstr} {os : Os} {hw : SHw} {k : Nat} :
    ∀ (ps : List Pending) (s : SState) (t : Thread), s.threads k = some t → t.buf = ps →
      ∃ s' t', Relation.ReflTransGen (fun a b => ∃ p, SStep code os hw a (.drain k p) b) s s' ∧
        s'.threads k = some t' ∧ t'.buf = [] ∧ t'.reg = t.reg ∧ t'.rip = t.rip
  | [], s, t, ht, hb => ⟨s, t, .refl, ht, hb, rfl, rfl⟩
  | p :: ps, s, t, ht, hb => by
    obtain ⟨st, h, hst⟩ : ∃ st, SStep code os hw s (.drain k p) st ∧ st.threads k = some { t with buf := ps } :=
      ⟨_, .drain ht hb, if_pos rfl⟩
    obtain ⟨s', t', h1, h2, h3, h4, h5⟩ := drains_before_call ps st { t with buf := ps } hst rfl
    exact ⟨s', t', .head ⟨p, h⟩ h1, h2, h3, h4, h5⟩

end Gabbro.Core.S
