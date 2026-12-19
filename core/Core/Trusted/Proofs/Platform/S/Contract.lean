module

public import Core.Trusted.Platform.S.Contract
public import Core.Trusted.Platform.S.Legs
public import Core.Trusted.Platform.S.Machine

@[expose] public section

namespace Gabbro.Core.S

theorem osOk_genericOs : OsOk genericContract genericOs ∧ OsOk blindContract genericOs := by
  have hpos : 0 < 2 ^ 64 := Nat.lt_of_lt_of_le (by decide) (Nat.le_self_pow (Nat.ne_of_gt (by decide : 64 > 0)) 2)
  have hg : OsOk genericContract genericOs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hist n args view mapped
      by_cases h0 : n = 0
      · exact ⟨0, [], rfl, by rw [if_pos h0]; exact hpos⟩
      · by_cases h1 : n = 1
        · exact ⟨_, [], rfl, by rw [if_neg h0, if_pos h1]⟩
        · by_cases h2 : n = 2
          · subst h2
            by_cases hex : ∃ a, 2 ^ 32 ≤ a ∧ a % 4096 = 0 ∧ a + args.getD 0 0 ≤ 2 ^ 47 ∧
                ∀ a' len', (a', len') ∈ mapped → a + args.getD 0 0 ≤ a' ∨ a' + len' ≤ a
            · obtain ⟨a, ha⟩ := hex
              refine ⟨a, [], rfl, ?_⟩
              rw [if_neg h0, if_neg h1, if_pos rfl]
              exact Or.inl ⟨a, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, rfl⟩
            · refine ⟨0, [], rfl, ?_⟩
              rw [if_neg h0, if_neg h1, if_pos rfl]
              exact Or.inr ⟨rfl, hex⟩
          · by_cases h3 : n = 3
            · exact ⟨0, [], rfl, by rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3]; exact hpos⟩
            · by_cases h5 : n = 5
              · exact ⟨_, [], rfl, by rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h5]⟩
              · exact ⟨0, [], rfl, by rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h5]⟩
    · intro hist n args view mapped r ps h
      obtain ⟨-, hcond⟩ := h
      by_cases h0 : n = 0
      · rwa [if_pos h0] at hcond
      · by_cases h1 : n = 1
        · rw [if_neg h0, if_pos h1] at hcond; rw [hcond]; exact Nat.mod_lt _ hpos
        · by_cases h2 : n = 2
          · subst h2
            rw [if_neg h0, if_neg h1, if_pos rfl] at hcond
            have h47 : (2 : Nat) ^ 47 < 2 ^ 64 := by omega
            rcases hcond with ⟨a, -, -, hle, -, rfl⟩ | ⟨rfl, -⟩
            · omega
            · exact hpos
          · by_cases h3 : n = 3
            · rwa [if_neg h0, if_neg h1, if_neg h2, if_pos h3] at hcond
            · by_cases h5 : n = 5
              · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h5] at hcond
                by_cases hv : (args.getD 0 0 % 4096 = 0 ∧ 2 ^ 32 ≤ args.getD 0 0 ∧
                    args.getD 0 0 + args.getD 1 0 ≤ 2 ^ 47)
                · rw [if_pos hv] at hcond; rw [hcond]; exact Nat.mod_lt _ hpos
                · rw [if_neg hv] at hcond
                  by_cases he : args.getD 0 0 = 2 ^ 64 - 22
                  · rw [if_pos he] at hcond; rw [hcond]; exact Nat.sub_lt hpos (by decide)
                  · rw [if_neg he] at hcond; rw [hcond]; exact Nat.sub_lt hpos (by decide)
              · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h5] at hcond; rw [hcond]; exact hpos
    · intro hist n args view view' mapped r r' ps ps' hinput hanswer hr' _ hps'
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
    · intro hist n args v v' mapped r ps hinput hsame hanswer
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
      · by_cases h2 : n = 2
        · subst h2
          rw [if_neg hn0, if_neg h1, if_pos rfl] at hcond ⊢
          exact hcond
        · by_cases h3 : n = 3
          · subst h3; rwa [if_neg hn0, if_neg h1, if_neg h2, if_pos rfl] at hcond
          · by_cases h5 : n = 5
            · subst h5; rwa [if_neg hn0, if_neg h1, if_neg h2, if_neg h3, if_pos rfl] at hcond
            · rw [if_neg hn0, if_neg h1, if_neg h2, if_neg h3, if_neg h5] at hcond ⊢; exact hcond
    · intro hist n args view mapped r ps hanswer p hp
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
    · intro hist n args view mapped r hspawn hr
      have hn3 : n = 3 := by
        by_contra hn
        change (if n = 3 then some (args.getD 0 0, args.getD 1 0) else none).isSome = true at hspawn
        rw [if_neg hn] at hspawn; cases hspawn
      subst hn3
      exact ⟨[], rfl, by rw [if_neg (Nat.ne_of_gt (by decide : 3 > 0)), if_neg (Nat.ne_of_gt (by decide : 3 > 1)), if_neg (Nat.ne_of_gt (by decide : 3 > 2)), if_pos rfl]; exact hr⟩
    · intro hist n args view mapped r ps hspawns hspawn hanswer
      change decide (n = 3) = true at hspawns
      rw [decide_eq_true_eq] at hspawns
      subst hspawns
      change (if 3 = 3 then some (args.getD 0 0, args.getD 1 0) else none) = none at hspawn
      rw [if_pos rfl] at hspawn; cases hspawn
    · intro hist n args view mapped r ps hstops hanswer
      change decide (n = 8) = true at hstops
      rw [decide_eq_true_eq] at hstops
      subst hstops
      obtain ⟨-, hcond⟩ := hanswer
      rwa [if_neg (Nat.ne_of_gt (by decide : 8 > 0)), if_neg (Nat.ne_of_gt (by decide : 8 > 1)),
        if_neg (Nat.ne_of_gt (by decide : 8 > 2)), if_neg (Nat.ne_of_gt (by decide : 8 > 3)),
        if_neg (Nat.ne_of_gt (by decide : 8 > 5))] at hcond
    · intro hist n args view mapped r ps hfixed hanswer hr
      change decide (n = 5) = true at hfixed
      rw [decide_eq_true_eq] at hfixed
      subst hfixed
      obtain ⟨-, hcond⟩ := hanswer
      rw [if_neg (Nat.ne_of_gt (by decide : 5 > 0)), if_neg (Nat.ne_of_gt (by decide : 5 > 1)),
        if_neg (Nat.ne_of_gt (by decide : 5 > 2)), if_neg (Nat.ne_of_gt (by decide : 5 > 3)),
        if_pos rfl] at hcond
      by_cases hv : (args.getD 0 0 % 4096 = 0 ∧ 2 ^ 32 ≤ args.getD 0 0 ∧
          args.getD 0 0 + args.getD 1 0 ≤ 2 ^ 47)
      · show (if (5 = 2 ∨ 5 = 5 ∧ r = args.getD 0 0) ∧ 2 ^ 32 ≤ r ∧ r % 4096 = 0 ∧
            r + args.getD (if 5 = 2 then 0 else 1) 0 ≤ 2 ^ 47
          then some (r, args.getD (if 5 = 2 then 0 else 1) 0) else none) ≠ none
        rw [if_pos]
        · intro h; cases h
        · refine ⟨Or.inr ⟨rfl, hr⟩, ?_, ?_, ?_⟩
          · rw [hr]; exact hv.2.1
          · rw [hr]; exact hv.1
          · rw [hr, if_neg (by decide : ¬ ((5 : Nat) = 2))]
            exact hv.2.2
      · rw [if_neg hv] at hcond
        exfalso
        by_cases he : args.getD 0 0 = 2 ^ 64 - 22
        · rw [if_pos he] at hcond
          rw [hr, he] at hcond
          have hbig : 22 ≤ 2 ^ 64 := by
            have h1 : (22 : Nat) ≤ 2 ^ 12 := by omega
            have h2 : (2 : Nat) ^ 12 ≤ 2 ^ 12 * 2 ^ 52 :=
              Nat.le_mul_of_pos_right _ (Nat.one_le_pow 52 2 (by omega))
            rw [← Nat.pow_add] at h2
            exact le_trans h1 h2
          omega
        · rw [if_neg he] at hcond
          rw [hr] at hcond
          exact he hcond
    · intro x; rfl
    · intro hist _ n args args' view mapped r ps _ hblind _ hlen hagree hanswer
      cases hblind
    · intro hist n args view mapped r ps hrevoke hanswer
      have hn7 : n = 7 := by
        by_contra hn
        change (if n = 7 then some (args.getD 0 0, args.getD 1 0) else none).isSome = true at hrevoke
        rw [if_neg hn] at hrevoke; cases hrevoke
      subst hn7
      obtain ⟨-, hcond⟩ := hanswer
      rwa [if_neg (Nat.ne_of_gt (by decide : 7 > 0)), if_neg (Nat.ne_of_gt (by decide : 7 > 1)),
        if_neg (Nat.ne_of_gt (by decide : 7 > 2)), if_neg (Nat.ne_of_gt (by decide : 7 > 3)),
        if_neg (Nat.ne_of_gt (by decide : 7 > 5))] at hcond
    · intro n args regs f r _
      rfl
    · intro n args regs f _
      rfl
    · intro n args r; rfl
    · intro n; rfl
    · intro n args; rfl
    · intro hist n args view mapped r ps a len a' len' hanswer hmaps hmem
      obtain ⟨-, hcond⟩ := hanswer
      have hm : genericOs.maps n args r = if (n = 2 ∨ n = 5 ∧ r = args.getD 0 0) ∧ 2 ^ 32 ≤ r ∧ r % 4096 = 0 ∧
          r + args.getD (if n = 2 then 0 else 1) 0 ≤ 2 ^ 47
          then some (r, args.getD (if n = 2 then 0 else 1) 0) else none := rfl
      rw [hm] at hmaps
      by_cases hc : (n = 2 ∨ n = 5 ∧ r = args.getD 0 0) ∧ 2 ^ 32 ≤ r ∧ r % 4096 = 0 ∧
          r + args.getD (if n = 2 then 0 else 1) 0 ≤ 2 ^ 47
      · rcases hc.1 with h2 | ⟨h5, -⟩
        · subst h2
          rw [if_pos hc, if_pos rfl] at hmaps
          simp only [Option.some.injEq, Prod.mk.injEq] at hmaps
          obtain ⟨rfl, rfl⟩ := hmaps
          rw [if_neg (by decide : ¬ ((2 : Nat) = 0)), if_neg (by decide : ¬ ((2 : Nat) = 1)),
            if_pos rfl] at hcond
          rcases hcond with ⟨a, -, -, -, hdisj, rfl⟩ | ⟨rfl, -⟩
          · exact Or.inr (hdisj a' len' hmem)
          · exact absurd hc.2.1 (by omega)
        · subst h5
          exact Or.inl rfl
      · rw [if_neg hc] at hmaps; cases hmaps
    · intro hfr
      cases hfr
    · intro hfs
      cases hfs
    · intro hb
      cases hb
  refine ⟨hg, ⟨hg.total, hg.answerWord, hg.inputsFree, hg.readsOnly, hg.stores, hg.spawns, hg.exits,
    hg.stops, hg.spawnAnswers, hg.spawnFails, hg.stopAnswer, hg.mapsFixed, hg.persists, ?_,
    hg.revokeAnswer, hg.keepsRegs, hg.keepsFlags, hg.mapsAgree, hg.fixedAgree, hg.blocksAgree,
    hg.disjointMaps, hg.freshRandom, hg.fairSched, ?_⟩⟩
  intro hist hist' n args args' view mapped r ps _ hblind _ hlen hagree hanswer
  obtain ⟨hps, hcond⟩ := hanswer
  subst hps
  by_cases hn1 : n = 1
  · subst hn1
    have hn0 : (1 : Nat) ≠ 0 := Nat.ne_of_gt (by decide : 1 > 0)
    rw [if_neg hn0, if_pos rfl] at hcond
    refine ⟨rfl, ?_⟩
    rw [if_neg hn0, if_pos rfl, hcond]
    have heq : ∀ j, j ≠ 2 → args.getD j 0 = args'.getD j 0 := by
      intro j hj
      have h := hagree j (by
        intro hc
        obtain ⟨-, hc2⟩ := hc
        change (some 2) = some j at hc2
        injection hc2 with hc3
        exact hj hc3.symm)
      show (args[j]?).getD 0 = (args'[j]?).getD 0
      rw [h]
    rw [heq 0 (Nat.ne_of_lt (by decide : 0 < 2)), heq 1 (Nat.ne_of_lt (by decide : 1 < 2)), heq 3 (Nat.ne_of_gt (by decide : 3 > 2)), heq 4 (Nat.ne_of_gt (by decide : 4 > 2))]
  · have hargs : args = args' := by
      apply List.ext_getElem?
      intro j
      exact hagree j (by
        intro hc
        obtain ⟨hc1, -⟩ := hc
        change (if n = 1 then some (args.getD 0 0, args.getD 1 0, args.getD 2 0) else none).isSome = true at hc1
        rw [if_neg hn1] at hc1
        cases hc1)
    subst hargs
    exact ⟨rfl, hcond⟩
  · intro hb n args hout
    have hn1 : n = 1 := by
      by_contra hn
      change (if n = 1 then some (args.getD 0 0, args.getD 1 0, args.getD 2 0) else none).isSome = true at hout
      rw [if_neg hn] at hout
      cases hout
    subst hn1
    rfl

/-- A contract over either catalogue `io` (whose start and exit calls are the catalogue's `3` and `4`) is
    kept by the generic host with the contract's own persistent range: every field transfers from the
    catalogue proof, only `persists` reads the range. -/
theorem osOk_erfuellbar (c : OsContract)
    (hc : c.io = genericContract.io ∨ c.io = blindContract.io)
    (h3 : c.spawnCall = 3) (h4 : c.exitCall = 4) : ∃ os, OsOk c os := by
  have transfer : ∀ {c₀ : OsContract}, OsOk c₀ genericOs → c.io = c₀.io →
      c₀.spawnCall = 3 → c₀.exitCall = 4 → c₀.io.input = genericContract.io.input →
      OsOk c { genericOs with persistent := c.persistent } := by
    intro c₀ hg hio h3₀ h4₀ hinput0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hg.total
    · exact hg.answerWord
    · intro hist n args view view' mapped r r' ps ps' hinput hanswer hr' hbytes hps'
      rw [hio] at hinput
      exact hg.inputsFree hist n args view view' mapped r r' ps ps' hinput hanswer hr' hbytes hps'
    · intro hist n args v v' mapped r ps hinput hsame hanswer
      rw [hio] at hinput
      have hsame' : SameReads c₀ n args v v' := by
        intro a b len hr hab hlt
        exact hsame a b len (by rwa [← hio] at hr) hab hlt
      exact hg.readsOnly hist n args v v' mapped r ps hinput hsame' hanswer
    · intro hist n args view mapped r ps hanswer p hp
      rw [hio]
      exact hg.stores hist n args view mapped r ps hanswer p hp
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
      have hn0 : n = 0 := by
        by_contra hn
        change (if n = 0 then some (args.getD 0 0) else none).isSome = true at hinput
        rw [if_neg hn] at hinput; cases hinput
      subst hn0
      obtain ⟨hps, hcond⟩ := hanswer
      exact ⟨hps, by rw [if_pos rfl]; exact hcond⟩
    · intro _
      exact ⟨rfl, Nat.zero_lt_one⟩
    · intro hb n args hout
      rw [hio] at hb hout ⊢
      exact hg.blindPayload hb n args hout
  rcases hc with hc | hc
  · exact ⟨_, transfer osOk_genericOs.1 hc rfl rfl rfl⟩
  · exact ⟨_, transfer osOk_genericOs.2 hc rfl rfl rfl⟩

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
      rfl rfl rfl ?_ ?_ ?_ ?_ hpos ?_ ?_ List.not_mem_nil, rfl, rfl⟩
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
    with every register but `rsp` and the flags cleared, as a faulting division does. -/
theorem udTrap_erfuellbar : ∃ s s', SStep (fun _ => none) genericOs shwZero s (.trap 0) s' ∧
      (∀ j t, s'.threads j = some t → t.done = true ∧ (∀ r, r ≠ .rsp → t.reg r = 0) ∧
        t.flags = cmpFlags 0 0) ∧
    ∃ s s', SStep (fun _ => some (.load .rax ⟨.rax, 2 ^ 63⟩)) genericOs shwZero s (.trap 0) s' ∧
      ∀ j t, s'.threads j = some t → (∀ r, r ≠ .rsp → t.reg r = 0) ∧ t.flags = cmpFlags 0 0 := by
  have henc : SInstr.encodable (.load .rax ⟨.rax, 2 ^ 63⟩) = false := rfl
  refine ⟨SState.start genericOs, _, SStep.udTrap rfl rfl rfl (Or.inl rfl) List.not_mem_nil, ?_,
    SState.start genericOs, _, SStep.udTrap rfl rfl rfl (Or.inr ⟨_, rfl, henc⟩) List.not_mem_nil, ?_⟩
  · intro j t hj
    change ((SState.start genericOs).threads j).map (fun u => { u with done := true, buf := if j = 0 then [] else u.buf, reg := fun q => if q = .rsp then u.reg q else 0, flags := cmpFlags 0 0 }) = some t at hj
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
      exact ⟨rfl, fun r hr => by
        show (if r = .rsp then u.reg r else 0) = 0; rw [if_neg hr], rfl⟩
  · intro j t hj
    change ((SState.start genericOs).threads j).map (fun u => { u with done := true, buf := if j = 0 then [] else u.buf, reg := fun q => if q = .rsp then u.reg q else 0, flags := cmpFlags 0 0 }) = some t at hj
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
        show (if r = .rsp then u.reg r else 0) = 0; rw [if_neg hr], rfl⟩

/-- The end-state legs at the trace end are satisfiable on the empty trace, with any final state. -/
theorem noLeak_erasure_erfuellbar (img : SImage) (s : SState) : NoLeak [] img s ∧ Erasure [] img s := by
  constructor
  · intro i k base hends
    rcases hends with (⟨_, _, _, _, _, _, htr, -, -⟩ | ⟨_, _, htr, -, -⟩ | ⟨_, _, htr, -, -⟩) |
      (⟨_, _, _, _, _, _, htr, -, -, -⟩ | ⟨_, _, htr, -, -, -⟩ | ⟨_, _, htr, -, -, -⟩) <;>
      rw [List.getElem?_nil] at htr <;> cases htr
  · constructor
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

end Gabbro.Core.S
