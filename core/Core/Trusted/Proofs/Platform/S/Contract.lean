module

public import Core.Trusted.Platform.S.Contract
public import Core.Trusted.Platform.S.Legs
public import Core.Trusted.Platform.S.Machine

@[expose] public section

namespace Gabbro.Core.S

/-- What a blind host may not learn of an entry is no reading of a clock. -/
theorem readings_blind {hist hist' : HostHist} (h : HistBlindEq blindContract hist hist') (c : Nat) :
    readings genericContract.io hist c = readings genericContract.io hist' c := by
  have key : ∀ l : HostHist, readings genericContract.io (l.map (blindBlankEntry blindContract.io)) c =
      readings genericContract.io l c := by
    intro l
    rw [readings, readings, List.foldl_map]
    congr 1
    funext t e
    obtain ⟨k, n, args, r, ps⟩ := e
    by_cases hn : n = 1
    · subst hn
      rfl
    · have h1 : blindBlankEntry blindContract.io (k, n, args, r, ps) = (k, n, args, r, ps) := by
        show (if (if n = 1 then some (args.getD 0 0, args.getD 1 0, args.getD 2 0) else none).isSome = true then _
          else _) = _
        rw [if_neg hn]
        rfl
      rw [h1]
  rw [← key hist, ← key hist', show hist.map (blindBlankEntry blindContract.io) = _ from h]

/-- The generic host reads a clock that never goes back within a start, whatever the text selects. -/
theorem genericOs_time {hist : HostHist} {n : Nat} {args : List Nat} {view : Bytes} {mapped : List (Nat × Nat)}
    {r : Nat} {ps : List Pending} (hn : genericContract.io.times n = true)
    (h : genericOs.answer hist n args view mapped r ps) :
    ClockGoes 2 (readings genericContract.io hist (args.getD 0 0)) r := by
  have hn' : n = 12 := eq_of_beq hn
  subst hn'
  exact h.2.1

theorem osOk_genericOs : OsOk genericContract genericOs ∧ OsOk blindContract genericOs := by
  have hpos : 0 < 2 ^ 64 := Nat.lt_of_lt_of_le (by decide) (Nat.le_self_pow (Nat.ne_of_gt (by decide : 64 > 0)) 2)
  have hg : OsOk genericContract genericOs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
              · refine ⟨if n = 12 then 2 ^ 64 - 1 else 0, [], rfl, ?_⟩
                rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h5]
                by_cases h9 : n = 9
                · subst h9
                  exact hpos
                rw [if_neg h9]
                by_cases h12 : n = 12
                · rw [if_pos h12, if_pos h12]
                  exact ⟨fun _ _ _ => Nat.min_le_right _ _, Nat.sub_lt hpos (by decide)⟩
                · rw [if_neg h12, if_neg h12]
    · intro hist n args view mapped r ps h
      obtain ⟨-, hcond⟩ := h
      by_cases h0 : n = 0
      · rwa [if_pos h0] at hcond
      · by_cases h1 : n = 1
        · rw [if_neg h0, if_pos h1] at hcond
          by_cases hc : covered mapped (args.getD 3 0) (args.getD 4 0) = true
          · rw [if_pos hc] at hcond; rw [hcond]; exact Nat.mod_lt _ hpos
          · rw [if_neg hc] at hcond; rw [hcond]; exact Nat.sub_lt hpos (by decide)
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
              · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h5] at hcond
                split at hcond
                · exact hcond
                · split at hcond
                  · exact hcond.2
                  · rw [hcond]; exact hpos
    · intro hist n args view view' mapped r r' ps ps' hinput hanswer _ hr' _ hps'
      have hn0 : n = 0 ∨ n = 9 := by
        by_contra hn
        change (if n = 0 then some (args.getD 0 0) else if n = 9 ∧ args.getD 2 0 ≠ 0 then
          some (args.getD 0 0) else none).isSome = true at hinput
        rw [if_neg fun h => hn (.inl h), if_neg fun h => hn (.inr h.1)] at hinput; cases hinput
      obtain ⟨hps, -⟩ := hanswer
      subst hps
      have hps' : ps' = [] := by
        rcases hps' with h | h
        · exact List.map_eq_nil_iff.mp h
        · exact h
      subst hps'
      refine ⟨rfl, ?_⟩
      rcases hn0 with rfl | rfl
      · rw [if_pos rfl]; exact hr'
      · rw [if_neg (Nat.ne_of_gt (by decide : 9 > 0)), if_neg (Nat.ne_of_gt (by decide : 9 > 1)),
          if_neg (Nat.ne_of_gt (by decide : 9 > 2)), if_neg (Nat.ne_of_gt (by decide : 9 > 3)),
          if_neg (Nat.ne_of_gt (by decide : 9 > 5)), if_pos rfl]
        exact hr'
    · intro hist n args v v' mapped r ps hinput hsame hanswer
      have hn0 : n ≠ 0 := by
        intro hn; subst hn
        change (some (args.getD 0 0) : Option Nat) = none at hinput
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
    · intro _ n args e sp h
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
        if_neg (Nat.ne_of_gt (by decide : 8 > 5)), if_neg (Nat.ne_of_lt (by decide : 8 < 9))] at hcond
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
    · intro _ _ _ _ _ _; rfl
    · intro hist n args view mapped r ps hrevoke hanswer
      have hn7 : n = 7 := by
        by_contra hn
        change (if n = 7 then some (args.getD 0 0, args.getD 1 0) else none).isSome = true at hrevoke
        rw [if_neg hn] at hrevoke; cases hrevoke
      subst hn7
      obtain ⟨-, hcond⟩ := hanswer
      rwa [if_neg (Nat.ne_of_gt (by decide : 7 > 0)), if_neg (Nat.ne_of_gt (by decide : 7 > 1)),
        if_neg (Nat.ne_of_gt (by decide : 7 > 2)), if_neg (Nat.ne_of_gt (by decide : 7 > 3)),
        if_neg (Nat.ne_of_gt (by decide : 7 > 5)), if_neg (Nat.ne_of_lt (by decide : 7 < 9))] at hcond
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
    · intro _
      rfl
    · intro hfs
      cases hfs
    · intro hb
      cases hb
    · intro hist n args view mapped r ps a len hanswer hreads hcov
      obtain ⟨hps, hcond⟩ := hanswer
      have hn1 : n = 1 := by
        by_contra hn
        change (if n = 1 then some (args.getD 3 0, args.getD 4 0) else none) = some (a, len) at hreads
        rw [if_neg hn] at hreads; cases hreads
      subst hn1
      change (some (args.getD 3 0, args.getD 4 0)) = some (a, len) at hreads
      simp only [Option.some.injEq, Prod.mk.injEq] at hreads
      obtain ⟨h1, h2⟩ := hreads
      subst h1; subst h2
      rw [if_neg (Nat.ne_of_gt (by decide : (1 : Nat) > 0)), if_pos rfl,
        if_neg (fun hc => Bool.false_ne_true (hcov ▸ hc))] at hcond
      exact Or.inl ⟨hcond, hps⟩
    · rfl
    · intro hist n args view mapped r ps hanswer _ p hp
      obtain ⟨hps, -⟩ := hanswer
      subst hps; cases hp
    · intro n args
      refine ⟨rfl, fun hl => ?_⟩
      change decide (n = 9 ∧ args.getD 2 0 ≠ 0) = true at hl
      rw [decide_eq_true_eq] at hl
      obtain ⟨rfl, h2⟩ := hl
      refine ⟨?_, rfl⟩
      show (if 9 = 0 then some (args.getD 0 0) else if 9 = 9 ∧ args.getD 2 0 ≠ 0 then
        some (args.getD 0 0) else none).isSome = true
      rw [if_neg (Nat.ne_of_gt (by decide : 9 > 0)), if_pos ⟨rfl, h2⟩]
      rfl
    · exact fun n args => rfl
    · rfl
    · exact fun n args => rfl
    · exact nofun
  refine ⟨hg, ⟨hg.total, hg.answerWord, hg.inputsFree, hg.readsOnly, hg.stores, hg.spawns, hg.exits,
    hg.stops, hg.spawnAnswers, hg.spawnFails, hg.stopAnswer, hg.mapsFixed, hg.persists, ?_,
    fun _ _ _ _ _ _ => rfl, hg.revokeAnswer, hg.keepsRegs, hg.keepsFlags, hg.mapsAgree, hg.fixedAgree, hg.blocksAgree,
    hg.disjointMaps, hg.freshRandom, hg.zeroesMaps, hg.fairSched, ?_, hg.faultAnswer,
    hg.signalsAgree, hg.fillFault, hg.looksAgree, hg.unmapsAgree, hg.loads, hg.awaitsAgree, nofun⟩⟩
  intro hist hist' n args args' view mapped r ps hsame hblind _ hlen hagree hanswer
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
    rw [readings_blind hsame] at hcond
    exact ⟨rfl, hcond⟩
  · intro hb n args hout
    have hn1 : n = 1 := by
      by_contra hn
      change (if n = 1 then some (args.getD 0 0, args.getD 1 0, args.getD 2 0) else none).isSome = true at hout
      rw [if_neg hn] at hout
      cases hout
    subst hn1
    rfl

/-- The generic host waits for a thread only at its waiting call. -/
theorem genericOs_awaits {n : Nat} {args : List Nat} (h : n ≠ 11) {p : Nat → Prop} :
    ∀ j, genericOs.awaits n args = some j → p j := fun j hj => by
  have h1 : genericOs.awaits n args = none := if_neg h
  rw [h1] at hj; cases hj

end Gabbro.Core.S
