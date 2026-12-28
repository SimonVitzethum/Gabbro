module

public import Core.Trusted.Platform.S.Relational
public import Core.Trusted.Proofs.Platform.S.Contract

/-
  A host that keeps the blind contract and tells a secret answer all the same: it answers a send with the answer it gave
  to the last question. The contract hides what the program sends from the later answers of the host, not what the host
  itself brought in. So a run and its secret-free run cannot make the same call and get the same answer.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- The answer to the last question in a history. -/
def told (h : HostHist) : Nat :=
  h.foldl (fun x e => if (blindContract.io.input e.2.1 e.2.2.1).isSome = true then e.2.2.2.1 else x) 0

/-- The generic host, but it answers a send with the answer to the last question. -/
def tellOs : Os :=
  { genericOs with
    answer := fun hist n args view mapped r ps =>
      if n = 1 ∧ covered mapped (args.getD 3 0) (args.getD 4 0) = true then ps = [] ∧ r = told hist % 2 ^ 64
      else genericOs.answer hist n args view mapped r ps }

theorem told_blind {h h' : HostHist} (he : HistBlindEq blindContract h h') : told h = told h' := by
  have key : ∀ l : HostHist, told (l.map (blindBlankEntry blindContract.io)) = told l := by
    intro l
    rw [told, told, List.foldl_map]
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
  rw [← key h, ← key h', show h.map (blindBlankEntry blindContract.io) = _ from he]

theorem tellOs_other {hist : HostHist} {n : Nat} {args : List Nat} {view : Bytes} {mapped : List (Nat × Nat)}
    {r : Nat} {ps : List Pending} (hn : n ≠ 1) :
    tellOs.answer hist n args view mapped r ps = genericOs.answer hist n args view mapped r ps :=
  if_neg fun h => hn h.1

theorem tellOs_pos {hist : HostHist} {n : Nat} {args : List Nat} {view : Bytes} {mapped : List (Nat × Nat)}
    {r : Nat} {ps : List Pending} (hc : n = 1 ∧ covered mapped (args.getD 3 0) (args.getD 4 0) = true) :
    tellOs.answer hist n args view mapped r ps ↔ ps = [] ∧ r = told hist % 2 ^ 64 := iff_of_eq (if_pos hc)

theorem tellOs_neg {hist : HostHist} {n : Nat} {args : List Nat} {view : Bytes} {mapped : List (Nat × Nat)}
    {r : Nat} {ps : List Pending} (hc : ¬ (n = 1 ∧ covered mapped (args.getD 3 0) (args.getD 4 0) = true)) :
    tellOs.answer hist n args view mapped r ps ↔ genericOs.answer hist n args view mapped r ps := iff_of_eq (if_neg hc)

theorem osOk_tellOs : OsOk blindContract tellOs := by
  have hg := osOk_genericOs.2
  have hpos : told [] % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (Nat.two_pow_pos 64)
  -- What holds of every answer of the generic host and of the answers to a send holds of every answer.
  have both : ∀ {hist n args view mapped r ps}, tellOs.answer hist n args view mapped r ps →
      (n = 1 ∧ covered mapped (args.getD 3 0) (args.getD 4 0) = true ∧ ps = [] ∧ r = told hist % 2 ^ 64) ∨
        genericOs.answer hist n args view mapped r ps := by
    intro hist n args view mapped r ps h
    by_cases hc : n = 1 ∧ covered mapped (args.getD 3 0) (args.getD 4 0) = true
    · exact .inl ⟨hc.1, hc.2, (tellOs_pos hc).mp h⟩
    · exact .inr ((tellOs_neg hc).mp h)
  exact {
    total := fun hist n args view mapped => by
      by_cases hc : n = 1 ∧ covered mapped (args.getD 3 0) (args.getD 4 0) = true
      · exact ⟨_, [], (tellOs_pos hc).mpr ⟨rfl, rfl⟩⟩
      · obtain ⟨r, ps, h⟩ := hg.total hist n args view mapped
        exact ⟨r, ps, (tellOs_neg hc).mpr h⟩
    answerWord := fun hist n args view mapped r ps h => by
      rcases both h with ⟨-, -, -, rfl⟩ | h
      · exact Nat.mod_lt _ (Nat.two_pow_pos 64)
      · exact hg.answerWord _ _ _ _ _ _ _ h
    inputsFree := fun hist n args view view' mapped r r' ps ps' hi h => by
      have hn : n ≠ 1 := fun h => by rw [h] at hi; cases hi
      rw [tellOs_other hn] at h ⊢
      exact hg.inputsFree hist n args view view' mapped r r' ps ps' hi h
    readsOnly := fun hist n args v v' mapped r ps hi hs h => by
      by_cases hc : n = 1 ∧ covered mapped (args.getD 3 0) (args.getD 4 0) = true
      · exact (tellOs_pos hc).mpr ((tellOs_pos hc).mp h)
      · exact (tellOs_neg hc).mpr (hg.readsOnly hist n args v v' mapped r ps hi hs ((tellOs_neg hc).mp h))
    stores := fun hist n args view mapped r ps h => by
      rcases both h with ⟨-, -, rfl, -⟩ | h
      · exact fun _ hp => nomatch hp
      · exact hg.stores _ _ _ _ _ _ _ h
    spawns := hg.spawns
    exits := hg.exits
    stops := hg.stops
    spawnAnswers := fun hist n args view mapped r hs hr => by
      have hn : n ≠ 1 := fun h => by rw [h] at hs; cases hs
      obtain ⟨ps, h⟩ := hg.spawnAnswers hist n args view mapped r hs hr
      exact ⟨ps, by rw [tellOs_other hn]; exact h⟩
    spawnFails := fun hist n args view mapped r ps h1 h2 h => by
      have hn : n ≠ 1 := fun h => by rw [h] at h1; cases h1
      rw [tellOs_other hn] at h
      exact hg.spawnFails _ _ _ _ _ _ _ h1 h2 h
    stopAnswer := fun hist n args view mapped r ps h1 h => by
      have hn : n ≠ 1 := fun h => by rw [h] at h1; cases h1
      rw [tellOs_other hn] at h
      exact hg.stopAnswer _ _ _ _ _ _ _ h1 h
    mapsFixed := fun hist n args view mapped r ps h1 h => by
      have hn : n ≠ 1 := fun h => by rw [h] at h1; cases h1
      rw [tellOs_other hn] at h
      exact hg.mapsFixed _ _ _ _ _ _ _ h1 h
    persists := hg.persists
    blindAnswers := fun hist hist' n args args' view mapped r ps he hb hi hl ha h => by
      by_cases hc : n = 1 ∧ covered mapped (args.getD 3 0) (args.getD 4 0) = true
      · have at3 : ∀ j, j ≠ 2 → args.getD j 0 = args'.getD j 0 := fun j hj => by
          have h1 := ha j fun h => by
            have h2 : (if n = 1 then some 2 else none) = some j := h.2
            rw [if_pos hc.1] at h2
            exact hj (Option.some.inj h2).symm
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h1]
        have hc' : n = 1 ∧ covered mapped (args'.getD 3 0) (args'.getD 4 0) = true := by
          rw [← at3 3 nofun, ← at3 4 nofun]
          exact hc
        have h1 := (tellOs_pos hc).mp h
        rw [told_blind he] at h1
        exact (tellOs_pos hc').mpr h1
      · have hc' : ¬ (n = 1 ∧ covered mapped (args'.getD 3 0) (args'.getD 4 0) = true) := by
          rintro ⟨hn, h2⟩
          have at3 : ∀ j, j ≠ 2 → args.getD j 0 = args'.getD j 0 := fun j hj => by
            have h1 := ha j fun h => by
              have h2 : (if n = 1 then some 2 else none) = some j := h.2
              rw [if_pos hn] at h2
              exact hj (Option.some.inj h2).symm
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h1]
          rw [← at3 3 nofun, ← at3 4 nofun] at h2
          exact hc ⟨hn, h2⟩
        exact (tellOs_neg hc').mpr (hg.blindAnswers hist hist' n args args' view mapped r ps he hb hi hl ha
          ((tellOs_neg hc).mp h))
    blindSpawns := hg.blindSpawns
    revokeAnswer := fun hist n args view mapped r ps h1 h => by
      have hn : n ≠ 1 := fun h => by rw [h] at h1; cases h1
      rw [tellOs_other hn] at h
      exact hg.revokeAnswer _ _ _ _ _ _ _ h1 h
    keepsRegs := hg.keepsRegs
    keepsFlags := hg.keepsFlags
    mapsAgree := hg.mapsAgree
    fixedAgree := hg.fixedAgree
    blocksAgree := hg.blocksAgree
    disjointMaps := fun hist n args view mapped r ps a len a' len' h hm => by
      have hn : n ≠ 1 := fun h => by rw [h] at hm; cases hm
      rw [tellOs_other hn] at h
      exact hg.disjointMaps _ _ _ _ _ _ _ _ _ _ _ h hm
    freshRandom := nofun
    zeroesMaps := hg.zeroesMaps
    fairSched := hg.fairSched
    blindPayload := hg.blindPayload
    faultAnswer := fun hist n args view mapped r ps a len h hr hc => by
      by_cases hn : n = 1
      · subst hn
        rcases both h with ⟨-, h1, -⟩ | h
        · have h2 : (args.getD 3 0, args.getD 4 0) = (a, len) := Option.some.inj hr
          cases h2
          rw [h1] at hc
          cases hc
        · exact hg.faultAnswer _ _ _ _ _ _ _ _ _ h hr hc
      · rw [tellOs_other hn] at h
        exact hg.faultAnswer _ _ _ _ _ _ _ _ _ h hr hc
    signalsAgree := hg.signalsAgree
    fillFault := fun hist n args view mapped r ps h => by
      rcases both h with ⟨-, -, rfl, -⟩ | h
      · exact fun _ _ hp => nomatch hp
      · exact hg.fillFault _ _ _ _ _ _ _ h
    looksAgree := hg.looksAgree
    unmapsAgree := hg.unmapsAgree
    loads := hg.loads
    awaitsAgree := hg.awaitsAgree
    timeForward := nofun }

/-- What a call brings is an answer of the host to its history. -/
theorem run_answer {img : SImage} {os : Os} {hw : SHw} {u f : SState} {tr : STrace} (hr : SRun img os hw u tr f) :
    ∀ {j : Nat} {s : SState} {k n : Nat} {args : List Nat} {r : Nat} {ps : List Pending},
      tr[j]? = some (s, .call k n args r ps) → ∃ v, os.answer s.hist n args v s.mapped r ps := by
  induction hr with
  | nil => exact fun h => nomatch h
  | cons h1 _ ih =>
    intro j s k n args r ps h
    cases j with
    | succ j => exact ih h
    | zero =>
      cases h
      cases h1
      exact ⟨_, by assumption⟩

/-- Two runs with this host in which the same send stands at the same place among the calls that bring no input: if the
    host chose the same in both, the last answers before it were the same word. So no secret-free run, whose secret
    answers are zero, stands for a run in which the last answer was secret and is no zero. -/
theorem same_told {img : SImage} {hw hw' : SHw} {tr tr' : STrace} (hr : Runs img tellOs hw tr)
    (hr' : Runs img tellOs hw' tr') (hs : SameHostChoices img tr tr') {i j j' : Nat} {s s' : SState} {k k' : Nat}
    {args args' : List Nat} {r r' : Nat} {ps ps' : List Pending}
    {x y : (Nat × List Nat × List Nat) × Nat × List Pending}
    (hx : (hostAnswers img tr')[i]? = some x) (hy : (hostAnswers img tr)[i]? = some y) (hxy : x.1 = y.1)
    (h : tr[j]? = some (s, .call k 1 args r ps)) (h' : tr'[j']? = some (s', .call k' 1 args' r' ps'))
    (hy2 : y.2 = (r, ps)) (hx2 : x.2 = (r', ps'))
    (hc : args.getD 4 0 = 0) (hc' : args'.getD 4 0 = 0) :
    told s.hist % 2 ^ 64 = told s'.hist % 2 ^ 64 := by
  have ans : ∀ {hw₀ : SHw} {tr₀ : STrace} {j₀ : Nat} {s₀ : SState} {k₀ : Nat} {a₀ : List Nat} {r₀ : Nat}
      {p₀ : List Pending}, Runs img tellOs hw₀ tr₀ → tr₀[j₀]? = some (s₀, .call k₀ 1 a₀ r₀ p₀) → a₀.getD 4 0 = 0 →
      r₀ = told s₀.hist % 2 ^ 64 := by
    intro hw₀ tr₀ j₀ s₀ k₀ a₀ r₀ p₀ ⟨⟨_, hrun⟩, _⟩ hj hz
    have h1 := run_answer hrun hj
    have h2 : (1 = 1 ∧ covered s₀.mapped (a₀.getD 3 0) (a₀.getD 4 0) = true) := ⟨rfl, by rw [hz]; rfl⟩
    obtain ⟨v, h1⟩ := h1
    exact ((tellOs_pos h2).mp h1).2
  rw [← ans hr h hc, ← ans hr' h' hc']
  have h1 := hs i x y hx hy hxy
  rw [hx2, hy2] at h1
  exact (congrArg Prod.fst h1).symm

end Gabbro.Core.S
