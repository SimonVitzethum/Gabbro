module

public import Core.Lang.M0a.Proofs.Image.Forward.Host

/-
  A host that starts threads by a plan (`planOs`): the call number `i` that asks for a thread gets one where the plan
  says so, and is refused otherwise. In everything else it is the host that may also refuse memory. So a run of the
  image can meet the refusals of a run of the program.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core

/-- How many calls for a thread the history holds. -/
def begun (h : S.HostHist) : Nat := h.countP fun e => e.2.1 == 3

/-- The host that starts a thread at the calls the plan names, and at no other. -/
def planOs (c : S.OsContract) (plan : Nat → Bool) : S.Os :=
  { S.refusingOs c with
    spawn := fun hist n args => if plan (begun hist) = true then S.genericOs.spawn hist n args else none
    answer := fun hist n args view mapped r ps => (S.refusingOs c).answer hist n args view mapped r ps ∧
      (n = 3 → plan (begun hist) = false → r = 2 ^ 64 - 1) }

/-- What a blind host may tell apart is the number of these calls too. -/
theorem begun_blind {c : S.OsContract} {h h' : S.HostHist} (he : S.HistBlindEq c h h') : begun h = begun h' := by
  have key : ∀ h : S.HostHist, begun (h.map (S.blindBlankEntry c.io)) = begun h := fun h => by
    rw [begun, List.countP_map]
    refine List.countP_congr fun ⟨k, n, args, r, ps⟩ _ => ?_
    show ((S.blindBlankEntry c.io (k, n, args, r, ps)).2.1 == 3) = true ↔ _
    unfold S.blindBlankEntry
    dsimp only
    split <;> exact Iff.rfl
  rw [← key h, ← key h', show h.map _ = h'.map _ from he]

/-- **It keeps the contract**, whatever the plan says. -/
theorem osOk_planOs {c : S.OsContract} (hio : c.io = S.genericContract.io) (h3 : c.spawnCall = 3) (h4 : c.exitCall = 4)
    (plan : Nat → Bool) : S.OsOk c (planOs c plan) := by
  have hg := S.osOk_refusingOs hio h3 h4
  have hin : ∀ {n args}, (c.io.input n args).isSome = true → n ≠ 3 := by
    intro n args h h3
    subst h3
    rw [hio] at h
    cases h
  exact {
    total := fun hist n args view mapped => by
      by_cases h3 : n = 3
      · subst h3
        exact ⟨2 ^ 64 - 1, [], .inl ⟨rfl, Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos⟩, fun _ _ => rfl⟩
      · obtain ⟨r, ps, h⟩ := hg.total hist n args view mapped
        exact ⟨r, ps, h, fun h' => absurd h' h3⟩
    answerWord := fun hist n args view mapped r ps h => hg.answerWord hist n args view mapped r ps h.1
    inputsFree := fun hist n args view view' mapped r r' ps ps' h1 h2 h3 h4 h5 h6 =>
      ⟨hg.inputsFree hist n args view view' mapped r r' ps ps' h1 h2.1 h3 h4 h5 h6, fun h => absurd h (hin h1)⟩
    readsOnly := fun hist n args v v' mapped r ps h1 h2 h => ⟨hg.readsOnly hist n args v v' mapped r ps h1 h2 h.1, h.2⟩
    stores := fun hist n args view mapped r ps h => hg.stores hist n args view mapped r ps h.1
    spawns := fun hist n args e sp h => by
      change (if plan (begun hist) = true then S.genericOs.spawn hist n args else none) = _ at h
      split at h
      · exact hg.spawns hist n args e sp h
      · cases h
    exits := hg.exits
    stops := hg.stops
    spawnAnswers := fun hist n args view mapped r h1 h2 => by
      change (if plan (begun hist) = true then S.genericOs.spawn hist n args else none).isSome = true at h1
      split at h1
      · next hp =>
        obtain ⟨ps, h⟩ := hg.spawnAnswers hist n args view mapped r h1 h2
        exact ⟨ps, h, fun _ h' => by cases hp.symm.trans h'⟩
      · cases h1
    spawnFails := fun hist n args view mapped r ps h1 h2 h => by
      change (if plan (begun hist) = true then S.genericOs.spawn hist n args else none) = none at h2
      split at h2
      · exact hg.spawnFails hist n args view mapped r ps h1 h2 h.1
      · next hp =>
        rw [hio] at h1
        exact h.2 (decide_eq_true_iff.mp h1) (Bool.not_eq_true _ ▸ hp)
    stopAnswer := fun hist n args view mapped r ps h1 h => hg.stopAnswer hist n args view mapped r ps h1 h.1
    mapsFixed := fun hist n args view mapped r ps h1 h => hg.mapsFixed hist n args view mapped r ps h1 h.1
    persists := hg.persists
    blindAnswers := fun hist hist' n args args' view mapped r ps he h1 h2 h3' h5 h =>
      ⟨hg.blindAnswers hist hist' n args args' view mapped r ps he h1 h2 h3' h5 h.1, by
        rw [← begun_blind he]; exact h.2⟩
    blindSpawns := fun hist hist' n args he h1 => by
      show (if plan (begun hist) = true then S.genericOs.spawn hist n args else none) =
        if plan (begun hist') = true then S.genericOs.spawn hist' n args else none
      rw [begun_blind he]
      split
      · exact hg.blindSpawns hist hist' n args he h1
      · rfl
    revokeAnswer := fun hist n args view mapped r ps h1 h => hg.revokeAnswer hist n args view mapped r ps h1 h.1
    keepsRegs := hg.keepsRegs
    keepsFlags := hg.keepsFlags
    mapsAgree := hg.mapsAgree
    fixedAgree := hg.fixedAgree
    blocksAgree := hg.blocksAgree
    disjointMaps := fun hist n args view mapped r ps a len a' len' h =>
      hg.disjointMaps hist n args view mapped r ps a len a' len' h.1
    freshRandom := fun h0 => ⟨(hg.freshRandom h0).1, fun hist hist' n args view view' mapped mapped' r ps h h' =>
      ⟨(hg.freshRandom h0).2 hist hist' n args view view' mapped mapped' r ps h h'.1, fun h2 => absurd h2 (hin h)⟩⟩
    zeroesMaps := hg.zeroesMaps
    fairSched := hg.fairSched
    blindPayload := hg.blindPayload
    faultAnswer := fun hist n args view mapped r ps a len h => hg.faultAnswer hist n args view mapped r ps a len h.1
    signalsAgree := hg.signalsAgree
    fillFault := fun hist n args view mapped r ps h => hg.fillFault hist n args view mapped r ps h.1
    looksAgree := hg.looksAgree
    unmapsAgree := hg.unmapsAgree
    loads := hg.loads
    awaitsAgree := hg.awaitsAgree
    timeForward := fun h0 => let ⟨n, h1, h2⟩ := hg.timeForward h0; ⟨n, h1, fun hist m args view mapped r ps h3 h =>
      h2 hist m args view mapped r ps h3 h.1⟩ }

/-- It answers as the lines may ask, and starts a thread or refuses it as the plan says. -/
theorem planOs_willing {I : Img} (c : S.OsContract) (plan : Nat → Bool) (hs : I.waits → c.signals = true) :
    Willing I (planOs c plan) := by
  have W := willing (I := I) c hs
  exact {
    maps := fun hist args view mapped b n h1 h2 h3 => ⟨W.maps hist args view mapped b n h1 h2 h3, nofun⟩
    refuses := fun hist args view mapped => ⟨W.refuses hist args view mapped, nofun⟩
    sends := fun hist args view mapped => let ⟨r, h1, h2⟩ := W.sends hist args view mapped; ⟨r, h1, h2, nofun⟩
    looks := fun hist args view mapped w h1 h2 => ⟨W.looks hist args view mapped w h1 h2, nofun⟩
    gives := fun hist args view mapped => ⟨W.gives hist args view mapped, nofun⟩
    ends := fun hist args view mapped => let ⟨r, h1, h2⟩ := W.ends hist args view mapped; ⟨r, h1, h2, nofun⟩
    leaves := W.leaves
    wakes := fun hist args view mapped w h1 => ⟨W.wakes hist args view mapped w h1, nofun⟩
    breaks := hs }

theorem planOs_spawn {c : S.OsContract} {plan : Nat → Bool} {hist : S.HostHist} (args : List Nat) :
    ((planOs c plan).spawn hist 3 args).isSome = plan (begun hist) := by
  show (if plan (begun hist) = true then S.genericOs.spawn hist 3 args else none).isSome = _
  cases plan (begun hist) <;> rfl

theorem planOs_refuses {c : S.OsContract} {plan : Nat → Bool} (hist : S.HostHist) (args : List Nat) (view : S.Bytes)
    (mapped : List (Nat × Nat)) : (planOs c plan).answer hist 3 args view mapped (2 ^ 64 - 1) [] :=
  ⟨.inl ⟨rfl, Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos⟩, fun _ _ => rfl⟩

/-- It says of the memory of a range what is wanted. -/
theorem planOs_asked {c : S.OsContract} {plan : Nat → Bool} (hist : S.HostHist) (args : List Nat) (view : S.Bytes)
    (mapped : List (Nat × Nat)) (b : Bool) :
    (planOs c plan).answer hist commitCall args view mapped (if b = true then committed else 1) [] := by
  refine ⟨?_, nofun⟩
  cases b with
  | false => exact .inr ⟨.inr ⟨rfl, rfl⟩, rfl⟩
  | true =>
    refine .inl ⟨rfl, ?_⟩
    rw [show commitCall = 13 from rfl, if_neg (nofun : (13 : Nat) ≠ 0), if_neg (nofun : (13 : Nat) ≠ 1),
      if_neg (nofun : (13 : Nat) ≠ 2), if_neg (nofun : (13 : Nat) ≠ 3), if_neg (nofun : (13 : Nat) ≠ 5),
      if_neg (nofun : (13 : Nat) ≠ 9), if_neg (nofun : (13 : Nat) ≠ 12)]
    rfl

end Gabbro.Core.Lang.M0a.OnS.Forward
