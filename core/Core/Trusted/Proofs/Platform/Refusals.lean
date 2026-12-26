module

public import Core.Trusted.Proofs.Platform.S.Contract2

/-
  A host that keeps the generic contract and may refuse any request for memory, whether there is room or not, that of a
  range the program was loaded with too (`refusingOs`): a program meets a refusal wherever the model of the language has
  one. Every other answer is one of the generic host's, so it also gives any place the contract allows.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- A refusal: of a new range, or of the memory of a range that is mapped. -/
def Refusal (n r : Nat) : Prop := n = 2 ∧ r = 0 ∨ n = 13 ∧ r = 1

/-- The generic host, which may also refuse a mapping, or the memory of a mapped range, at any time. -/
def refusingOs (c : OsContract) : Os :=
  { genericOs with
    persistent := c.persistent
    signals := c.signals
    loaded := c.loaded
    answer := fun hist n args view mapped r ps =>
      genericOs.answer hist n args view mapped r ps ∨ Refusal n r ∧ ps = [] }

/-- **It keeps the contract**, with every selection a text can add. -/
theorem osOk_refusingOs {c : OsContract} (hio : c.io = genericContract.io) (h3 : c.spawnCall = 3)
    (h4 : c.exitCall = 4) : OsOk c (refusingOs c) := by
  have hg := osOk_genericOs.1
  have hinp : ∀ {n args}, (c.io.input n args).isSome → n = 0 ∨ n = 9 := fun {n args} h => by
    rw [hio] at h
    by_contra hn
    change (if n = 0 then some (args.getD 0 0) else if n = 9 ∧ args.getD 2 0 ≠ 0 then
      some (args.getD 0 0) else none).isSome = true at h
    rw [if_neg fun h => hn (.inl h), if_neg fun h => hn (.inr h.1)] at h
    cases h
  have two : ∀ {n r args}, (c.io.input n args).isSome → Refusal n r → False := fun h h2 => by
    rcases h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hinp h with h | h <;> cases h
  have no : ∀ {n r} {f : Nat → Bool} {P : Prop}, f n = true → Refusal n r → f 2 = false → f 13 = false → P :=
    fun h h1 h2 h3 => by
      rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · cases h2.symm.trans h
      · cases h3.symm.trans h
  exact {
    total := fun hist n args view mapped => let ⟨r, ps, h⟩ := hg.total hist n args view mapped; ⟨r, ps, .inl h⟩
    answerWord := fun hist n args view mapped r ps h => h.elim (hg.answerWord _ _ _ _ _ _ _)
      fun h => h.1.elim (fun h => h.2 ▸ Nat.two_pow_pos 64) fun h => h.2 ▸ Nat.one_lt_two_pow nofun
    inputsFree := fun hist n args view view' mapped r r' ps ps' h1 h2 h3 h4 h5 h6 =>
      h2.elim (fun h2 => .inl (hg.inputsFree hist n args view view' mapped r r' ps ps' (hio ▸ h1) h2
        (fun a len h => h3 a len (by rw [hio]; exact h)) h4 h5 h6)) fun h2 => (two h1 h2.1).elim
    readsOnly := fun hist n args v v' mapped r ps h1 h2 h => h.imp_left (hg.readsOnly hist n args v v' mapped r ps
      (hio ▸ h1) fun a b len h => h2 a b len (by rw [hio]; exact h))
    stores := fun hist n args view mapped r ps h p hp => h.elim
      (fun h => by rw [hio]; exact hg.stores hist n args view mapped r ps h p hp)
      fun h => by rw [h.2] at hp; cases hp
    spawns := fun hist n args e sp h => by rw [h3]; exact hg.spawns hist n args e sp h
    exits := fun n => by rw [h4]; exact hg.exits n
    stops := fun n args k => by rw [hio]; exact hg.stops n args k
    spawnAnswers := fun hist n args view mapped r h1 h2 =>
      let ⟨ps, h⟩ := hg.spawnAnswers hist n args view mapped r h1 h2; ⟨ps, .inl h⟩
    spawnFails := fun hist n args view mapped r ps h1 h2 h => h.elim
      (hg.spawnFails hist n args view mapped r ps (hio ▸ h1) h2) fun h => no (f := c.io.spawns) h1 h.1
        (by rw [hio]; rfl) (by rw [hio]; rfl)
    stopAnswer := fun hist n args view mapped r ps h1 h => h.elim
      (hg.stopAnswer hist n args view mapped r ps (hio ▸ h1)) fun h => no (f := c.io.stops) h1 h.1 (by rw [hio]; rfl)
        (by rw [hio]; rfl)
    mapsFixed := fun hist n args view mapped r ps h1 h => h.elim
      (fun h => by rw [hio]; exact hg.mapsFixed hist n args view mapped r ps (hio ▸ h1) h)
      fun h => no (f := c.io.fixed) h1 h.1 (by rw [hio]; rfl) (by rw [hio]; rfl)
    persists := fun _ => rfl
    blindAnswers := fun hist hist' n args args' view mapped r ps _ h => by rw [hio] at h; cases h
    blindSpawns := fun _ _ _ _ _ _ => rfl
    revokeAnswer := fun hist n args view mapped r ps h1 h => h.elim
      (hg.revokeAnswer hist n args view mapped r ps (hio ▸ h1)) fun h => no
        (f := fun n => (c.io.revokes n args).isSome) h1 h.1 (by rw [hio]; rfl) (by rw [hio]; rfl)
    keepsRegs := fun _ _ _ _ _ _ => rfl
    keepsFlags := fun _ _ _ _ _ => rfl
    mapsAgree := fun n args r => by rw [hio]; exact hg.mapsAgree n args r
    fixedAgree := fun n => by rw [hio]; exact hg.fixedAgree n
    blocksAgree := fun n args => by rw [hio]; exact hg.blocksAgree n args
    disjointMaps := fun hist n args view mapped r ps a len a' len' h h1 h2 => h.elim
      (fun h => hg.disjointMaps hist n args view mapped r ps a len a' len' h h1 h2) fun h => by
        have h2 : ∀ n r, r < 2 ^ 32 → genericContract.io.maps n args r = none := fun n r h =>
          if_neg fun h' => absurd h'.2.1 (Nat.not_le_of_lt h)
        have h3 : r < 2 ^ 32 := h.1.elim (fun h => h.2 ▸ Nat.two_pow_pos 32) fun h => h.2 ▸ Nat.one_lt_two_pow nofun
        rw [show (refusingOs c).maps n args r = none from (hg.mapsAgree n args r).trans (h2 n r h3)] at h1
        cases h1
    freshRandom := fun _ => ⟨rfl, fun hist hist' n args view view' mapped mapped' r ps h h' => h'.elim (fun h' => by
        obtain ⟨hps, hcond⟩ := h'
        refine .inl ⟨hps, ?_⟩
        rcases hinp h with rfl | rfl
        · rw [if_pos rfl]; exact hcond
        · rw [if_neg (nofun : (9 : Nat) ≠ 0), if_neg (nofun : (9 : Nat) ≠ 1), if_neg (nofun : (9 : Nat) ≠ 2),
            if_neg (nofun : (9 : Nat) ≠ 3), if_neg (nofun : (9 : Nat) ≠ 5), if_pos rfl] at hcond ⊢
          exact hcond) fun h' => (two h h'.1).elim⟩
    zeroesMaps := fun _ => rfl
    fairSched := fun _ => ⟨rfl, Nat.zero_lt_one⟩
    blindPayload := fun h => by rw [hio] at h; cases h
    faultAnswer := fun hist n args view mapped r ps a len h h1 h2 => h.elim
      (fun h => hg.faultAnswer hist n args view mapped r ps a len h (hio ▸ h1) h2)
      fun h => no (f := fun n => (c.io.reads n args).isSome) (by rw [h1]; rfl) h.1 (by rw [hio]; rfl) (by rw [hio]; rfl)
    signalsAgree := rfl
    fillFault := fun hist n args view mapped r ps h h1 p hp => h.elim
      (fun h => hg.fillFault hist n args view mapped r ps h (by rw [hio] at h1; exact h1) p hp)
      fun h => by rw [h.2] at hp; cases hp
    looksAgree := fun n args => by rw [hio]; exact hg.looksAgree n args
    unmapsAgree := fun n args => by rw [hio]; exact hg.unmapsAgree n args
    loads := rfl
    awaitsAgree := fun n args => by rw [hio]; exact hg.awaitsAgree n args
    timeForward := fun _ => ⟨2, Nat.two_pos, fun hist n args view mapped r ps hn h => by
      rw [hio] at hn ⊢
      exact h.elim (genericOs_time hn) fun h => no hn h.1 rfl rfl⟩ }

end Gabbro.Core.S
