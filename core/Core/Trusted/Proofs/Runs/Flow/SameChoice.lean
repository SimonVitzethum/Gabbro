module

public import Core.Trusted.Proofs.Runs.Flow.Determined

/-
  Two valid adversaries of A whose shown choices agree, over a program all of whose answers are public to the observer,
  give every observation the same probability: a step is determined by the state and by what the choice shows.
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw}

/-- The pick of an outside step is an outside step. -/
theorem pickOf_env (ℓ : Nat) (r : Step) (v : CSys) : ∃ r', pickOf ℓ (some (.env r), v) = some (.env r') := by
  unfold pickOf
  split
  · rename_i h; cases h
  · rename_i h; cases h
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The pick of an outside step whose payload or value flows to `ℓ` hides nothing. -/
theorem pickOf_env_public {ℓ : Nat} {r : Step} {v : CSys}
    (ha : ∀ c m, some (CEv.env r) = some (.env (.recv c m)) → Flows m.label ℓ)
    (hw₁ : ∀ c via ev a d, some (CEv.env r) = some (.env (.access c via ev a d)) → Flows (cellLabel v.ref via) ℓ) :
    pickOf ℓ (some (.env r), v) = some (.env r) := by
  unfold pickOf
  split
  · rename_i h; cases h
  · rename_i h; cases h
  · rename_i h; exact if_pos (ha _ _ h)
  · rename_i h; exact if_pos (hw₁ _ _ _ _ _ h)
  · rfl

/-- A step of A on hardware that stays as declared is determined by the state it starts in and by what `PickMatch` shows
    of the choice, where the payload of the answer and the value of the outside write it makes, if it makes one, have a
    label that flows to `ℓ`: no other choice of the adversary, the hardware or the outside is hidden. -/
theorem CStepOrWait.determined {ℓ : Nat} (hst : hw.stableHw = true) {u v v' : CSys} {e e' : Option CEv}
    (h : CStepOrWait code decl hw u e v) (h' : CStepOrWait code decl hw u e' v') (hp : PickMatch ℓ (e, v) (e', v'))
    (ht : ∀ x y, toldOf e = some x → toldOf e' = some y → x = y)
    (ha : ∀ c m, e = some (.env (.recv c m)) → Flows m.label ℓ)
    (ha' : ∀ c m, e' = some (.env (.recv c m)) → Flows m.label ℓ)
    (hw₁ : ∀ c via ev a d, e = some (.env (.access c via ev a d)) → Flows (cellLabel v.ref via) ℓ)
    (hw₂ : ∀ c via ev a d, e' = some (.env (.access c via ev a d)) → Flows (cellLabel v'.ref via) ℓ) :
    (e, v) = (e', v') := by
  obtain ⟨hact, hb, hg, hk, ho, hr, hc⟩ := hp
  rcases h with h | ⟨rfl, rfl⟩
  · cases h with
    | @act c i r l h1 h2 h3 h4 h5 h6 =>
      rcases h' with h' | ⟨rfl, rfl⟩
      · cases h' <;> try (cases hact; done)
        case act c' i' r' l' h1' h2' h3' h4' h5' h6' =>
          cases Option.some.inj hact
          cases Option.some.inj (h5.symm.trans h5')
          obtain ⟨rfl, rfl⟩ := Exec.determined h6 h6' hb ho hc ht
          rfl
      · cases hact
    | glitch h1 h2 h3 h4 h5 =>
      rcases h' with h' | ⟨rfl, rfl⟩
      · cases h' <;> cases hg
        rfl
      · cases hg
    | glitchPc h1 h2 h3 h4 h5 h6 =>
      rcases h' with h' | ⟨rfl, rfl⟩
      · cases h' <;> cases hg
        rfl
      · cases hg
    | @env r ctl hO hctl =>
      have hk' := (pickOf_env_public ha hw₁).symm.trans (hk rfl rfl)
      rcases h' with h' | ⟨rfl, rfl⟩
      · cases h' <;> try (first | (cases hk'; done) | (cases hact; done) | (cases hg; done))
        case env r' ctl' hO' hctl' =>
          cases hk'.trans (pickOf_env_public ha' hw₂)
          have : ctl = ctl' := by
            by_cases hcr : r = .crash ∨ r = .crashWarm
            · rcases hcr with rfl | rfl <;> exact Option.some.inj hr
            · have hn := not_or.1 hcr
              exact (hctl.2 hn).trans (hctl'.2 hn).symm
          subst this
          rfl
      · cases hk'
    | @spec c pc n w ds sc h1 h2 h3 h4 h5 h6 h7 =>
      have hk' := hk rfl rfl
      rcases h' with h' | ⟨rfl, rfl⟩
      · cases h' <;> try (first | (cases hk'; done) | (cases hact; done) | (cases hg; done))
        case env r' ctl' hO' hctl' =>
          obtain ⟨r'', h⟩ := pickOf_env ℓ r' ⟨r'.apply u.ref, ctl', u.uarch, u.timeline⟩
          cases hk'.trans h
        case spec c' pc' n' w' ds' sc' h1' h2' h3' h4' h5' h6' h7' =>
          cases hk'
          subst h5 h5'
          have h8 := h7.resolve_right fun h => nomatch hst.symm.trans h.1
          have h8' := h7'.resolve_right fun h => nomatch hst.symm.trans h.1
          obtain ⟨rfl, rfl, rfl⟩ := h8.determined .rfl h8'
          rfl
      · cases hk'
    | _ =>
      have hk' := hk rfl rfl
      rcases h' with h' | ⟨rfl, rfl⟩
      · cases h' <;> try (first | (cases hk'; done) | (cases hk'; rfl) | (cases hact; done) | (cases hg; done))
        case env r' ctl' hO' hctl' =>
          obtain ⟨r'', h⟩ := pickOf_env ℓ r' ⟨r'.apply u.ref, ctl', u.uarch, u.timeline⟩
          cases hk'.trans h
      · cases hk'
  · have hk' := hk rfl rfl
    rcases h' with h' | ⟨rfl, rfl⟩
    · cases h' <;> try (first | (cases hk'; done) | (cases hact; done) | (cases hg; done))
      case env r' ctl' hO' hctl' =>
        obtain ⟨r'', h⟩ := pickOf_env ℓ r' ⟨r'.apply v.ref, ctl', v.uarch, v.timeline⟩
        cases hk'.trans h
    · rfl

/-- All data is public at `ℓ` on the runs from `u₀`: the declared label of every question flows to `ℓ`, and so does the
    label of every cell the outside writes on them. -/
def AllPublicAt (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (ℓ : Nat) : Prop :=
  (∀ q, Flows (decl.qlabel q) ℓ) ∧ ∀ (A : Adversary) h, A.ValidF hw.freshRandom code decl hw u₀ →
    ReachedF hw.freshRandom decl u₀ A h → ∀ c via ev a d, (A h).1 = some (.env (.access c via ev a d)) →
      Flows (cellLabel (A h).2.ref via) ℓ

/-- An arrival of a random answer picked on one side is one of the same context, question, label and weights on the
    other: the payload alone may be hidden, and the draw replaces it. -/
theorem randomDraw_of_pick {ℓ : Nat} {a b : Choice} (hact : actOf a.1 = actOf b.1) (hg : glitchOf a.1 = glitchOf b.1)
    (hk : actOf a.1 = none → glitchOf a.1 = none → pickOf ℓ a = pickOf ℓ b) {c : Ctx} {m : Msg} {ws : List Nat}
    (h : randomDraw decl a.1 = some (c, m, ws)) :
    ∃ m', randomDraw decl b.1 = some (c, m', ws) ∧ ∀ d, { m with payload := d } = { m' with payload := d } := by
  obtain ⟨e, v⟩ := a
  obtain ⟨e', v'⟩ := b
  have he : e = some (.env (.recv c m)) ∧ decl.random m.qid ≠ [] ∧ ws = decl.random m.qid := by
    unfold randomDraw at h
    split at h
    · rename_i c' m' heq
      split at h
      · cases h
      · cases h; exact ⟨heq, ‹_›, rfl⟩
    · cases h
  obtain ⟨rfl, hne, rfl⟩ := he
  have hk := hk rfl rfl
  have hq : ∀ (c : Ctx) (m : Msg) (v : CSys), ∃ p, pickOf ℓ (some (.env (.recv c m)), v) =
      some (.env (.recv c { m with payload := p })) := by
    intro c m v
    by_cases hf : Flows m.label ℓ
    · exact ⟨m.payload, if_pos hf⟩
    · exact ⟨0, if_neg hf⟩
  obtain ⟨p, hp⟩ := hq c m v
  rw [hp] at hk
  have hb : ∃ m', e' = some (.env (.recv c m')) ∧ ∀ d, { m with payload := d } = { m' with payload := d } := by
    rcases e' with _ | e'
    · cases hk
    · cases e' with
      | env r =>
        cases r with
        | recv c' m' =>
          obtain ⟨p', hp'⟩ := hq c' m' v'
          cases m; cases m'
          cases hk.trans hp'
          exact ⟨_, rfl, fun _ => rfl⟩
        | access c' via ev a d =>
          exfalso
          simp only [pickOf] at hk
          split at hk <;> cases hk
        | _ => cases hk
      | act => cases hact
      | glitch => cases hg
      | glitchPc => cases hg
      | _ => cases hk
  obtain ⟨m', rfl, hm⟩ := hb
  have hqid : m.qid = m'.qid := by
    have h := hm 0
    simp only [Msg.mk.injEq] at h
    exact h.1
  refine ⟨m', ?_, hm⟩
  show (if decl.random m'.qid = [] then none else some (c, m', decl.random m'.qid)) = _
  rw [← hqid]
  exact if_neg hne

/-- A step in which nothing is drawn is a step of the machine. -/
theorem Adversary.ValidF.undrawn {A : Adversary} {u₀ : CSys} {fresh : Bool} (hA : A.ValidF fresh code decl hw u₀)
    {h : List Choice} (hr : ReachedF fresh decl u₀ A h) (hn : rndF fresh decl (A h).1 = none) :
    CStepOrWait code decl hw (lastState u₀ h) (A h).1 (A h).2 := by
  have h1 := hA h 0 hr (by rw [hn]; intro ws h; cases h)
  have h2 : withDrawF fresh decl (lastState u₀ h) (A h) 0 = A h := by
    cases fresh with
    | false => rfl
    | true =>
      show withDraw decl (lastState u₀ h) (A h) 0 = A h
      unfold withDraw
      cases hd : randomDraw decl (A h).1 with
      | none => rfl
      | some r => rw [rndF, hd] at hn; cases hn
  rwa [h2] at h1

theorem CStepOrWait.recv_label {u v : CSys} {c : Ctx} {m : Msg}
    (h : CStepOrWait code decl hw u (some (.env (.recv c m))) v) : m.label = decl.qlabel m.qid := by
  rcases h with h | ⟨h, -⟩
  · cases h with
    | env hO _ => exact hO.2.1
  · cases h

/-- Two valid adversaries that make the same picks at `ℓ` on a run, all of whose data is public there, take the same
    step. -/
theorem Adversary.sameStep {A A' : Adversary} {u₀ : CSys} {ℓ : Nat} (hst : hw.stableHw = true)
    (hpub : AllPublicAt code decl hw u₀ ℓ) (hA : A.ValidF hw.freshRandom code decl hw u₀)
    (hA' : A'.ValidF hw.freshRandom code decl hw u₀) {h : List Choice} (hr : ReachedF hw.freshRandom decl u₀ A h)
    (hr' : ReachedF hw.freshRandom decl u₀ A' h) (hp : PickMatch ℓ (A h) (A' h))
    (ht : ∀ x y, toldOf (A h).1 = some x → toldOf (A' h).1 = some y → x = y) :
    SameStepG (fun _ ch => rndF hw.freshRandom decl ch.1)
      (fun h ch (d : Nat) => withDrawF hw.freshRandom decl (lastState u₀ h) ch d) A A' h := by
  have hdraw : ∀ (B : Adversary) ws, rndF hw.freshRandom decl (B h).1 = some ws → hw.freshRandom = true ∧
      ∃ c m, randomDraw decl (B h).1 = some (c, m, ws) := by
    intro B ws hB
    cases hf : hw.freshRandom with
    | false => rw [hf] at hB; cases hB
    | true =>
      rw [hf, rndF] at hB
      obtain ⟨⟨c, m, ws'⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 hB
      exact ⟨rfl, c, m, h1⟩
  cases hw₀ : rndF hw.freshRandom decl (A h).1 with
  | some ws =>
    obtain ⟨hf, c, m, h1⟩ := hdraw A ws hw₀
    obtain ⟨m', h2, hm⟩ := randomDraw_of_pick hp.1 hp.2.2.1 hp.2.2.2.1 h1
    refine ⟨?_, fun h => (by cases hw₀.symm.trans h), fun d _ _ => ?_⟩
    · show rndF _ _ _ = rndF _ _ _
      rw [hf, rndF, rndF, h1, h2]
      rfl
    · show withDrawF _ _ _ _ _ = withDrawF _ _ _ _ _
      rw [hf]
      show withDraw _ _ _ _ = withDraw _ _ _ _
      unfold withDraw
      rw [h1, h2]
      simp only [hm d]
  | none =>
    have hw₁ : rndF hw.freshRandom decl (A' h).1 = none := by
      cases hw₁ : rndF hw.freshRandom decl (A' h).1 with
      | none => rfl
      | some ws =>
        obtain ⟨hf, c, m, h1⟩ := hdraw A' ws hw₁
        obtain ⟨m', h2, -⟩ := randomDraw_of_pick (ℓ := ℓ) hp.1.symm hp.2.2.1.symm
          (fun h3 h4 => (hp.2.2.2.1 (hp.1.trans h3) (hp.2.2.1.trans h4)).symm) h1
        rw [hf, rndF, h2] at hw₀
        cases hw₀
    have h1 := hA.undrawn hr hw₀
    have h2 := hA'.undrawn hr' hw₁
    have h3 : A h = A' h := by
      refine CStepOrWait.determined hst h1 h2 hp ht (fun c m he => ?_) (fun c m he => ?_)
        (hpub.2 A h hA hr) (hpub.2 A' h hA' hr')
      · rw [he] at h1
        exact h1.recv_label ▸ hpub.1 _
      · rw [he] at h2
        exact h2.recv_label ▸ hpub.1 _
    exact ⟨hw₀.trans hw₁.symm, fun _ => h3, fun d _ h => (h hw₀).elim⟩

/-- A choice looks like itself. -/
theorem PickMatch.same {ℓ : Nat} (a : Choice) : PickMatch ℓ a a :=
  ⟨rfl, fun _ _ h h' => Option.some.inj (h.symm.trans h'), rfl, fun _ _ => rfl,
    fun _ _ h h' => Option.some.inj (h.symm.trans h'), rfl, fun _ _ h h' => Option.some.inj (h.symm.trans h')⟩

theorem picks_same (ℓ : Nat) : ∀ h : List Choice, List.Forall₂ (PickMatch ℓ) h h
  | [] => .nil
  | a :: h => .cons (.same a) (picks_same ℓ h)

/-- Where all data is public at `ℓ`, no two adversaries that make the same choices there tell anything apart, whatever
    is observed: every choice that is not a secret payload is shown, so the two take the same steps. The declared
    weights are positive. -/
theorem probNoninterferent_public {Obs : Type} {u₀ : CSys} {ℓ : Nat} (hst : hw.stableHw = true)
    (hpub : AllPublicAt code decl hw u₀ ℓ) (hpos : ∀ q ws, decl.random q = ws → ws ≠ [] → 0 < ws.sum)
    (obs : List Choice → Obs) : ProbNoninterferent code decl hw u₀ ℓ obs := by
  refine ⟨hpos, fun A A' hA hA' _ _ _ _ hs k T => ?_⟩
  refine expOfG_same (fun h hr hr' => ?_) _ k .nil
  obtain ⟨h1, h2⟩ := hs h h hr hr' rfl (picks_same ℓ h)
  exact Adversary.sameStep hst hpub hA hA' hr hr' h1 h2

/-- The premise is satisfiable: a declaration whose questions have the label zero, with no context of the outside. -/
theorem allPublicAt_erfuellbar (code : Code) (hw : Hw) (u₀ : CSys) (ℓ : Nat) (hq : ∀ q, decl.qlabel q = 0)
    (ho : ∀ c, decl.outside c = false) : AllPublicAt code decl hw u₀ ℓ := by
  refine ⟨fun q => by rw [hq]; exact Nat.zero_and _, fun A h hA hr c via ev a d he => ?_⟩
  have hn : rndF hw.freshRandom decl (A h).1 = none := by
    rw [he]
    cases hw.freshRandom <;> rfl
  rcases hA.undrawn hr hn with h1 | ⟨h1, -⟩
  · rw [he] at h1
    generalize (A h).2 = v at h1
    cases h1 with
    | env hO _ => exact nomatch (ho c).symm.trans hO.1
  · cases he.symm.trans h1

end Gabbro.Core.Ref
