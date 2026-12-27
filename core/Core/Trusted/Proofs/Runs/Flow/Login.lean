module

public import Core.Trusted.Proofs.Runs.Flow.Reveal
public import Core.Trusted.Runs.ProbSecure

/-
  The probabilistic leg speaks of the runs in which the result of a revealed comparison is the adversary's choice
  (`Hw.simulated`). Every adversary of the hardware is one of those runs, so the leg says at least what it would say of
  the hardware alone; and an adversary whose choices, told results included, come from the observation agrees with
  itself, whatever secrets the source draws.
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw}

/-- A transient run never takes a free result, so it is the same in the runs of `Hw.simulated`. -/
theorem Transient.simulated {s : State} {c : Ctx} {tl done : List (Ctx × Nat)} {fw : List (Loc × Nat)}
    {n w w' ds : Nat} {l : Ctl} {sc : List TChoice} (h : Transient code hw s c tl done fw n l w w' ds sc) :
    Transient code hw.simulated s c tl done fw n l w w' ds sc := by
  induction h with
  | stop => exact .stop
  | step hi ht hp hc hs he _ ih => exact .step hi ht hp hc hs he ih
  | clock hi ht hp hv _ ih => exact .clock hi ht hp hv ih
  | stale i hi hg hb _ ih => exact .stale i hi hg hb ih
  | redirect pc' hr _ ih => exact .redirect pc' hr ih
  | forward i hi hf hg _ ih => exact .forward i hi hf hg ih
  | pass hi hp _ ih => exact .pass hi hp ih
  | alloc b hi _ ih => exact .alloc b hi ih
  | allocS b hi _ ih => exact .allocS b hi ih
  | squash hn => exact .squash hn
  | current a hi hg _ ih => exact .current a hi hg ih
  | allocP b hi _ ih => exact .allocP b hi ih
  | regSample c' rr hi hg hv hl _ ih => exact .regSample c' rr hi hg hv hl ih
  | divStale c' rr hi ho hg hv hl _ ih => exact .divStale c' rr hi ho hg hv hl ih

/-- Every step of the hardware is a step of the runs in which revealed results are free. -/
theorem CStep.simulated {u v : CSys} {e : Option CEv} (h : CStep code decl hw u e v) :
    CStep code decl hw.simulated u e v := by
  cases h with
  | act h1 h2 h3 h4 h5 h6 => exact .act h1 h2 h3 h4 h5 h6.simulated
  | spec h1 h2 h3 h4 h5 h6 h7 =>
    exact .spec h1 h2 h3 h4 h5 h6 (h7.imp Transient.simulated fun ⟨a, b⟩ => ⟨a, b.simulated⟩)
  | env h1 h2 => exact .env (by revert h1; cases ‹Step› <;> exact id) h2
  | _ => constructor <;> assumption

/-- Whether an instruction can run does not depend on which results are free: the hardware computes a revealed one. -/
theorem Exec.unsimulated {s : State} {c : Ctx} {l l' : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr}
    {r : Option Step} (h : Exec hw.simulated s c l d tl i r l') : ∃ r l', Exec hw s c l d tl i r l' := by
  have h0 : (∃ a b e, i = .ctEq a b e) ∨ ∀ a b e, i ≠ .ctEq a b e := by
    cases i <;> first
      | exact Or.inl ⟨_, _, _, rfl⟩
      | exact Or.inr fun _ _ _ h => by cases h
  rcases h0 with ⟨a, b, e, rfl⟩ | h0
  · exact ⟨_, _, .ctEq a b e (if s.word (l.cap b).loc = s.word (l.cap e).loc then 1 else 0) (by split <;> omega)
      fun _ => rfl⟩
  · refine ⟨r, l', ?_⟩
    cases h with
    | ctEq a b e => exact (h0 a b e rfl).elim
    | _ => constructor <;> assumption

/-- Who can act is the same whether revealed results are free or not, so the observations of the leg are those of the
    hardware. -/
theorem Enabled.simulated_iff {u : CSys} {c : Ctx} :
    Enabled code decl hw.simulated u c ↔ Enabled code decl hw u c := by
  constructor
  · rintro ⟨r, v, d, cell, w, rd, t, h⟩
    generalize he : some (CEv.act c r v d cell w rd) = e at h
    cases h with
    | act h1 h2 h3 h4 h5 h6 =>
      cases he
      obtain ⟨r', l', h6'⟩ := h6.unsimulated
      exact ⟨_, _, _, _, _, _, _, .act h1 h2 h3 h4 h5 h6'⟩
    | _ => cases he
  · rintro ⟨r, v, d, cell, w, rd, t, h⟩
    exact ⟨r, v, d, cell, w, rd, t, h.simulated⟩

/-- An adversary of the hardware is one of the runs in which revealed results are free. -/
theorem Adversary.ValidF.simulated {fresh : Bool} {u₀ : CSys} {A : Adversary}
    (h : A.ValidF fresh code decl hw u₀) : A.ValidF fresh code decl hw.simulated u₀ :=
  fun hs d hr hd => (h hs d hr hd).imp CStep.simulated id

/-- The leg over the runs with free results implies the leg over the hardware alone. -/
theorem ProbNoninterferent.of_simulated {Obs : Type} {u₀ : CSys} {ℓ : Nat} {obs : List Choice → Obs}
    (h : ProbNoninterferent code decl hw.simulated u₀ ℓ obs) : ProbNoninterferent code decl hw u₀ ℓ obs :=
  ⟨h.1, fun A A' hA hA' => h.2 A A' hA.simulated hA'.simulated⟩

/-- An adversary that decides from the observation, the told results included, agrees with itself: no premise asks
    that the secrets the source draws answer a comparison alike. -/
theorem Adversary.sameLow_self {Obs : Type} {fresh : Bool} {u₀ : CSys} {ℓ : Nat} {obs : List Choice → Obs}
    {A : Adversary} (hb : A.BlindAtF fresh decl u₀ ℓ obs) (τ : Obs → Nat)
    (ht : ∀ h v, ReachedF fresh decl u₀ A h → toldOf (A h).1 = some v → v = τ (obs h)) :
    A.SameLowF fresh decl u₀ ℓ obs A :=
  fun h h' hr hr' ho hp => ⟨hb h h' hr hr' ho hp, fun x y hx hy => by rw [ht h x hr hx, ht h' y hr' hy, ho]⟩

/-- The adversary that takes one step and waits from then on. -/
def oneStep (u₀ : CSys) (ch : Choice) : Adversary
  | [] => ch
  | h => (none, lastState u₀ h)

theorem oneStep_reached {fresh : Bool} {u₀ : CSys} {ch : Choice} (hr : randomDraw decl ch.1 = none) {h : List Choice}
    (h' : ReachedF fresh decl u₀ (oneStep u₀ ch) h) : h = [] ∨ ∃ hs, h = ch :: hs := by
  have hrnd : rndF fresh decl ch.1 = none := by cases fresh <;> [rfl; exact congrArg (Option.map _) hr]
  induction h' with
  | nil => exact Or.inl rfl
  | @step h d _ _ ih =>
    rcases ih with rfl | ⟨hs, rfl⟩
    · refine Or.inr ⟨[], ?_⟩
      show [] ++ [match rndF fresh decl ch.1 with | some _ => _ | none => ch] = [ch]
      rw [hrnd]
      rfl
    · exact Or.inr ⟨_, rfl⟩

/-- The premises are satisfiable wherever a context can compare, for both results: for each `v ≤ 1` an adversary tells
    `v`, is valid, blind for every observation that shows the comparison, and agrees with itself. -/
theorem Adversary.told_erfuellbar {Obs : Type} {fresh : Bool} {u₀ u₁ : CSys} {ℓ : Nat} {obs : List Choice → Obs}
    (hobs : ∀ ch hs, toldOf ch.1 ≠ none → obs (ch :: hs) ≠ obs []) {c d x cell w : Nat} {a b : Cap} {vis rd : Bool}
    {t : Nat} (h : CStep code decl hw u₀ (some (.act c (some (.ctEq c a b x (some t))) vis d cell w rd)) u₁) (v : Nat)
    (hv : v ≤ 1) : ∃ A : Adversary, A.ValidF fresh code decl hw.simulated u₀ ∧ A.OncePerAskF fresh decl u₀ ∧
      A.BlindAtF fresh decl u₀ ℓ obs ∧ A.SameLowF fresh decl u₀ ℓ obs A ∧ toldOf (A []).1 = some v := by
  obtain ⟨vis', d', cell', w', rd', u', hs⟩ : ∃ vis' d' cell' w' rd' u', CStep code decl hw.simulated u₀
      (some (.act c (some (.ctEq c a b x (some v))) vis' d' cell' w' rd')) u' := by
    generalize hr : some (Step.ctEq c a b x (some t)) = r at h
    cases h with
    | act h1 h2 h3 h4 h5 h6 =>
      cases h6 with
      | ctEq ra rb rc t' ht he =>
        by_cases h0 : hw.reveals c = 0
        · rw [if_pos h0] at hr
          cases hr
        · rw [if_neg h0] at hr
          cases hr
          obtain ⟨l', hl', -⟩ := Exec.told_free (hw := hw) h0 v hv
          exact ⟨_, _, _, _, _, _, .act h1 h2 h3 h4 h5 hl'⟩
      | _ => cases hr
  have hre {h'} := oneStep_reached (fresh := fresh) (decl := decl) (u₀ := u₀) (h := h')
    (ch := (some (.act c (some (.ctEq c a b x (some v))) vis' d' cell' w' rd'), u')) rfl
  have hb : (oneStep u₀ (some (.act c (some (.ctEq c a b x (some v))) vis' d' cell' w' rd'), u')).BlindAtF
      fresh decl u₀ ℓ obs := by
    intro h₁ h₂ hr₁ hr₂ ho _
    rcases hre hr₁ with rfl | ⟨_, rfl⟩ <;> rcases hre hr₂ with rfl | ⟨_, rfl⟩
    · exact ⟨rfl, fun _ _ h1 h2 => Option.some.inj (h1.symm.trans h2), rfl, fun h => (by cases h),
        fun _ _ h1 h2 => Option.some.inj (h1.symm.trans h2), rfl, fun _ _ h1 => by cases h1⟩
    · exact (hobs _ _ (by intro h; cases h) ho.symm).elim
    · exact (hobs _ _ (by intro h; cases h) ho).elim
    · exact ⟨rfl, fun _ _ h1 => (by cases h1), rfl, fun _ _ => rfl, fun _ _ h1 => (by cases h1), rfl,
        fun _ _ h1 => by cases h1⟩
  refine ⟨_, fun h' dr hr _ => ?_, fun h' c' m ws hr hd => ?_, hb, sameLow_self hb (fun _ => v) fun h' v' hr ht => ?_,
    rfl⟩
  · rcases hre hr with rfl | ⟨_, rfl⟩
    · refine Or.inl ?_
      cases fresh <;> exact hs
    · exact Or.inr (by cases fresh <;> exact ⟨rfl, rfl⟩)
  · rcases hre hr with rfl | ⟨_, rfl⟩ <;> cases hd
  · rcases hre hr with rfl | ⟨_, rfl⟩
    · exact (Option.some.inj ht).symm
    · cases ht

end Gabbro.Core.Ref
