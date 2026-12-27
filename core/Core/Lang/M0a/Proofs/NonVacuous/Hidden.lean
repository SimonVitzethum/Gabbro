module
public import Core.Lang.M0a.Proofs.NonVacuous.Open

@[expose] public section

/-!
Two adversaries that differ in one secret answer. A question whose answers carry a label the observer may not see has
two answers the observer cannot tell apart, on A and on B, in every program and on every hardware. The pairs of
adversaries of `NonVacuous` exist therefore as soon as an accepted text declares such a question.
-/

namespace Gabbro.Core.Ref

/-- The adversary that lets the answer `m` arrive at context 0, again and again. -/
def answering (u₀ : CSys) (m : Msg) : Adversary := fun h =>
  (some (.env (.recv 0 m)), ⟨(Step.recv 0 m).apply (lastState u₀ h).ref, (lastState u₀ h).ctl, (lastState u₀ h).uarch,
    (lastState u₀ h).timeline⟩)

variable {code : Code} {decl : Decl} {hw : Hw} {u₀ : CSys} {fresh : Bool}

theorem answering_undrawn {m : Msg} (hr : decl.random m.qid = []) (h : List Choice) :
    rndF fresh decl (answering u₀ m h).1 = none := by
  cases fresh
  · rfl
  · simp only [rndF, answering, randomDraw, hr, if_true, Option.map_none]

theorem answering_kept {m : Msg} (hr : decl.random m.qid = []) (h : List Choice) (u : CSys) (d : Nat) :
    withDrawF fresh decl u (answering u₀ m h) d = answering u₀ m h := by
  cases fresh
  · rfl
  · simp only [withDrawF, withDraw, answering, randomDraw, hr, if_true]

theorem answering_started {m : Msg} (hr : decl.random m.qid = []) (h0 : u₀.ref.started 0 = true) {h : List Choice}
    (hh : ReachedF fresh decl u₀ (answering u₀ m) h) : (lastState u₀ h).ref.started 0 = true := by
  induction hh with
  | nil => exact h0
  | @step h d _ _ ih =>
    rw [answering_undrawn hr]
    simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.map_some,
      Option.getD_some]
    exact ih

theorem answering_valid {m : Msg} (hr : decl.random m.qid = []) (h0 : u₀.ref.started 0 = true)
    (hl : m.label = decl.qlabel m.qid) (hp : m.payload < 2 ^ 64) :
    (answering u₀ m).ValidF fresh code decl hw u₀ := fun h d hh _ => by
  rw [answering_kept hr]
  exact .inl (.env ⟨answering_started hr h0 hh, hl, hp, fun hn => absurd hr hn⟩ ⟨nofun, fun _ => rfl⟩)

/-- Two answers of a label the observer may not see are one choice to it. -/
theorem answering_same {m m' : Msg} {ℓ : Nat} (hq : m.qid = m'.qid) (hl : m.label = m'.label)
    (hs : ¬ Flows m.label ℓ) (h h' : List Choice) : PickMatch ℓ (answering u₀ m h) (answering u₀ m' h') := by
  refine ⟨rfl, nofun, rfl, fun _ _ => ?_, nofun, rfl, nofun⟩
  have hs' : ¬ Flows m'.label ℓ := hl ▸ hs
  simp only [pickOf, answering, if_neg hs, if_neg hs']
  rw [hq, hl]

/-- On A: a question the observer may not see the answers to gives two adversaries that differ and look alike. -/
theorem secret_answers {Obs : Type} (obs : List Choice → Obs) {q ℓ : Nat} (hr : decl.random q = [])
    (h0 : u₀.ref.started 0 = true) (hs : ¬ Flows (decl.qlabel q) ℓ) :
    ∃ A A' : Adversary, (∃ hs, ReachedF fresh decl u₀ A hs ∧ ReachedF fresh decl u₀ A' hs ∧ A hs ≠ A' hs) ∧
      A.ValidF fresh code decl hw u₀ ∧ A'.ValidF fresh code decl hw u₀ ∧
      A.BlindAtF fresh decl u₀ ℓ obs ∧ A'.BlindAtF fresh decl u₀ ℓ obs ∧ A.SameLowF fresh decl u₀ ℓ obs A' ∧
      (fresh = true → A.OncePerAskF fresh decl u₀) ∧ (fresh = true → A'.OncePerAskF fresh decl u₀) := by
  have same : ∀ x y h h', PickMatch ℓ (answering u₀ ⟨q, decl.qlabel q, x⟩ h) (answering u₀ ⟨q, decl.qlabel q, y⟩ h') :=
    fun x y h h' => answering_same (m := ⟨q, decl.qlabel q, x⟩) (m' := ⟨q, decl.qlabel q, y⟩) rfl rfl hs h h'
  have once : ∀ x, (answering u₀ ⟨q, decl.qlabel q, x⟩).OncePerAskF fresh decl u₀ := fun x h c m ws _ he => by
    simp only [answering, randomDraw, hr, if_true] at he
    cases he
  refine ⟨answering u₀ ⟨q, decl.qlabel q, 0⟩, answering u₀ ⟨q, decl.qlabel q, 1⟩, ⟨[], .nil, .nil, fun he => ?_⟩,
    answering_valid hr h0 rfl (Nat.two_pow_pos 64), answering_valid hr h0 rfl (Nat.one_lt_two_pow_iff.mpr nofun),
    fun h h' _ _ _ _ => same 0 0 h h', fun h h' _ _ _ _ => same 1 1 h h', fun h h' _ _ _ _ => ⟨same 0 1 h h', nofun⟩,
    fun _ => once 0, fun _ => once 1⟩
  injection he with he _
  injection he with he
  injection he with he
  injection he with _ he
  injection he with _ _ he
  cases he

end Gabbro.Core.Ref
