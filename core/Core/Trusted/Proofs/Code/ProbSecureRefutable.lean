module

public import Core.Trusted.Runs.ProbSecure
public import Core.Trusted.Proofs.Code.ProbRefutable

/-
  Noninterference in probability is not degenerate: an outside that lets a secret answer arrive, `5` or
  `0`, decides from the observer's view, and the two choices look the same to the observer at level `0`;
  an observation that shows the first answer tells them apart with probability one.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The start of the empty code. -/
def emptyStart : CSys := codeInit emptyCode fun _ => 0

/-- The secret answer with payload `v`. -/
def secretMsg (v : Nat) : Msg := { qid := 0, label := 1, payload := v }

/-- The declarations of the witness: answers to question `0` are secret (label `1`). -/
def secDecl : Decl := { probDecl [] with qlabel := fun _ => 1 }

/-- The outside lets the secret answer `v` arrive at context `0` while it runs, and waits otherwise. -/
def secretAdv (v : Nat) : Adversary := fun h =>
  if (lastState emptyStart h).ref.started 0 = true ∧ (lastState emptyStart h).ref.ended 0 = false then
    (some (.env (.recv 0 (secretMsg v))),
      ⟨(Step.recv 0 (secretMsg v)).apply (lastState emptyStart h).ref,
        afterOutside emptyCode (.recv 0 (secretMsg v)) (lastState emptyStart h).ctl,
        (lastState emptyStart h).uarch, (lastState emptyStart h).timeline⟩)
  else (none, lastState emptyStart h)

theorem secretAdv_draw (v : Nat) (h : List Choice) :
    randomDraw (secDecl) (secretAdv v h).1 = none := by
  unfold secretAdv
  split <;> rfl

theorem lastState_snoc (h : List Choice) (x : Choice) : lastState emptyStart (h ++ [x]) = x.2 := by
  simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.map_some,
    Option.getD_some]

/-- On every history it reaches, context `0` runs and the timeline is empty. -/
theorem secretAdv_reached (v : Nat) (h : List Choice) (hr : ReachedF true (secDecl) emptyStart (secretAdv v) h) :
    (lastState emptyStart h).ref.started 0 = true ∧ (lastState emptyStart h).ref.ended 0 = false ∧
      (lastState emptyStart h).timeline = [] := by
  induction hr with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | @step h d _ _ ih =>
    have hd : (Option.map (fun r => r.2.2) (randomDraw (secDecl) (secretAdv v h).1)) = none := by
      rw [secretAdv_draw]
      rfl
    simp only [rndF, hd, lastState_snoc]
    obtain ⟨h1, h2, h3⟩ := ih
    unfold secretAdv
    rw [if_pos ⟨h1, h2⟩]
    exact ⟨h1, h2, h3⟩

theorem secretAdv_view (v : Nat) (h : List Choice) (hr : ReachedF true (secDecl) emptyStart (secretAdv v) h) :
    pickOf 0 (secretAdv v h) = some (.env (.recv 0 (secretMsg 0))) := by
  obtain ⟨h1, h2, _⟩ := secretAdv_reached v h hr
  unfold secretAdv
  rw [if_pos ⟨h1, h2⟩]
  show (if Flows 1 0 then _ else _) = _
  rw [if_neg (by decide)]
  rfl

theorem secretAdv_fst (v : Nat) (h : List Choice) (hr : ReachedF true (secDecl) emptyStart (secretAdv v) h) :
    (secretAdv v h).1 = some (.env (.recv 0 (secretMsg v))) := by
  obtain ⟨h1, h2, _⟩ := secretAdv_reached v h hr
  unfold secretAdv
  rw [if_pos ⟨h1, h2⟩]

theorem secretAdv_match (v w : Nat) {h h' : List Choice} (hr : ReachedF true (secDecl) emptyStart (secretAdv v) h)
    (hr' : ReachedF true (secDecl) emptyStart (secretAdv w) h') : PickMatch 0 (secretAdv v h) (secretAdv w h') := by
  refine ⟨?_, fun x y hx => ?_, ?_, fun _ _ => by rw [secretAdv_view v h hr, secretAdv_view w h' hr'],
    fun x y hx => ?_, ?_, fun x y hx => ?_⟩
  · rw [secretAdv_fst v h hr, secretAdv_fst w h' hr']; rfl
  · rw [secretAdv_fst v h hr] at hx; cases hx
  · rw [secretAdv_fst v h hr, secretAdv_fst w h' hr']; rfl
  · rw [secretAdv_fst v h hr] at hx; cases hx
  · unfold restartOf; rw [secretAdv_fst v h hr, secretAdv_fst w h' hr']
  · rw [secretAdv_fst v h hr] at hx; cases hx

theorem secretAdv_told (v : Nat) (h : List Choice) : toldOf (secretAdv v h).1 = none := by
  unfold secretAdv
  split <;> rfl

theorem secretAdv_valid (v : Nat) (hv : v < 2 ^ 64) : (secretAdv v).ValidF true emptyCode (secDecl) plainHw emptyStart := by
  intro h d _ _
  have hw : withDraw (secDecl) (lastState emptyStart h) (secretAdv v h) d = secretAdv v h := by
    unfold withDraw
    rw [secretAdv_draw]
  simp only [withDrawF]
  rw [hw]
  unfold secretAdv
  split
  · rename_i hc
    exact Or.inl (CStep.env ⟨hc.1, rfl, hv, fun hr _ => (hr rfl).elim⟩ ⟨(fun h => nomatch h), fun _ => rfl⟩)
  · exact Or.inr ⟨rfl, rfl⟩

/-- The observation of the refutation: the first answer to question `0`. -/
def heardFirst (h : List Choice) : Option Nat := answerAt 0 0 (answered h)

theorem secretAdv_first (v : Nat) : heardFirst ([] ++ [secretAdv v []]) = some v := by
  unfold secretAdv
  rw [if_pos ⟨rfl, rfl⟩]
  rfl

open Classical in
theorem secretAdv_prob (v : Nat) (P : List Choice → Prop) :
    probOf (secDecl) emptyStart (secretAdv v) P 1 = if P ([] ++ [secretAdv v []]) then 1 else 0 := by
  unfold probOf expOf
  simp only [expOfG, secretAdv_draw, Option.map_none]

/-- Noninterference in probability can fail: an observation that shows the first answer sees the secret. -/
theorem probNoninterferent_refutable :
    ¬ ProbNoninterferent emptyCode (secDecl) plainHw emptyStart 0 heardFirst := by
  intro h
  have hb : ∀ v, (secretAdv v).BlindAtF true (secDecl) emptyStart 0 heardFirst := fun v _ _ hr hr' _ _ =>
    secretAdv_match v v hr hr'
  have hs : (secretAdv 5).SameLowF true (secDecl) emptyStart 0 heardFirst (secretAdv 0) := fun _ _ hr hr' _ _ =>
    ⟨secretAdv_match 5 0 hr hr', fun _ _ hx => by rw [secretAdv_told] at hx; cases hx⟩
  have honce : ∀ v, plainHw.freshRandom = true →
      (secretAdv v).OncePerAskF plainHw.freshRandom secDecl emptyStart :=
    fun v hf => by rw [show plainHw.freshRandom = false from rfl] at hf; cases hf
  have hv5 := (Gabbro.Core.Goal.ProbFresh.validF_congr_noRandom (fun q => rfl) true
    plainHw.freshRandom emptyCode plainHw emptyStart (secretAdv 5)).1
    (secretAdv_valid 5
      (Nat.lt_of_lt_of_le (by decide : (5 : Nat) < 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by decide))))
  have hv0 := (Gabbro.Core.Goal.ProbFresh.validF_congr_noRandom (fun q => rfl) true
    plainHw.freshRandom emptyCode plainHw emptyStart (secretAdv 0)).1
    (secretAdv_valid 0 (Nat.two_pow_pos 64))
  have hb5 := (Gabbro.Core.Goal.ProbFresh.blindAtF_congr_noRandom (fun q => rfl) true
    plainHw.freshRandom emptyStart 0 heardFirst (secretAdv 5)).1 (hb 5)
  have hb0 := (Gabbro.Core.Goal.ProbFresh.blindAtF_congr_noRandom (fun q => rfl) true
    plainHw.freshRandom emptyStart 0 heardFirst (secretAdv 0)).1 (hb 0)
  have hs' := (Gabbro.Core.Goal.ProbFresh.sameLowF_congr_noRandom (fun q => rfl) true
    plainHw.freshRandom emptyStart 0 heardFirst (secretAdv 5) (secretAdv 0)).1 hs
  have he := h.2 _ _ hv5 hv0 (honce 5) (honce 0) hb5 hb0 hs' 1 (fun o => o = some 5)
  have h5 : probOf (secDecl) emptyStart (secretAdv 5) (fun h => heardFirst h = some 5) 1 = 1 := by
    rw [secretAdv_prob, if_pos (secretAdv_first 5)]
  have h0 : probOf (secDecl) emptyStart (secretAdv 0) (fun h => heardFirst h = some 5) 1 = 0 := by
    rw [secretAdv_prob, if_neg (by
      show ¬ heardFirst ([] ++ [secretAdv 0 []]) = some 5
      rw [secretAdv_first 0]; intro hc; cases hc)]
  rw [Gabbro.Core.Goal.ProbFresh.probOfF_eq_probOf_of_noRandom (fun q => rfl),
    Gabbro.Core.Goal.ProbFresh.probOfF_eq_probOf_of_noRandom (fun q => rfl), h5, h0] at he
  exact one_ne_zero he

end Gabbro.Core.Ref
