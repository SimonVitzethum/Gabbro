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

/-- The outside lets the secret answer `v` arrive at context `0` while it runs, and waits otherwise. -/
def secretAdv (v : Nat) : Adversary := fun h =>
  if (lastState emptyStart h).ref.started 0 = true ∧ (lastState emptyStart h).ref.ended 0 = false then
    (some (.env (.recv 0 (secretMsg v))),
      ⟨(Step.recv 0 (secretMsg v)).apply (lastState emptyStart h).ref,
        afterOutside emptyCode (.recv 0 (secretMsg v)) (lastState emptyStart h).ctl,
        (lastState emptyStart h).uarch, (lastState emptyStart h).timeline⟩)
  else (none, lastState emptyStart h)

theorem secretAdv_draw (v : Nat) (h : List Choice) :
    randomDraw (probDecl []) (secretAdv v h).1 = none := by
  unfold secretAdv
  split <;> rfl

theorem lastState_snoc (h : List Choice) (x : Choice) : lastState emptyStart (h ++ [x]) = x.2 := by
  simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.map_some,
    Option.getD_some]

/-- On every history it reaches, context `0` runs and the timeline is empty. -/
theorem secretAdv_reached (v : Nat) (h : List Choice) (hr : Reached (probDecl []) emptyStart (secretAdv v) h) :
    (lastState emptyStart h).ref.started 0 = true ∧ (lastState emptyStart h).ref.ended 0 = false ∧
      (lastState emptyStart h).timeline = [] := by
  induction hr with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | @step h d _ ih =>
    have hd : (Option.map (fun r => r.2.2) (randomDraw (probDecl []) (secretAdv v h).1)) = none := by
      rw [secretAdv_draw]
      rfl
    rw [hd, lastState_snoc]
    obtain ⟨h1, h2, h3⟩ := ih
    unfold secretAdv
    rw [if_pos ⟨h1, h2⟩]
    exact ⟨h1, h2, h3⟩

theorem secretAdv_view (v : Nat) (h : List Choice) (hr : Reached (probDecl []) emptyStart (secretAdv v) h) :
    pickOf 0 (secretAdv v h) = some (.env (.recv 0 (secretMsg 0))) := by
  obtain ⟨h1, h2, _⟩ := secretAdv_reached v h hr
  unfold secretAdv
  rw [if_pos ⟨h1, h2⟩]
  show (if Flows 1 0 then _ else _) = _
  rw [if_neg (by decide)]
  rfl

theorem secretAdv_valid (v : Nat) : (secretAdv v).Valid emptyCode (probDecl []) plainHw emptyStart := by
  intro h d _
  refine ⟨(by unfold secretAdv; split <;> intro hc <;> cases hc),
    fun l v => (by unfold secretAdv; split <;> intro hc <;> cases hc),
    fun c r v cap => (by unfold secretAdv; split <;> intro hc <;> cases hc), ?_⟩
  have hw : withDraw (probDecl []) (lastState emptyStart h) (secretAdv v h) d = secretAdv v h := by
    unfold withDraw
    rw [secretAdv_draw]
  rw [hw]
  unfold secretAdv
  split
  · rename_i hc
    refine Or.inl (CStep.env (fun hf => ?_) hc.1)
    have := hf 0 hc.1 rfl
    rw [hc.2] at this
    cases this
  · exact Or.inr ⟨rfl, rfl⟩

theorem secretAdv_first (v : Nat) : firstAnswer 0 ([] ++ [secretAdv v []]) = some v := by
  unfold secretAdv
  rw [if_pos ⟨rfl, rfl⟩]
  rfl

open Classical in
theorem secretAdv_prob (v : Nat) (P : List Choice → Prop) :
    probOf (probDecl []) emptyStart (secretAdv v) P 1 = if P ([] ++ [secretAdv v []]) then 1 else 0 := by
  unfold probOf expOf
  simp only [expOfG, secretAdv_draw, Option.map_none]

/-- Noninterference in probability can fail: an observation that shows the first answer sees the secret. -/
theorem probNoninterferent_refutable :
    ¬ ProbNoninterferent emptyCode (probDecl []) plainHw emptyStart 0 (firstAnswer 0) := by
  intro h
  have hb : ∀ v, (secretAdv v).BlindAt (probDecl []) emptyStart 0 (firstAnswer 0) := fun v h h' hr hr' _ => by
    rw [secretAdv_view v h hr, secretAdv_view v h' hr']
  have hs : (secretAdv 5).SameLow (probDecl []) emptyStart 0 (firstAnswer 0) (secretAdv 0) := fun h h' hr hr' _ => by
    rw [secretAdv_view 5 h hr, secretAdv_view 0 h' hr']
  have he := h _ _ (secretAdv_valid 5) (secretAdv_valid 0) (hb 5) (hb 0) hs 1 (fun o => o = some 5)
  have h5 : probOf (probDecl []) emptyStart (secretAdv 5) (fun h => firstAnswer 0 h = some 5) 1 = 1 := by
    rw [secretAdv_prob, if_pos (secretAdv_first 5)]
  have h0 : probOf (probDecl []) emptyStart (secretAdv 0) (fun h => firstAnswer 0 h = some 5) 1 = 0 := by
    rw [secretAdv_prob, if_neg (by show ¬ firstAnswer 0 ([] ++ [secretAdv 0 []]) = some 5; rw [secretAdv_first 0]; intro hc; cases hc)]
  rw [h5, h0] at he
  exact one_ne_zero he

end Gabbro.Core.Ref
