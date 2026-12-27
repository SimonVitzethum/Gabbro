module

public import Core.Trusted.Runs.ProbSecure
public import Core.Trusted.Axiomatic.ProbB
public import Core.Trusted.Platform.S.Prob

@[expose] public section


namespace Gabbro.Core.Ref

/-- The expectation of `f` over the history after `n` more steps from the history `h`, under the adversary
    `A`: a random answer is drawn with its weights, every other step is the adversary's. This fresh-draw
    replacement is the semantics of the source only under row 17 (`Hw.freshRandom`); `ProbGuarantees`
    gates the once-per-ask premise on that field, and a text that declares random weights or a guessing
    bound must select the row for the goal to promise the bounds (`Goal.GabbroGoal`). -/
def expOf (decl : Decl) (u₀ : CSys) (A : Adversary) (f : List Choice → ℚ) (n : Nat) (h : List Choice) : ℚ :=
  expOfG (fun _ ch => (randomDraw decl ch.1).map fun r => r.2.2) (fun h ch d => withDraw decl (lastState u₀ h) ch d)
    A f n h

open Classical in
/-- The probability that the history after `n` steps from the start satisfies `P`. -/
noncomputable def probOf (decl : Decl) (u₀ : CSys) (A : Adversary) (P : List Choice → Prop) (n : Nat) : ℚ :=
  expOf decl u₀ A (fun h => if P h then 1 else 0) n []

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic
open Gabbro.Core.Ref

open Classical in
/-- The probability that the chain after `n` steps satisfies `P`. -/
noncomputable def probB (decl : Decl) (dom0 : Ctx → Nat) (A : AdversaryB) (P : List Execution → Prop) (n : Nat) : ℚ :=
  expB decl dom0 A (fun h => if P h then 1 else 0) n

end Gabbro.Core.Axiomatic

namespace Gabbro.Core.Goal.ProbFresh

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The field-dependent draw (`expOfF` on A, `expBF` on B, `expSF` on S): the expectation changes only
  where a draw can happen, so two draw policies that agree on every step (and on the fill wherever a
  draw happens) give the same expectation. In particular the field-dependent expectation is the old
  fresh-draw expectation where row 17 is set, and, for a declaration with no random question at all,
  it is the old expectation under either field value: without a random declaration nothing is drawn,
  and the payload stands as the adversary chose it.
-/

/-- Two draw policies that agree on every step, and on the fill wherever the second draws, give the
    same expectation. -/
theorem expOfG_congr {X : Type} {rnd₁ rnd₂ : List X → X → Option (List Nat)}
    {fill₁ fill₂ : List X → X → Nat → X} {A : List X → X} {f : List X → ℚ}
    (hrnd : ∀ h x, rnd₁ h x = rnd₂ h x)
    (hfill : ∀ h x d, rnd₂ h x ≠ none → fill₁ h x d = fill₂ h x d) :
    ∀ (n : Nat) (h : List X), expOfG rnd₁ fill₁ A f n h = expOfG rnd₂ fill₂ A f n h := by
  intro n
  induction n with
  | zero => intro h; rfl
  | succ n ih =>
    intro h
    cases hr2 : rnd₂ h (A h) with
    | none =>
      have hr1 : rnd₁ h (A h) = none := by rw [hrnd h (A h), hr2]
      simp only [expOfG, hr1, hr2]
      exact ih (h ++ [A h])
    | some ws =>
      have hr1 : rnd₁ h (A h) = some ws := by rw [hrnd h (A h), hr2]
      have hfun : (fun d => ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
            expOfG rnd₁ fill₁ A f n (h ++ [fill₁ h (A h) d])) =
          (fun d => ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
            expOfG rnd₂ fill₂ A f n (h ++ [fill₂ h (A h) d])) := by
        funext d
        rw [hfill h (A h) d (by rw [hr2]; exact Option.some_ne_none ws)]
        exact congrArg _ (ih (h ++ [fill₂ h (A h) d]))
      have hmap : (List.range ws.length).map (fun d =>
            ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) * expOfG rnd₁ fill₁ A f n (h ++ [fill₁ h (A h) d])) =
          (List.range ws.length).map (fun d =>
            ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) * expOfG rnd₂ fill₂ A f n (h ++ [fill₂ h (A h) d])) := by
        rw [hfun]
      simp only [expOfG, hr1, hr2, hmap]

/-! ### Machine A -/

/-- Without a random declaration no answer is a random draw. -/
theorem randomDraw_none_of {decl : Decl} (h : ∀ q, decl.random q = []) (ev : Option CEv) :
    randomDraw decl ev = none := by
  cases ev with
  | none => rfl
  | some e =>
    cases e with
    | act c r v d cell w => rfl
    | env r =>
      cases r <;> first
        | rfl
        | simp only [randomDraw, h, ↓reduceIte]
    | spec c pc n cell w sc ds => rfl
    | clockJump c d => rfl
    | noise cell w => rfl
    | glitch c pc r v cap => rfl
    | glitchPc c pc r v cap npc => rfl
    | undSet c pc r v cap npc => rfl
    | restore snap => rfl
    | undRegRead c r v => rfl
    | physObsCF c pc nxt => rfl

/-- The field-dependent draw of a declaration with no random question is no draw, under either field. -/
theorem rndF_none_of {decl : Decl} (h : ∀ q, decl.random q = []) (fresh : Bool) (ev : Option CEv) :
    rndF fresh decl ev = none := by
  cases fresh with
  | false => rfl
  | true => simp only [rndF, randomDraw_none_of h, Option.map_none]

/-- The field-dependent expectation over A is the fresh-draw expectation where row 17 is set. -/
theorem expOfF_true (decl : Decl) (u₀ : CSys) (A : Adversary) (f : List Choice → ℚ) (n : Nat)
    (h : List Choice) : expOfF true decl u₀ A f n h = expOf decl u₀ A f n h :=
  expOfG_congr (fun _ _ => rfl) (fun _ _ _ _ => rfl) n h

/-- The field-dependent probability over A is the fresh-draw probability where row 17 is set. -/
theorem probOfF_true (decl : Decl) (u₀ : CSys) (A : Adversary) (P : List Choice → Prop) (n : Nat) :
    probOfF true decl u₀ A P n = probOf decl u₀ A P n :=
  expOfF_true decl u₀ A _ n []

/-- Without a random declaration the field-dependent expectation over A is the old expectation:
    the draw is the identity, the payload stands as the adversary chose it. -/
theorem expOfF_eq_expOf_of_noRandom {decl : Decl} (h : ∀ q, decl.random q = []) (fresh : Bool)
    (u₀ : CSys) (A : Adversary) (f : List Choice → ℚ) (n : Nat) (h' : List Choice) :
    expOfF fresh decl u₀ A f n h' = expOf decl u₀ A f n h' := by
  apply expOfG_congr
  · intro hh ch
    rw [rndF_none_of h, randomDraw_none_of h, Option.map_none]
  · intro hh ch d hne
    rw [randomDraw_none_of h, Option.map_none] at hne
    exact (hne rfl).elim

/-- Without a random declaration the field-dependent probability over A is the old probability. -/
theorem probOfF_eq_probOf_of_noRandom {decl : Decl} (h : ∀ q, decl.random q = []) (fresh : Bool)
    (u₀ : CSys) (A : Adversary) (P : List Choice → Prop) (n : Nat) :
    probOfF fresh decl u₀ A P n = probOf decl u₀ A P n :=
  expOfF_eq_expOf_of_noRandom h fresh u₀ A _ n []

/-! ### Machine B -/

/-- Without a random declaration no new event is a random draw. -/
theorem rndB_none_of {decl : Decl} (h : ∀ q, decl.random q = []) (dom0 : Ctx → Nat)
    (hist : List Execution) (x : Execution) : rndB decl dom0 hist x = none := by
  cases hne : newEvent dom0 hist x with
  | none => simp only [rndB, hne]
  | some e =>
    cases e <;> simp only [rndB, hne, h, ↓reduceIte]

/-- The field-dependent draw of a declaration with no random question is no draw, under either field. -/
theorem rndBF_none_of {decl : Decl} (h : ∀ q, decl.random q = []) (fresh : Bool) (dom0 : Ctx → Nat)
    (hist : List Execution) (x : Execution) : rndBF fresh decl dom0 hist x = none := by
  cases fresh with
  | false => rfl
  | true => simp only [rndBF, rndB_none_of h]

/-- The field-dependent expectation over B is the fresh-draw expectation where row 17 is set. -/
theorem expBF_true (decl : Decl) (dom0 : Ctx → Nat) (A : AdversaryB) (f : List Execution → ℚ) (n : Nat) :
    expBF true decl dom0 A f n = expB decl dom0 A f n :=
  expOfG_congr (fun _ _ => rfl) (fun _ _ _ _ => rfl) n []

/-- The field-dependent probability over B is the fresh-draw probability where row 17 is set. -/
theorem probBF_true (decl : Decl) (dom0 : Ctx → Nat) (A : AdversaryB) (P : List Execution → Prop) (n : Nat) :
    probBF true decl dom0 A P n = probB decl dom0 A P n :=
  expBF_true decl dom0 A _ n

/-- Without a random declaration the field-dependent expectation over B is the old expectation. -/
theorem expBF_eq_expB_of_noRandom {decl : Decl} (h : ∀ q, decl.random q = []) (fresh : Bool)
    (dom0 : Ctx → Nat) (A : AdversaryB) (f : List Execution → ℚ) (n : Nat) :
    expBF fresh decl dom0 A f n = expB decl dom0 A f n := by
  apply expOfG_congr
  · intro hh x
    rw [rndBF_none_of h, rndB_none_of h]
  · intro hh x d hne
    rw [rndB_none_of h] at hne
    exact (hne rfl).elim

/-- Without a random declaration the field-dependent probability over B is the old probability. -/
theorem probBF_eq_probB_of_noRandom {decl : Decl} (h : ∀ q, decl.random q = []) (fresh : Bool)
    (dom0 : Ctx → Nat) (A : AdversaryB) (P : List Execution → Prop) (n : Nat) :
    probBF fresh decl dom0 A P n = probB decl dom0 A P n :=
  expBF_eq_expB_of_noRandom h fresh dom0 A _ n

/-! ### Machine S -/

/-- Without a random declaration no call is a random draw. -/
theorem drawS_none_of {img : S.SImage} (h : ∀ q, img.decl.random q = []) (ch : S.SChoice) :
    S.drawS img ch = none := by
  cases ch with
  | mk ev st =>
    cases ev with
    | none => rfl
    | some e =>
      cases e with
      | call k n args r ps =>
        cases hinput : img.io.input n args with
        | none => simp only [S.drawS, hinput]
        | some q => simp only [S.drawS, hinput, h q, ↓reduceIte]
      | exec k rip => rfl
      | drain k p => rfl
      | flush k addr => rfl
      | evict word => rfl
      | crash => rfl
      | fault addr v => rfl
      | glitch k r v => rfl
      | spec k script obs => rfl
      | outside party a v => rfl
      | outsideRead party a => rfl
      | sampled src v => rfl
      | trap k => rfl
      | flushDone k addr => rfl
      | wait k => rfl
      | offer k n => rfl
      | stopNow j k => rfl
      | undWrite party a v => rfl
      | undRead party a => rfl
      | undSet k r v => rfl
      | undRip k npc => rfl
      | copyOut a v => rfl
      | physObs a v => rfl
      | restore => rfl
      | clockJump v => rfl
      | resetDev k => rfl
      | crashWarm => rfl
      | evictTorn word mask => rfl
      | flushTorn k addr mask => rfl
      | giveWin src dst base size w => rfl
      | undRegRead k r v => rfl
      | undFlagsRead k v => rfl
      | undFlagsSet k v => rfl
      | aliasPage virt phys size => rfl
      | physObsCF k rip nxt => rfl
      | intr k => rfl
      | miss k => rfl
      | hwFlip k v => rfl
      | fork => rfl
      | glitchPc k r v npc fl => rfl

/-- The field-dependent draw of a declaration with no random question is no draw, under either field. -/
theorem drawSF_none_of {img : S.SImage} {os : S.Os} (h : ∀ q, img.decl.random q = []) (ch : S.SChoice) :
    S.drawSF img os ch = none := by
  cases hfr : os.freshRandom with
  | false => simp only [S.drawSF, hfr]
  | true => simp only [S.drawSF, hfr, drawS_none_of h]

/-- A pick that draws nothing under the fresh draw draws nothing under either field. -/
theorem drawSF_none_of_drawS_none {img : S.SImage} {os : S.Os} (ch : S.SChoice)
    (h : S.drawS img ch = none) : S.drawSF img os ch = none := by
  cases hosf : os.freshRandom with
  | false => simp only [S.drawSF, hosf]
  | true => simp only [S.drawSF, hosf, h]

/-- The field-dependent expectation on S is the fresh-draw expectation where row 17 is set. -/
theorem expSF_of_fresh {img : S.SImage} {os : S.Os} {hw : S.SHw} (hf : os.freshRandom = true)
    (A : S.SAdversary) (f : List S.SChoice → ℚ) (n : Nat) :
    S.expSF img os hw A f n = S.expS img os hw A f n := by
  apply expOfG_congr
  · intro hh ch
    simp only [S.drawSF, hf]
  · intro hh ch d _
    simp only [S.fillSF, hf]

/-- The field-dependent probability on S is the fresh-draw probability where row 17 is set. -/
theorem probSF_of_fresh {img : S.SImage} {os : S.Os} {hw : S.SHw} (hf : os.freshRandom = true)
    (A : S.SAdversary) (P : List S.SChoice → Prop) (n : Nat) :
    S.probSF img os hw A P n = S.probS img os hw A P n :=
  expSF_of_fresh hf A _ n

/-- Without a random declaration the field-dependent expectation on S is the old expectation: the
    draw is the identity, the answer stands as the host gave it. -/
theorem expSF_eq_expS_of_noRandom {img : S.SImage} {os : S.Os} {hw : S.SHw}
    (h : ∀ q, img.decl.random q = []) (A : S.SAdversary) (f : List S.SChoice → ℚ) (n : Nat) :
    S.expSF img os hw A f n = S.expS img os hw A f n := by
  apply expOfG_congr
  · intro hh ch
    rw [drawSF_none_of h, drawS_none_of h]
  · intro hh ch d hne
    rw [drawS_none_of h] at hne
    exact (hne rfl).elim

/-- Without a random declaration the field-dependent probability on S is the old probability. -/
theorem probSF_eq_probS_of_noRandom {img : S.SImage} {os : S.Os} {hw : S.SHw}
    (h : ∀ q, img.decl.random q = []) (A : S.SAdversary) (P : List S.SChoice → Prop) (n : Nat) :
    S.probSF img os hw A P n = S.probS img os hw A P n :=
  expSF_eq_expS_of_noRandom h A _ n


/-- At the set field the fill on A is the old fresh draw. -/
theorem withDrawF_true (decl : Decl) (u : CSys) (ch : Choice) (d : Nat) :
    withDrawF true decl u ch d = withDraw decl u ch d := rfl

/-- At the set field the draw weights on A are the old ones. -/
theorem rndF_true (decl : Decl) (ev : Option CEv) :
    rndF true decl ev = (randomDraw decl ev).map (fun r => r.2.2) := rfl

/-- At the set field the fill on B is the old fresh draw. -/
theorem fillBF_true (dom0 : Ctx → Nat) (h : List Execution) (x : Execution) (d : Nat) :
    fillBF true dom0 h x d = fillB dom0 h x d := rfl

/-- At the set field the draw weights on B are the old ones. -/
theorem rndBF_true (decl : Decl) (dom0 : Ctx → Nat) (h : List Execution) (x : Execution) :
    rndBF true decl dom0 h x = rndB decl dom0 h x := rfl

/-! ### Reached congruence and the no-random identifications -/

/-- Two draw policies that agree on every step, and on the fill wherever the second draws, reach the
    same histories. -/
theorem ReachedG_congr {X : Type} {rnd₁ rnd₂ : List X → X → Option (List Nat)}
    {fill₁ fill₂ : List X → X → Nat → X} {A : List X → X}
    (hrnd : ∀ h x, rnd₁ h x = rnd₂ h x)
    (hfill : ∀ h x d, rnd₂ h x ≠ none → fill₁ h x d = fill₂ h x d)
    {h : List X} (hr : ReachedG rnd₁ fill₁ A h) : ReachedG rnd₂ fill₂ A h := by
  induction hr with
  | nil => exact ReachedG.nil
  | @step h0 d hd hr ih =>
    have h1 : rnd₁ h0 (A h0) = rnd₂ h0 (A h0) := hrnd h0 (A h0)
    cases h2 : rnd₂ h0 (A h0) with
    | none =>
      rw [h1] at hd
      have hs := ReachedG.step d hd ih
      simp only [h2] at hs
      simp only [h1, h2]
      exact hs
    | some ws =>
      rw [h1] at hd
      have hs := ReachedG.step d hd ih
      simp only [h2] at hs
      simp only [h1, h2, hfill h0 (A h0) d (by rw [h2]; exact Option.some_ne_none ws)]
      exact hs

/-- Without a random declaration the reached histories over A are the same under either field. -/
theorem reachedF_congr_noRandom {decl : Decl} (h : ∀ q, decl.random q = [])
    (f₁ f₂ : Bool) (u₀ : CSys) (A : Adversary) (h' : List Choice) :
    ReachedF f₁ decl u₀ A h' ↔ ReachedF f₂ decl u₀ A h' := by
  constructor
  · intro hr
    exact ReachedG_congr (fun _ ch => by rw [rndF_none_of h, rndF_none_of h])
      (fun _ _ _ hne => by rw [rndF_none_of h] at hne; exact (hne rfl).elim) hr
  · intro hr
    exact ReachedG_congr (fun _ ch => by rw [rndF_none_of h, rndF_none_of h])
      (fun _ _ _ hne => by rw [rndF_none_of h] at hne; exact (hne rfl).elim) hr

/-- Without a random declaration, validity over A is the same under either field: no answer is drawn,
    so the step checked is the raw pick under both. -/
theorem validF_congr_noRandom {decl : Decl} (h : ∀ q, decl.random q = [])
    (f₁ f₂ : Bool) (code : Code) (hw : Hw) (u₀ : CSys) (A : Adversary) :
    A.ValidF f₁ code decl hw u₀ ↔ A.ValidF f₂ code decl hw u₀ := by
  have hwd : ∀ (f : Bool) (u : CSys) (ch : Choice) (d : Nat), withDrawF f decl u ch d = ch := by
    intro f u ch d
    cases f with
    | false => rfl
    | true => simp only [withDrawF, withDraw, randomDraw_none_of h]
  constructor
  · intro hv hh d hr hd
    have hr₂ : ReachedF f₁ decl u₀ A hh := (reachedF_congr_noRandom h f₂ f₁ u₀ A hh).1 hr
    have hd₂ : Drawable (rndF f₁ decl (A hh).1) d := by
      simp only [rndF_none_of h] at hd ⊢
      exact hd
    have hstep := hv hh d hr₂ hd₂
    simp only [hwd] at hstep ⊢
    exact hstep
  · intro hv hh d hr hd
    have hr₂ : ReachedF f₂ decl u₀ A hh := (reachedF_congr_noRandom h f₁ f₂ u₀ A hh).1 hr
    have hd₂ : Drawable (rndF f₂ decl (A hh).1) d := by
      simp only [rndF_none_of h] at hd ⊢
      exact hd
    have hstep := hv hh d hr₂ hd₂
    simp only [hwd] at hstep ⊢
    exact hstep

/-- Without a random declaration, blindness over A is the same under either field. -/
theorem blindF_congr_noRandom {decl : Decl} (h : ∀ q, decl.random q = [])
    (f₁ f₂ : Bool) (code : Code) (hw : Hw) (u₀ : CSys) (ℓ : Nat) (A : Adversary) :
    A.BlindF f₁ code decl hw u₀ ℓ ↔ A.BlindF f₂ code decl hw u₀ ℓ := by
  constructor
  · intro hb hh hh' hr hr' hv he
    exact hb hh hh' ((reachedF_congr_noRandom h f₂ f₁ u₀ A hh).1 hr)
      ((reachedF_congr_noRandom h f₂ f₁ u₀ A hh').1 hr') hv he
  · intro hb hh hh' hr hr' hv he
    exact hb hh hh' ((reachedF_congr_noRandom h f₁ f₂ u₀ A hh).1 hr)
      ((reachedF_congr_noRandom h f₁ f₂ u₀ A hh').1 hr') hv he

/-- Without a random declaration, deciding from the observation is the same under either field. -/
theorem blindAtF_congr_noRandom {Obs : Type} {decl : Decl} (h : ∀ q, decl.random q = [])
    (f₁ f₂ : Bool) (u₀ : CSys) (ℓ : Nat) (obs : List Choice → Obs) (A : Adversary) :
    A.BlindAtF f₁ decl u₀ ℓ obs ↔ A.BlindAtF f₂ decl u₀ ℓ obs := by
  constructor
  · intro hb hh hh' hr hr' ho hp
    exact hb hh hh' ((reachedF_congr_noRandom h f₂ f₁ u₀ A hh).1 hr)
      ((reachedF_congr_noRandom h f₂ f₁ u₀ A hh').1 hr') ho hp
  · intro hb hh hh' hr hr' ho hp
    exact hb hh hh' ((reachedF_congr_noRandom h f₁ f₂ u₀ A hh).1 hr)
      ((reachedF_congr_noRandom h f₁ f₂ u₀ A hh').1 hr') ho hp

/-- Without a random declaration, making the same choices is the same under either field. -/
theorem sameLowF_congr_noRandom {Obs : Type} {decl : Decl} (h : ∀ q, decl.random q = [])
    (f₁ f₂ : Bool) (u₀ : CSys) (ℓ : Nat) (obs : List Choice → Obs) (A A' : Adversary) :
    A.SameLowF f₁ decl u₀ ℓ obs A' ↔ A.SameLowF f₂ decl u₀ ℓ obs A' := by
  constructor
  · intro hb hh hh' hr hr' ho hp
    exact hb hh hh' ((reachedF_congr_noRandom h f₂ f₁ u₀ A hh).1 hr)
      ((reachedF_congr_noRandom h f₂ f₁ u₀ A' hh').1 hr') ho hp
  · intro hb hh hh' hr hr' ho hp
    exact hb hh hh' ((reachedF_congr_noRandom h f₁ f₂ u₀ A hh).1 hr)
      ((reachedF_congr_noRandom h f₁ f₂ u₀ A' hh').1 hr') ho hp

/-- Without a random declaration the reached chains over B are the same under either field. -/
theorem reachedBF_congr_noRandom {decl : Decl} (h : ∀ q, decl.random q = [])
    (f₁ f₂ : Bool) (dom0 : Ctx → Nat) (A : AdversaryB) (h' : List Execution) :
    ReachedBF f₁ decl dom0 A h' ↔ ReachedBF f₂ decl dom0 A h' := by
  constructor
  · intro hr
    exact ReachedG_congr (fun _ x => by rw [rndBF_none_of h, rndBF_none_of h])
      (fun _ _ _ hne => by rw [rndBF_none_of h] at hne; exact (hne rfl).elim) hr
  · intro hr
    exact ReachedG_congr (fun _ x => by rw [rndBF_none_of h, rndBF_none_of h])
      (fun _ _ _ hne => by rw [rndBF_none_of h] at hne; exact (hne rfl).elim) hr

/-- A valid adversary on S issues every call from a thread standing at its syscall instruction:
    the structural once-per-ask clause. -/
theorem onceS_of_validF {img : S.SImage} {os : S.Os} {hw : S.SHw} {A : S.SAdversary}
    (hv : S.ValidSF img os hw A) : S.OnceS img os hw A := by
  intro h d hr hd k n args r ps hcall
  rcases hv.2 h d hr hd with ⟨hwait, -⟩ | ⟨e, he, hstep⟩
  · rw [hcall] at hwait
    cases hwait
  · have hee : e = .call k n args r ps := Option.some.inj (he.symm.trans hcall)
    subst hee
    obtain ⟨s', hs'⟩ : ∃ s', (S.pickSF img os hw A h d).2 = s' := ⟨_, rfl⟩
    rw [hs'] at hstep
    cases hstep with
    | call hk _ hcodei _ _ _ _ _ _ _ _ _ =>
      exact ⟨_, hk, hcodei, rfl, rfl⟩

end Gabbro.Core.Goal.ProbFresh
