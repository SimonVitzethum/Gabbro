module

public import Core.Trusted.Runs.Prob
public import Core.Trusted.Proofs.Code.FreshDraw
public import Mathlib.Tactic.NormNum

/-
  The probabilistic guarantees are not degenerate: a declaration that bounds the probability of not having
  ended after no step by zero is broken by every adversary, here the one that only waits; and a program that
  declares no probabilistic bound keeps them.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Code without instructions. -/
def emptyCode : Code := { instr := fun _ => none, entry := fun _ => 0 }

/-- A hardware choice with unit durations, one shared timing cell, nothing confined and no faults. -/
def plainHw : Hw :=
  { dur := fun _ _ => 1, timingCell := fun _ => 0, touch := fun w _ _ => w, isolated := fun _ => false,
    hash := fun a b => a + b, confined := fun _ => false, faults := false,
    outsideTouches := fun _ => false, wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0,
    clock := fun _ _ => 0, cpuFaults := false, crashes := false, specBarrier := false, mca := false,
        memPartitioned := fun _ => true, corePartitioned := fun _ => true, stableHw := true, imageIntact := true,
        noPartialReset := true, zeroesFresh := true }

/-- Declarations with the given probabilistic bounds and nothing else. -/
def probDecl (ends : List (Ctx × Nat × Nat × Nat)) : Decl :=
  { constDuration := none, budget := fun _ => none, memLimit := fun _ => none, holdLimit := fun _ => none,
    recover := fun _ => true, outside := fun _ => false, clearance := fun _ => 0, release := fun _ _ => false,
    level := fun _ => 0, deterministic := false, items := fun _ => false, random := fun _ => [], ends := ends,
    terminates := fun _ => false, expected := fun _ => none, privacy := fun _ => none, guess := fun _ => none, protocol := fun _ => none, share := fun _ => none, session := fun _ => none, reach := fun _ => none, faults := none }

/-- The adversary that only waits. -/
def waitAdversary (u₀ : CSys) : Adversary := fun h => (none, lastState u₀ h)

theorem waitAdversary_valid (fresh : Bool) (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) :
    (waitAdversary u₀).ValidF fresh code decl hw u₀ := by
  intro hh d _ _
  cases fresh with
  | false => exact Or.inr ⟨rfl, rfl⟩
  | true => exact Or.inr ⟨rfl, rfl⟩

theorem waitAdversary_once (fresh : Bool) (decl : Decl) (u₀ : CSys) :
    (waitAdversary u₀).OncePerAskF fresh decl u₀ :=
  fun _ _ _ _ _ hd => by cases hd

open Classical in
/-- The probabilistic guarantees can fail: context `0` has not ended after no step with probability one,
    above the declared bound zero. -/
theorem probGuarantees_refutable {kept : Prop} :
    ¬ ProbGuarantees emptyCode (probDecl [(0, 0, 1, 1)]) plainHw (codeInit emptyCode fun _ => 0) 0 (fun _ => True)
      kept := by
  intro h
  obtain ⟨-, hpos⟩ := h
  obtain ⟨h1, -⟩ := hpos (waitAdversary _) (waitAdversary_valid _ _ _ _ _)
    (fun _ => waitAdversary_once _ _ _) (fun _ _ => True.intro)
  have hb := h1 0 0 1 1 (List.mem_singleton_self _) 0
  have hp : probOfF plainHw.freshRandom (probDecl [(0, 0, 1, 1)]) (codeInit emptyCode fun _ => 0) (waitAdversary (codeInit emptyCode fun _ => 0))
      (fun h => StepsWithoutEnd emptyCode (probDecl [(0, 0, 1, 1)]) plainHw (codeInit emptyCode fun _ => 0) 0 0 (beforeHw h)) 0 = 1 := by
    show (if StepsWithoutEnd emptyCode (probDecl [(0, 0, 1, 1)]) plainHw (codeInit emptyCode fun _ => 0) 0 0 [] then (1 : ℚ) else 0) = 1
    rw [if_pos ⟨Or.inl rfl, Or.inl (Nat.zero_le _), fun _ h => absurd h List.not_mem_nil⟩]
  rw [hp] at hb
  norm_num at hb

/-- The probabilistic guarantees hold of a program that declares no probabilistic bound. -/
theorem probGuarantees_satisfiable (code : Code) (hw : Hw) (u₀ : CSys) (ℓ : Nat)
    (within : List (Option CEv) → Prop) (kept : Prop) : ProbGuarantees code (probDecl []) hw u₀ ℓ within kept := by
  refine ⟨fun q ws hq hne => absurd hq.symm hne, fun A _ _ _ => ?_⟩
  refine ⟨fun c n p r hm => ?_, fun c hc => ?_, fun c b hb => ?_, fun q p r A' hq => ?_,
    fun q p r b hq => ?_⟩
  · cases hm
  · cases hc
  · cases hb
  · cases hq
  · cases hq

/-- Declarations whose every random question carries the single weight `1`. -/
def probDeclWeighted (es : List (Ctx × Nat × Nat × Nat)) : Decl :=
  { probDecl es with random := fun _ => [1] }

/-- The weights premise of `ProbGuarantees` (and of `ProbGuaranteesB`, over the same `decl.random`) has a
    witness in which the premise is met non-trivially: a declaration whose every random question carries the
    nonempty weight list `[1]`, whose weights sum to one. -/
theorem probDecl_weights_erfuellbar (es : List (Ctx × Nat × Nat × Nat)) :
    ∀ q ws, (probDeclWeighted es).random q = ws → ws ≠ [] → 0 < ws.sum := by
  intro q ws hq _
  rw [← hq]
  show 0 < [1].sum
  exact Nat.zero_lt_one

/-- The start with no context started: no step of the code or of the outside is enabled there. -/
def idleStart : CSys := ⟨{ State.empty (fun _ => 0) none with started := fun _ => false },
  fun c => Ctl.init emptyCode c, fun _ => 0, []⟩

/-- Declarations with a unit privacy factor at every question and no other probabilistic bound. -/
def privacyDecl : Decl := { probDecl [] with privacy := fun _ => some (1, 1), qlabel := fun _ => 1 }

/-- The allocator adversary: at each history it allocates at the base counting its earlier allocations,
    so its next base depends on its own past choices, which its view shows. -/
def allocAdv (u₀ : CSys) : Adversary := fun h =>
  (some (.act 0 (some (.alloc 0 (h.countP fun ch => (allocBase ch.1).isSome) 1 0 .data 0 0 (fun _ => none) false 0))
    true 1 0 0 false), u₀)

/-- `viewOf` shows an allocation's base exactly where the step allocates: the projected allocation step
    carries the base, and every other step's view allocates nothing. -/
theorem viewOf_alloc_isSome (decl : Decl) (ch : Choice) :
    (allocBase (viewOf decl ch)).isSome = (allocBase ch.1).isSome := by
  rcases ch with ⟨e, u⟩
  cases e with
  | none => rfl
  | some ev =>
    cases ev with
    | act c r v d cell w rd =>
      cases r with
      | none => rfl
      | some st => cases st <;> rfl
    | env r =>
      cases r <;> first
        | rfl
        | (rename_i c m
           by_cases hcond : decl.random m.qid ≠ [] ∨ (decl.privacy m.qid).isSome
           · show (allocBase (if decl.random m.qid ≠ [] ∨ (decl.privacy m.qid).isSome then
                 some (.env (.recv c { m with payload := 0 })) else some (.env (.recv c m)))).isSome =
               (allocBase (some (.env (.recv c m)))).isSome
             rw [if_pos hcond]
             rfl
           · show (allocBase (if decl.random m.qid ≠ [] ∨ (decl.privacy m.qid).isSome then
                 some (.env (.recv c { m with payload := 0 })) else some (.env (.recv c m)))).isSome =
               (allocBase (some (.env (.recv c m)))).isSome
             rw [if_neg hcond])
    | spec c pc n cell w sc => rfl
    | noise cell w => rfl
    | glitch c pc r' v cap => rfl
    | glitchPc c pc r' v cap npc => rfl
    | clockJump c d => rfl
    | undSet c pc r v cap npc => rfl
    | restore snap => rfl
    | undRegRead c r v => rfl
    | physObsCF c pc nxt => rfl

/-- Counting allocations in a history and in its view agree. -/
theorem countP_allocBase_viewOf (decl : Decl) : ∀ h : List Choice,
    (h.map (viewOf decl)).countP (fun e => (allocBase e).isSome) =
      h.countP (fun ch => (allocBase ch.1).isSome)
  | [] => rfl
  | ch :: h => by
    rw [List.map_cons, List.countP_cons, List.countP_cons, viewOf_alloc_isSome decl ch,
      countP_allocBase_viewOf decl h]

/-- A memoryful allocator is blind: the base it hands out next is read off its view, which carries every
    base it handed out before, so it may give the next base from that count and still decide from its view
    only; and the view does tell its past bases apart. -/
theorem blind_allocator_erfuellbar :
    (allocAdv idleStart).BlindF true emptyCode (probDecl []) plainHw idleStart 0 ∧
    allocBase (allocAdv idleStart []).1 = some 0 ∧
    allocBase (allocAdv idleStart [allocAdv idleStart []]).1 = some 1 ∧
    ReachedF true (probDecl []) idleStart (allocAdv idleStart) [allocAdv idleStart []] ∧
    viewOf (probDecl []) (allocAdv idleStart []) ≠
      viewOf (probDecl []) (allocAdv idleStart [allocAdv idleStart []]) := by
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · intro h h' _ _ hview _
    have hcount : h.countP (fun ch => (allocBase ch.1).isSome) =
        h'.countP (fun ch => (allocBase ch.1).isSome) := by
      have h1 : h.map (viewOf (probDecl [])) = h'.map (viewOf (probDecl [])) := congrArg Prod.fst hview
      have h2 : (h.map (viewOf (probDecl []))).countP (fun e => (allocBase e).isSome) =
          (h'.map (viewOf (probDecl []))).countP (fun e => (allocBase e).isSome) :=
        congrArg (List.countP (fun e => (allocBase e).isSome)) h1
      rw [countP_allocBase_viewOf, countP_allocBase_viewOf] at h2
      exact h2
    refine ⟨rfl, ?_, rfl, ?_, Or.inl rfl, ?_, rfl,
      fun x y hx hy => (Option.some.inj hx).symm.trans (Option.some.inj hy)⟩
    · intro x y hx hy
      have hx' : x = h.countP (fun ch => (allocBase ch.1).isSome) := (Option.some.inj hx).symm
      have hy' : y = h'.countP (fun ch => (allocBase ch.1).isSome) := (Option.some.inj hy).symm
      rw [hx', hy', hcount]
    · intro hn _
      have hact : actOf (allocAdv idleStart h).1 = some 0 := rfl
      rw [hact] at hn
      cases hn
    · intro x y hx hy
      have hx' : x = true := (Option.some.inj hx).symm
      have hy' : y = true := (Option.some.inj hy).symm
      rw [hx', hy']
  · exact ReachedG.step 0 (by intro ws hw; cases hw) ReachedG.nil
  · intro heq
    have hb := congrArg allocBase heq
    change (some 0 : Option Nat) = some 1 at hb
    cases hb

theorem randomDraw_privacyDecl_none (ch : Choice) : randomDraw privacyDecl ch.1 = none := by
  rcases ch with ⟨e, u⟩
  cases e with
  | none => rfl
  | some ev =>
    cases ev with
    | env r => cases r <;> rfl
    | act c r v d cell w rd => rfl
    | spec c pc n cell w sc => rfl
    | noise cell w => rfl
    | glitch c pc r' v cap => rfl
    | glitchPc c pc r' v cap npc => rfl
    | clockJump c d => rfl
    | undSet c pc r v cap npc => rfl
    | restore snap => rfl
    | undRegRead c r v => rfl
    | physObsCF c pc nxt => rfl

/-- No outside step is possible from `idleStart`: every step is an outside step by a party the
    declarations do not have, a crash or fault the hardware does not have, or a message to a context
    that is not started. -/
theorem noOutsideStep_idle (r : Step) :
    OutsideStep privacyDecl plainHw plainHw.confined plainHw.faults plainHw.crashes idleStart.ref r → False := by
  intro ho
  cases r <;> simp only [OutsideStep, privacyDecl, probDecl, plainHw, idleStart, State.empty, List.mem_nil_iff,
      false_and, and_false, or_false, exists_false, Bool.false_eq_true, Bool.true_eq_false, Bool.false_or, Bool.or_false] at ho <;>
    first | exact False.elim ho.1 | (rcases ho.1 with h | ⟨_, _, _, h, _⟩ <;> cases h) |
      exact False.elim ho.2 | (rcases ho.1 with h | h <;> cases h) | (rcases ho with h | h <;> cases h) | cases ho.1 | cases ho | cases ho.2 | (exact absurd ho.1 (by simp only [privacyDecl]))

/-- A valid adversary from `idleStart` waits at every reached history. -/
theorem wait_of_valid_idle (A : Adversary) (hA : A.ValidF true emptyCode privacyDecl plainHw idleStart)
    (h : List Choice) (hr : ReachedF true privacyDecl idleStart A h)
    (hl : lastState idleStart h = idleStart) : A h = (none, idleStart) := by
  have hrnd : randomDraw privacyDecl (A h).1 = none := randomDraw_privacyDecl_none (A h)
  have hd : Drawable ((randomDraw privacyDecl (A h).1).map fun r => r.2.2) 0 := by
    intro ws hw
    rw [hrnd] at hw
    cases hw
  have hstep := hA h 0 hr hd
  have hfill : withDraw privacyDecl (lastState idleStart h) (A h) 0 = A h := by
    unfold withDraw
    rw [hrnd]
  simp only [withDrawF] at hstep
  rw [hfill, hl] at hstep
  have key : ∀ e v, CStepOrWait emptyCode privacyDecl plainHw idleStart e v → (e, v) = (none, idleStart) := by
    intro e v hstep
    rcases hstep with hstep | ⟨h1, h2⟩
    · exfalso
      cases hstep with
      | act _ _ hstart _ _ _ =>
        simp only [idleStart] at hstart
        cases hstart
      | env ho => exact noOutsideStep_idle _ ho
      | spec _ _ hstart _ _ _ _ =>
        simp only [idleStart] at hstart
        cases hstart
      | noise htouch =>
        simp only [plainHw] at htouch
        rcases htouch with h | ⟨d, -, h⟩ | ⟨d, -, h⟩ | h <;> cases h
      | glitch _ _ _ hstart _ =>
        simp only [idleStart] at hstart
        cases hstart
      | glitchPc _ _ _ hstart _ _ =>
        simp only [idleStart] at hstart
        cases hstart
      | clockJump hdev =>
        obtain ⟨_, _, hdev⟩ := hdev
        exact absurd hdev (Nat.lt_irrefl 0)
      | undSet _ _ _ hstart _ _ _ =>
        simp only [idleStart] at hstart
        cases hstart
      | undRegRead hno _ _ => simp only [plainHw, ↓reduceCtorEq] at hno
      | physObsCF hno _ _ => simp only [plainHw, ↓reduceCtorEq] at hno
      | restore hno =>
        simp only [plainHw] at hno
        cases hno
    · exact Prod.ext h1 h2
  have hpair : A h = ((A h).1, (A h).2) := (Prod.ext rfl rfl).symm
  rw [hpair]
  exact key _ _ hstep

/-- Every history a valid adversary reaches from `idleStart` is a waiting history there. -/
theorem lastState_idleStart (A : Adversary) (hA : A.ValidF true emptyCode privacyDecl plainHw idleStart) :
    ∀ h, ReachedF true privacyDecl idleStart A h → lastState idleStart h = idleStart ∧ A h = (none, idleStart) := by
  intro h hr
  induction hr with
  | nil => exact ⟨rfl, wait_of_valid_idle A hA [] ReachedG.nil rfl⟩
  | @step h d _ hr ih =>
    obtain ⟨hl, hAh⟩ := ih
    have hrnd : randomDraw privacyDecl (A h).1 = none := congrArg (randomDraw privacyDecl) (congrArg Prod.fst hAh)
    have hlast : lastState idleStart (h ++ [(match (randomDraw privacyDecl (A h).1).map (fun r => r.2.2) with
        | some _ => withDraw privacyDecl (lastState idleStart h) (A h) d
        | none => A h)]) = idleStart := by
      simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.map_some,
        Option.getD_some]
      simp only [rndF, withDrawF, hrnd, Option.map_none]
      show (A h).2 = idleStart
      rw [hAh]
    refine ⟨hlast, wait_of_valid_idle A hA _ (ReachedG.step d (by
      intro ws hw
      simp only [rndF, hrnd, Option.map_none] at hw
      cases hw) hr) hlast⟩

/-- Two valid adversaries from `idleStart` give every expectation the same value: both only wait. -/
theorem expOf_eq_of_idle (A A' : Adversary)
    (hA : A.ValidF true emptyCode privacyDecl plainHw idleStart)
    (hA' : A'.ValidF true emptyCode privacyDecl plainHw idleStart) (f : List Choice → ℚ) :
    ∀ k h, ReachedF true privacyDecl idleStart A h → ReachedF true privacyDecl idleStart A' h →
      expOf privacyDecl idleStart A f k h = expOf privacyDecl idleStart A' f k h := by
  intro k
  induction k with
  | zero => intro h _ _; rfl
  | succ k ih =>
    intro h hr hr'
    have hAh := (lastState_idleStart A hA h hr).2
    have hA'h := (lastState_idleStart A' hA' h hr').2
    have hrnd : randomDraw privacyDecl (A h).1 = none := congrArg (randomDraw privacyDecl) (congrArg Prod.fst hAh)
    have hrnd' : randomDraw privacyDecl (A' h).1 = none := congrArg (randomDraw privacyDecl) (congrArg Prod.fst hA'h)
    have hd : Drawable ((randomDraw privacyDecl (A h).1).map fun r => r.2.2) 0 := by
      intro ws hw
      rw [hrnd] at hw
      cases hw
    have hd' : Drawable ((randomDraw privacyDecl (A' h).1).map fun r => r.2.2) 0 := by
      intro ws hw
      rw [hrnd'] at hw
      cases hw
    have hstep : ReachedF true privacyDecl idleStart A (h ++ [(none, idleStart)]) := by
      have hs := ReachedG.step 0 hd hr
      simp only [rndF, withDrawF, hrnd, hAh] at hs
      exact hs
    have hstep' : ReachedF true privacyDecl idleStart A' (h ++ [(none, idleStart)]) := by
      have hs := ReachedG.step 0 hd' hr'
      simp only [rndF, withDrawF, hrnd', hA'h] at hs
      exact hs
    unfold expOf
    simp only [expOfG, hrnd, hrnd', Option.map_none, hAh, hA'h]
    exact ih _ hstep hstep'

/-- The probabilistic guarantees hold of a declaration whose only bound is a unit privacy factor, over
    the whole run: from the idle start every valid adversary only waits, so two such adversaries give
    every event over sends, times, shared cells and enabled changes the same probability. -/
theorem probGuarantees_privacyFull_erfuellbar {kept : Prop} :
    ProbGuarantees emptyCode privacyDecl plainHw idleStart 0 (fun _ => True) kept := by
  refine ⟨fun q ws hq hne => absurd hq.symm hne, fun A hA _ _ => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c n p r hm
    change (c, n, p, r) ∈ ([] : List (Ctx × Nat × Nat × Nat)) at hm
    cases hm
  · intro c hc
    cases hc
  · intro c b hb
    change (none : Option Nat) = some b at hb
    cases hb
  · intro q p r A' hpriv _ _ hA'Valid _ _ _ _ k T
    have hpr : p = 1 ∧ r = 1 := by
      change (some (1, 1) : Option (Nat × Nat)) = some (p, r) at hpriv
      injection hpriv with h1
      injection h1 with hp hr
      exact ⟨hp.symm, hr.symm⟩
    obtain ⟨rfl, rfl⟩ := hpr
    have hprob : probOf privacyDecl idleStart A
          (fun h => T (sendsOf h, sendTimes plainHw h, sharedSeen plainHw h,
            enabledChanges emptyCode privacyDecl plainHw idleStart 0 h)) k =
        probOf privacyDecl idleStart A'
          (fun h => T (sendsOf h, sendTimes plainHw h, sharedSeen plainHw h,
            enabledChanges emptyCode privacyDecl plainHw idleStart 0 h)) k := by
      unfold probOf
      have hA1 : A.ValidF true emptyCode privacyDecl plainHw idleStart :=
        (Gabbro.Core.Goal.ProbFresh.validF_congr_noRandom (fun q => rfl) plainHw.freshRandom
          true emptyCode plainHw idleStart A).1 hA
      have hA'1 : A'.ValidF true emptyCode privacyDecl plainHw idleStart :=
        (Gabbro.Core.Goal.ProbFresh.validF_congr_noRandom (fun q => rfl) plainHw.freshRandom
          true emptyCode plainHw idleStart A').1 hA'Valid
      exact expOf_eq_of_idle A A' hA1 hA'1 _ k [] ReachedG.nil ReachedG.nil
    rw [Gabbro.Core.Goal.ProbFresh.probOfF_eq_probOf_of_noRandom (fun q => rfl),
      Gabbro.Core.Goal.ProbFresh.probOfF_eq_probOf_of_noRandom (fun q => rfl), hprob]
    simp only [Nat.cast_one, div_one, one_mul]
    exact le_rfl
  · intro q p r b hguess
    change (none : Option (Nat × Nat × Nat)) = some (p, r, b) at hguess
    cases hguess

end Gabbro.Core.Ref
