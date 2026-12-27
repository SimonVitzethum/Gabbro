module

public import Core.Trusted.Proofs.Ref.Satisfiable.All
public import Core.Trusted.Proofs.Code.ProbRefutable

/-
  The core legs of A, one by one, and what it means that one of them is independent of the others: some run
  breaks it and keeps every other. With tools for such runs: a step that breaks a leg breaks it for the run,
  two neighbouring steps of different contexts without a synchronisation are unordered, and a run whose
  accesses are all atomic and which ends no cell, wraps, erases, ends no context and changes no domain is
  race-free.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The hardware of the independence witnesses: `plainHw` with one-word pages, so the page-alignment
    conjunct of outside clearance (`grant`/`share` steps) is trivial in every witness run. -/
def unitPageHw : Hw := { plainHw with pageWords := 1 }

/-- The core legs of A: the guarantees of a run, declared releases, protocols and reach. The explicit forms
    in `RunGuaranteesExtra` follow from them (`Independent.Extra`). -/
def aCoreList (decl : Decl) (hw : Hw) (init : State) (run : Run) : List Prop :=
  [MemorySafe init run, ToctouFree init run, LeakFree init run, NoDownFlow decl.channelLevel init run, CryptoHygienic init run,
   Erasure decl.outside init run, Confinement init run, LockDiscipline init run, AskProvenance init run,
   ConstTime decl.constDuration init run, RaceFree init run,
   BudgetsMet decl.budget init run, Required init run, CrashConsistent decl init run true, CrashImages decl init run true,
   ClausesHold init run, BoundsMet decl init run, Faithful init run, OutsideCleared decl hw init run,
   ReleasesDeclared decl init run, Gabbro.Core.Axiomatic.ProtocolsKept decl.protocol run, ReachKept decl init run]

/-- The core leg `j` of A is independent of the others, as predicates on step lists: a list of steps from the
    start breaks it and keeps every other core leg. Whether a run of A of some program can break it is a
    question about the machine (`Goal.aBuiltIn`). -/
def IndependentLeg (j : Nat) : Prop :=
  ∃ decl hw dom run, ¬ (aCoreList decl hw (State.empty dom) run).getD j True ∧
    ∀ i, i < 22 → i ≠ j → (aCoreList decl hw (State.empty dom) run).getD i True

theorem not_allSteps {P : State → Step → Prop} {init : State} {run : Run} {k : Nat} {st : Step}
    (hk : run[k]? = some st) (h : ¬ P (init.after (run.take k)) st) : ¬ AllSteps init run P :=
  fun ha => h (ha k st hk)

/-- Without memory and hold limits every run meets its bounds. -/
theorem boundsMet_of_none {decl : Decl} {init : State} {run : Run} (hm : ∀ d, decl.memLimit d = none)
    (hh : ∀ l, decl.holdLimit l = none) : BoundsMet decl init run := by
  intro k st _
  refine ⟨fun d lim hd => ?_, fun l lim c rank hl _ => ?_, fun c d shp _ l lim rank hl => ?_⟩
  · rw [hm d] at hd
    cases hd
  · rw [hh l] at hl
    cases hl
  · rw [hh l] at hl
    cases hl

/-- Two neighbouring steps of different contexts that do not synchronise are unordered. -/
theorem not_stepHb_next {run : Run} {i : Nat} {a b : Step} (ha : run[i]? = some a) (hb : run[i + 1]? = some b)
    (hc : a.ctx ≠ b.ctx) (hs : ¬ stepSync run i (i + 1)) : ¬ StepHb run i (i + 1) := by
  intro h
  match h with
  | .po _ h1 h2 h3 _ _ =>
    have e1 := ha.symm.trans h1
    have e2 := hb.symm.trans h2
    cases e1
    cases e2
    exact hc h3
  | .sync h => exact hs h
  | .trans h1 h2 =>
    have := stepHb_lt h1
    have := stepHb_lt h2
    omega

/-- An access that does not release synchronises with no later step but a crash, a forced exit or a revoke of its
    handle. -/
theorem not_stepSync_access {run : Run} {i j : Nat} {c1 : Ctx} {v1 : Cap} {e1 : Event} {a1 : Option Msg} {d1 : Nat}
    (hi : run[i]? = some (Step.access c1 v1 e1 a1 d1)) (hrel : e1.order.releases = false)
    (hjc : run[j]? ≠ some Step.crash ∧ run[j]? ≠ some Step.crashWarm)
    (hjp : ∀ c c' shp, run[j]? ≠ some (Step.preempt c c' shp))
    (hjr : ∀ c h shp, run[j]? ≠ some (Step.revoke c h shp)) : ¬ stepSync run i j := by
  rintro ⟨_, h⟩
  rcases h with ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, _, _, h1, _⟩ |
    ⟨_, _, _, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h1, _, _, hr, _, _, _, _, _⟩ |
    ⟨c, c', _s, shp, hjp', _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, c₂, h₂, shp, _, h2, _, _, _⟩ |
    ⟨_, _, _, _, _, _, h1, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, h1, _, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, h1, _, _, _, _, _, _⟩ | ⟨_, _, _, _, h1, _, _, _, _, _⟩ | ⟨_, _, _, _, h1, _, _⟩ |
    ⟨_, _, _, _, _, h1, _, _⟩ | ⟨_, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, h1, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _, h2, _⟩
  · rw [hi] at h1; cases h1
  · rw [hi] at h1; cases h1
  · rw [hi] at h1; cases h1
  · rcases h2 with h2 | h2 <;> first | exact hjc.1 h2 | exact hjc.2 h2
  · rcases h1 with h1 | h1 <;> rw [hi] at h1 <;> cases h1
  · rw [hi] at h1; cases h1
  · rw [hi] at h1; cases h1
  · rw [hi] at h1; cases h1
  · rw [hi] at h1; cases h1; exact Bool.false_ne_true (hrel ▸ hr)
  · exact hjp c c' shp hjp'
  · rw [hi] at h1; cases h1
  · exact hjr c₂ h₂ shp h2
  · rw [hi] at h1; cases h1
  · exact hjr _ _ _ (by assumption)
  · exact hjr _ _ _ (by assumption)
  · rw [hi] at h1; cases h1
  · rw [hi] at h1; cases h1
  · rw [hi] at h1; cases h1
  · rw [hi] at h1; cases h1
  · rw [hi] at h1; cases h1
  · rcases h2 with ⟨rfl, h2⟩ | ⟨_, h2⟩
    · rw [hi] at h1
      cases h1
      rw [h2] at hrel
      cases hrel
    · rw [hi] at h2
      cases h2

/-- The step cannot race: an atomic access of a whole word, or a step that uses no cell in a way a race could reach. -/
def Step.raceSafe : Step → Bool
  | .access _ _ ev _ _ => ev.order.atomic && decide (ev.part = {})
  | .free .. => false
  | .quarantine .. => false
  | .revoke .. => false
  | .wrap .. => false
  | .erase .. => false
  | .endCtx .. => false
  | .switchDomain .. => false
  | .ctEq .. => false
  | .crypto _ _ (some _) .. => false
  | .drainDev .. => false
  | .drainDevTo .. => false
  | .preempt .. => false
  | _ => true

theorem touch_unsafe {r : Step} {l : Loc} (h : r.ReadsMem l ∨ r.WritesMem l) : r.raceSafe = false := by
  cases r with
  | crypto c k n p al d =>
    cases n with
    | none => rcases h with h | h <;> cases h
    | some n => rfl
  | ctEq => rfl
  | wrap => rfl
  | _ => rcases h with h | h <;> cases h

theorem safe_of_get {run : Run} (h : run.all Step.raceSafe = true) {k : Nat} {st : Step} (hk : run[k]? = some st) :
    st.raceSafe = true :=
  List.all_eq_true.mp h _ (List.mem_of_getElem? hk)

/-- A run of atomic accesses of whole words that ends no cell, wraps nothing, erases nothing, ends or forces out no
    context and
    changes no domain is race-free, however its contexts interleave. -/
theorem raceFree_of_atomic {init : State} {run : Run} (h : run.all Step.raceSafe = true) : RaceFree init run := by
  refine ⟨fun i j hr => ?_, fun i _ c _ _ _ hi _ _ _ _ => ?_, fun i c _ _ _ _ _ hi _ _ _ => ?_,
    fun _ z _ _ _ _ _ _ _ _ _ _ _ hz _ _ _ _ => ?_, fun i _ c _ _ _ _ hi _ _ _ _ => ?_,
    fun i f via cz e hi hf hfi _ => ?_⟩
  · rcases hr with ⟨_, _, e1, _, _, _, _, e2, _, _, hi, hj, _, ha, _, _⟩ | ⟨_, e, _, he, _⟩ |
      ⟨_, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, _, _, hj, _⟩ | ⟨ri, _, _, _, _, _, _, hri, ht, _⟩ |
      ⟨ri, _, _, hri, _, hw, _⟩ | ⟨_, _, _, _, _, _, hi7, _⟩ | ⟨_, _, _, _, _, _, _, hi8, _⟩ |
      ⟨ri9, _, _, _, hri9, ht9, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hi, hj, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hi, hj, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hi, hj, _, _, _, _⟩ | ⟨_, _, _, _, _, _, hi, hj, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, hi, _⟩
    · obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp (safe_of_get h hi)
      obtain ⟨h2, h4⟩ := Bool.and_eq_true_iff.mp (safe_of_get h hj)
      rcases ha with ha | ha | ha
      · rw [ha] at h1
        cases h1
      · rw [ha] at h2
        cases h2
      · exact ha.1 ((decide_eq_true_iff.mp h3).trans (decide_eq_true_iff.mp h4).symm)
    · rcases some_of_bind_some he with ⟨b, hb⟩
      rw [hb] at he
      have hs := safe_of_get h hb
      cases b <;> first | (cases he; done) | (cases hs; done)
    · have hs := safe_of_get h hi
      cases hs
    · have hs := safe_of_get h hj
      cases hs
    · have hs := safe_of_get h hri
      rw [touch_unsafe ht] at hs
      cases hs
    · have hs := safe_of_get h hri
      rw [touch_unsafe (Or.inr hw)] at hs
      cases hs
    · have hs := safe_of_get h hi7
      cases hs
    · have hs := safe_of_get h hi8
      cases hs
    · have hs := safe_of_get h hri9
      rw [touch_unsafe ht9] at hs
      cases hs
    · have hs := safe_of_get h hj
      cases hs
    · have hs := safe_of_get h hi
      cases hs
    · have hs := safe_of_get h hj
      cases hs
    · have hs := safe_of_get h hj
      cases hs
    · have hs := safe_of_get h hj
      cases hs
    · have hs := safe_of_get h hi
      cases hs
    · have hs := safe_of_get h hi
      cases hs
    · have hs := safe_of_get h hi
      cases hs
  · have hs := safe_of_get h hi
    cases hs
  · have hs := safe_of_get h hi
    cases hs
  · have hs := safe_of_get h hz
    cases hs
  · have hs := safe_of_get h hi
    cases hs
  · have hs := safe_of_get h hf
    cases hs

end Gabbro.Core.Ref
