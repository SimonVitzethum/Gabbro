module

public import Core.Sicherheit.Base.Impl.Satisfiable
public import Core.Sicherheit.Base.Impl.System.Group.CommonRef
public import Core.Sicherheit.Base.External
public import Core.Sicherheit.Ref.Properties2

/-
  The durability construct has one reference step per meaningful case: a persist makes the current
  contents of a handle durable (`Ref.Step.persist`), and a crash restores the durable image
  (`Ref.Step.crash`). The crash premise is exactly `Ref.crashConsistentAt`. The remaining durability
  forms share the persist step. The error side is the no-live-authority error, which `Ref` has no step
  for.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Group

open Gabbro.Core.Ref

/-- One durability request: the acting context, the handle made durable and the durability form. -/
structure PersistReq where
  c : Ref.Ctx
  via : Ref.Cap
  step : BDurabilityStep

/-- The reference step of a durability request. -/
def persistStep (p : PersistReq) : Ref.Step :=
  match p.step with
  | .crash => .crash
  | _ => .persist p.c p.via

/-- A persist needs a live context and a usable handle; a crash needs memory to equal its durable
    image, which is the reference crash-consistency premise. -/
def persistOk (s : BaseSystem) (p : PersistReq) : Prop :=
  match p.step with
  | .crash => ∀ l, s.toRef.word l = s.toRef.durable l
  | _ => s.contexts p.c ≠ none ∧ Ref.Usable s.toRef p.c p.via

/-- The durability rule: a real `persist`/`crash` step or the no-live-authority error. -/
def persistRule : GroupRule := fun s e t =>
  ∃ p : PersistReq, ruleFrom (fun u => persistOk u p) (some (persistStep p))
    (fun u => applyStep u (persistStep p)) ErrorKind.accessWithoutHandle s e t

/-- Set only the `persist` field. -/
def persistRules (r : GroupRules) : GroupRules := { r with persist := persistRule }

/-- A successful durability step projects onto its `Ref` application, satisfies the crash-consistency
    guarantee when the form is a crash, and satisfies the common trace guarantees; an error changes
    nothing. -/
def PersistAussage : Prop :=
  ∀ s e t, persistRule s e t →
    (∃ p : PersistReq, persistOk s p ∧
      e = some (.ref (persistStep p)) ∧
      t.toRef = Ref.Step.apply s.toRef (persistStep p) ∧
      (p.step = .crash → Ref.crashConsistentAt s.toRef (persistStep p)) ∧
      RefGuarantees s.toRef (persistStep p)) ∨
    (∃ k : ErrorKind, e = some (.error k) ∧ t = s)

theorem persist : PersistAussage := by
  intro s e t hr
  rcases hr with ⟨⟨c, via, step⟩, hp | hp⟩
  · rcases hp with ⟨hok, he, ht⟩
    left
    refine ⟨⟨c, via, step⟩, hok, ?_, ?_, ?_, ?_⟩
    · simpa only [Option.map_some] using he
    · rw [ht]
      exact applyStep_toRef s (persistStep ⟨c, via, step⟩)
    · intro hc
      change step = .crash at hc
      subst step
      simp only [persistStep, Ref.crashConsistentAt]
      exact hok
    · cases step <;> simp only [persistStep, RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt,
        Ref.leakFreeAt, Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt,
        and_self, and_true]
      all_goals exact hok.2
  · rcases hp with ⟨_, he, ht⟩
    exact Or.inr ⟨ErrorKind.accessWithoutHandle, he, ht⟩

/-- The premises of a durability step are jointly satisfiable, both for a persist and for a crash. -/
theorem persist_erfuellbar :
    (∃ (s : BaseSystem) (p : PersistReq), p.step ≠ .crash ∧ persistOk s p) ∧
    (∃ (s : BaseSystem) (p : PersistReq), p.step = .crash ∧ persistOk s p) := by
  let cell : Ref.Cell :=
    { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live }
  let s : BaseSystem :=
    { contexts := fun c => if c = 0 then some c0 else none
      domain := fun c => c
      status := fun _ => .running
      shared := { (Shared.empty (fun c => c)) with
        cells := fun b => if b = 10 then some cell else none
        held := fun c => if c = 0 then [({ loc := 10, gen := 0, write := true } : Ref.Cap)] else [] } }
  let cap : Ref.Cap := { loc := 10, gen := 0, write := true }
  constructor
  · refine ⟨s, ⟨0, cap, .durable⟩, by decide, ?_⟩
    refine ⟨?_, ?_⟩
    · change (if (0 : Nat) = 0 then some c0 else none) ≠ none
      rw [if_pos rfl]
      exact Option.some_ne_none c0
    · refine ⟨?_, ?_⟩
      · simp only [s, BaseSystem.toRef, if_pos, cap, List.mem_singleton]
      · refine ⟨cell, ?_, ?_, ?_⟩
        · simp only [s, BaseSystem.toRef, cap, if_pos]
        · simp only [cell]
        · simp only [cap, cell]
  · refine ⟨s, ⟨0, cap, .crash⟩, rfl, ?_⟩
    intro l
    simp only [s, BaseSystem.toRef, Shared.empty]

end Gabbro.Core.Base.Impl.Group
