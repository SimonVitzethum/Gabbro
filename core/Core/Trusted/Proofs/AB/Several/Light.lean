module

public import Core.Trusted.Proofs.AB.Several.Goal
public import Core.Trusted.Proofs.Ref.Satisfiable.BaseCore

/-
  Runs of A that touch no memory (`Step.Light`): they have no data race (`light_noRace`), and they keep all guarantees
  where the locks are taken in turn, each context starts once and ends without a lock (`light_guarantees`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

/-- The step takes, frees or awaits a lock, starts or awaits a context, ends its own, or is time. -/
def _root_.Gabbro.Core.Ref.Step.Light : Step → Prop
  | .lockWait .. | .lockAcquire .. | .lockRelease .. | .spawn .. | .spawnFail .. | .join .. | .endCtx .. | .tick ..
  | .touch .. => True
  | _ => False

/-- A light step does what the guarantees ask of it. -/
def LightAt (decl : Decl) (hw : Hw) (s : State) (st : Step) : Prop :=
  st.Light ∧ lockDisciplineAt s st ∧ confinementAt s st ∧ outsideClearAt decl hw s st ∧
    leakFreeAt (fun _ _ => False) s st

variable {decl : Decl} {hw : Hw} {init : State} {run : Run} {code : Code} {dom : Ctx → Domain}

theorem light_none {st : Step} (h : st.Light) : st.capUsed = none ∧ st.capEnded = none ∧
    (∀ l, ¬ (st.ReadsMem l ∨ st.WritesMem l)) := by
  cases st <;> first | exact h.elim | exact ⟨rfl, rfl, fun _ h => h.elim id id⟩

theorem light_noRace (h : ∀ st ∈ run, st.Light) (i j : Nat) : ¬ StepRace init run i j := by
  have L : ∀ {i : Nat} {st : Step}, run[i]? = some st → st.Light := fun h1 => h _ (List.mem_of_getElem? h1)
  intro hr
  rcases hr with ⟨_, _, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨u, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ |
    ⟨_, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, h1, h2, -⟩ | ⟨_, _, _, h1, _, h2, -⟩ |
    ⟨_, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, h2, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ |
    ⟨_, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, _, _, h1, -⟩ |
    ⟨_, _, _, _, _, _, h1, -⟩
  case inr.inl =>
    cases h2 : run[i]? with
    | none => rw [h2] at h1; cases h1
    | some st =>
      rw [h2] at h1
      cases (light_none (L h2)).1.symm.trans h1
  case inr.inr.inr.inr.inl => exact (light_none (L h1)).2.2 _ h2
  case inr.inr.inr.inr.inr.inl => exact (light_none (L h1)).2.2 _ (.inr h2)
  case inr.inr.inr.inr.inr.inr.inr.inr.inl => exact (light_none (L h1)).2.2 _ h2
  all_goals exact L h1

theorem light_cells (h : ∀ st ∈ run, st.Light) : ∀ {s : State}, (∀ b, s.cells b = none) →
    ∀ b, (s.after run).cells b = none := by
  induction run with
  | nil => exact fun h1 => h1
  | cons r rs ih =>
    intro s h1
    refine ih (fun st hst => h st (List.mem_cons_of_mem _ hst)) (s := r.apply s) fun b => ?_
    have h2 := h r List.mem_cons_self
    cases r <;> first | exact h2.elim | exact h1 b

/-- A run of light steps keeps the guarantees. -/
theorem light_guarantees (hb : ∀ d, decl.budget d = none) (hh : ∀ l, decl.holdLimit l = none)
    (hm : ∀ d, decl.memLimit d = none) (hc : ∀ b, init.cells b = none) (h : AllSteps init run (LightAt decl hw)) :
    RunGuarantees decl init run hw := by
  have L : ∀ {i : Nat} {st : Step}, run[i]? = some st → st.Light := fun h1 => (h _ _ h1).1
  have all : ∀ {P : State → Step → Prop}, (∀ s st, LightAt decl hw s st → P s st) → AllSteps init run P :=
    fun hP k st hk => hP _ st (h k st hk)
  have E : ∀ {i : Nat} {o : Step → Option Cap} {c : Cap}, (∀ st : Step, st.Light → o st = none) →
      (run[i]?).bind o ≠ some c := by
    intro i o c ho h1
    cases h2 : run[i]? with
    | none => rw [h2] at h1; cases h1
    | some st =>
      rw [h2] at h1
      cases (ho st (L h2)).symm.trans h1
  have hC : ∀ k b, (init.after (run.take k)).cells b = none := fun k => light_cells (fun st hst => by
    obtain ⟨i, h3⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take hst)
    exact L h3) hc
  have ended : ∀ st : Step, st.Light → st.capEnded = none := fun _ h => (light_none h).2.1
  exact {
    memorySafe := all fun s st h1 => by cases st <;> first | exact h1.1.elim | trivial
    toctouFree := all fun s st h1 => by cases st <;> first | exact h1.1.elim | trivial
    leakFree := fun k st hk => by
      have h1 := h k st hk
      cases st with
      | endCtx c shp => exact ⟨fun cap _ cell h3 => (by rw [hC] at h3; cases h3), h1.2.2.2.2.2⟩
      | _ => first | exact h1.1.elim | trivial
    noDownFlow := all fun s st h1 => by cases st <;> first | exact h1.1.elim | trivial
    cryptoHygienic := ⟨all fun s st h1 => by cases st <;> first | exact h1.1.elim | trivial,
      fun _ _ _ _ _ _ _ _ _ _ h1 => (L h1).elim, fun _ _ _ _ _ _ _ _ _ _ h1 => (L h1).elim,
      fun _ _ _ _ _ _ _ h1 => (L h1).elim⟩
    erasure := all fun s st h1 => by cases st <;> first | exact h1.1.elim | trivial
    confinement := all fun s st h1 => h1.2.2.1
    lockDiscipline := all fun s st h1 => h1.2.1
    askProvenance := all fun s st h1 => by cases st <;> first | exact h1.1.elim | trivial
    constTime := all fun s st h1 => by cases st <;> first | exact h1.1.elim | trivial
    raceFree := ⟨light_noRace fun st hst => by
        obtain ⟨i, h3⟩ := List.mem_iff_getElem?.mp hst
        exact L h3,
      fun _ _ _ _ _ _ _ _ h1 => (E ended h1).elim, fun _ _ _ _ _ _ _ _ h1 => (L h1).elim,
      fun _ _ _ _ _ _ _ _ _ h1 => (L h1).elim, fun _ _ _ _ _ _ _ _ _ h1 => (E ended h1).elim,
      fun _ _ _ _ _ h1 => (E ended h1).elim⟩
    budgetsMet := fun d b h1 => by rw [hb] at h1; cases h1
    required := ⟨all fun s st h1 => by cases st <;> first | exact h1.1.elim | trivial, fun _ _ _ h1 => (L h1).elim⟩
    crashConsistent := all fun s st h1 => by
      cases hw.persistAtomic8 <;> cases st <;> first | exact h1.1.elim | trivial
    crashImages := fun k h1 => (h1.elim L L).elim
    clausesHold := all fun s st h1 => by cases st <;> first | exact h1.1.elim | trivial
    boundsMet := all fun s st h1 => ⟨fun d lim h2 => (by rw [hm] at h2; cases h2),
      fun l lim c r h2 => (by rw [hh] at h2; cases h2), fun c d shp h2 => (by rw [h2] at h1; exact h1.1.elim)⟩
    faithful := fun _ => all fun s st h1 => by cases st <;> first | exact h1.1.elim | trivial
    outsideCleared := all fun s st h1 => h1.2.2.2.1 }

end Gabbro.Core.Axiomatic
