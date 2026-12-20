module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Prob290Text

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The loop texts of NV:290 have no synchronising step at all: context `0` alone has
  started, nothing has ended, and the control stands at the constant or at the jump.
  Every continuation without crash, fault or register fault keeps that invariant, and
  the only acting steps are the silent constant and jump. Hence `ProgressEnabled`
  fails at the start, which the waiting adversary turns into `StepsWithoutEnd`.
-/

/-- The invariant of the loop texts: only context `0` runs, at the constant or the jump. -/
def Inv290r (u : CSys) : Prop :=
  (∀ c, u.ref.started c = true → c = 0) ∧ u.ref.started 0 = true ∧
    (∀ c, u.ref.ended c = false) ∧ ((u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 5)

/-- A step without crash, fault or register fault from an invariant state stays invariant. -/
theorem inv290r_step {M : CodeModel} {t : String} {h : Hw}
    (hcode : ∀ pc, (M.code t).instr pc =
      if pc = 4 then some (.const 0 7)
      else if pc = 5 then some (.jump 4) else none)
    (hout : ∀ c, (M.decl t).outside c = false)
    (hcrashes : h.crashes = false)
    (hna : h.noUndeclaredAccess = true) (hnr : h.noRestore = true)
    {u u' : CSys} {e : Option CEv}
    (heCrash : e ≠ some (.env .crash))
    (heFault : ∀ l v, e ≠ some (.env (.fault l v)))
    (heGlitch : ∀ c pc r v cap, e ≠ some (.glitch c pc r v cap))
    (hu : Inv290r u)
    (hstep : CStep (M.code t) (M.decl t) h u e u') : Inv290r u' := by
  obtain ⟨hstartedAll, hstarted0, hended, hpc⟩ := hu
  cases hstep with
  | act _ _ hstarted _ hinstr hexec =>
    rename_i c _ _ _ _ _ _
    have hc : c = 0 := hstartedAll c hstarted
    subst hc
    rcases hpc with hpc | hpc
    · rw [hpc, hcode] at hinstr
      simp only [↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec with
      | const rr v =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro c hc
          exact hstartedAll c (by
            simpa only [applyOpt, Step.apply, State.charge] using hc)
        · simpa only [applyOpt, Step.apply, State.charge] using hstarted0
        · intro c
          simpa only [applyOpt, Step.apply, State.charge] using hended c
        · refine Or.inr ?_
          simp only [upd, ↓reduceIte, Ctl.next, Ctl.set, Ctl.atJoin, hpc]
    · rw [hpc, hcode] at hinstr
      simp only [show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec with
      | jump tt =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro c hc
          exact hstartedAll c (by
            simpa only [applyOpt, Step.apply, State.charge] using hc)
        · simpa only [applyOpt, Step.apply, State.charge] using hstarted0
        · intro c
          simpa only [applyOpt, Step.apply, State.charge] using hended c
        · refine Or.inl ?_
          simp only [upd, ↓reduceIte, Ctl.atJoin]
  | env houtstep =>
    rename_i r
    have hrCrash : r ≠ .crash := fun hh => heCrash (by rw [hh])
    have hrFault : ∀ l v, r ≠ .fault l v := fun l v hh => heFault l v (by rw [hh])
    have hctlEq : afterOutside (M.code t) r u.ctl = u.ctl := by
      cases r <;> simp only [afterOutside] <;> exact absurd rfl hrCrash
    have hstepEq : ∀ r' : Step, r' ≠ .crash → (∀ l v, r' ≠ .fault l v) →
        OutsideStep (M.decl t) h h.confined h.faults h.crashes u.ref r' →
        (∀ c, (r'.apply u.ref).started c = u.ref.started c) ∧
          (∀ c, (r'.apply u.ref).ended c = u.ref.ended c) := by
      intro r' hr'c hr'f hout'
      cases r' <;> simp only [OutsideStep, hout, Bool.false_eq_true, hcrashes] at hout' <;>
        first
          | exact ⟨fun c => rfl, fun c => rfl⟩
          | exact absurd rfl hr'c
          | exact absurd rfl (hr'f _ _)
          | exact False.elim hout'
          | cases hout'.1
    obtain ⟨hstE, hendE⟩ := hstepEq r hrCrash hrFault houtstep
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      rw [hstE] at hc
      exact hstartedAll c hc
    · rw [hstE]
      exact hstarted0
    · intro c
      rw [hendE]
      exact hended c
    · rw [hctlEq]
      exact hpc
  | spec _ _ _ _ _ _ _ =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      exact hstartedAll c hc
    · exact hstarted0
    · intro c
      exact hended c
    · exact hpc
  | noise _ =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      exact hstartedAll c hc
    · exact hstarted0
    · intro c
      exact hended c
    · exact hpc
  | glitch _ _ _ _ _ =>
    rename_i c r v cap _ _ _ _ _
    exact absurd rfl (heGlitch c (u.ctl c).pc r v cap)
  | undSet _ hno _ _ _ _ _ _ =>
    rw [hna] at hno
    cases hno
  | restore hno =>
    rw [hnr] at hno
    cases hno

/-- An invariant-reaching derivation stays invariant under the label exclusions. -/
theorem inv290r_reaches {M : CodeModel} {t : String} {h : Hw}
    (hcode : ∀ pc, (M.code t).instr pc =
      if pc = 4 then some (.const 0 7)
      else if pc = 5 then some (.jump 4) else none)
    (hout : ∀ c, (M.decl t).outside c = false)
    (hcrashes : h.crashes = false)
    (hna : h.noUndeclaredAccess = true) (hnr : h.noRestore = true)
    {u0 : CSys} {es : List (Option CEv)} {u' : CSys}
    (hr : ReachesBy (CStep (M.code t) (M.decl t) h) u0 es u')
    (hlabs : ∀ e ∈ es, e ≠ some (.env .crash) ∧ (∀ l v, e ≠ some (.env (.fault l v))) ∧
      ∀ c pc r v cap, e ≠ some (.glitch c pc r v cap))
    (hu : Inv290r u0) : Inv290r u' := by
  induction hr with
  | refl s => exact hu
  | cons e hstep _ ih =>
    have hhead := hlabs e List.mem_cons_self
    exact ih (fun e' he' => hlabs e' (List.mem_cons_of_mem _ he'))
      (inv290r_step hcode hout hcrashes hna hnr hhead.1 hhead.2.1 hhead.2.2 hu hstep)

/-- The constant and jump executions take no reference step. -/
theorem exec_r290_none {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat}
    {tl : List (Ctx × Nat)} {i : Instr} {step : Option Step} {l' : Ctl}
    (hi : i = .const 0 7 ∨ i = .jump 4) (hexec : Exec hw s c l d tl i step l') :
    step = none := by
  rcases hi with rfl | rfl <;> cases hexec <;> rfl

/-- No acting step with a synchronising step from an invariant state exists. -/
theorem inv290r_no_sync {M : CodeModel} {t : String} {h : Hw}
    (hcode : ∀ pc, (M.code t).instr pc =
      if pc = 4 then some (.const 0 7)
      else if pc = 5 then some (.jump 4) else none)
    {u : CSys} (hu : Inv290r u) {c : Ctx} {st : Step} {v : Bool} {d cell w : Nat} {rd : Bool} {u' : CSys}
    (hstep : CStep (M.code t) (M.decl t) h u (some (.act c (some st) v d cell w rd)) u') :
    False := by
  obtain ⟨hstartedAll, -, -, hpc⟩ := hu
  cases hstep with
  | act _ _ hstarted _ hinstr hexec =>
    have hc : c = 0 := hstartedAll c hstarted
    subst hc
    rcases hpc with hpc | hpc
    · rw [hpc, hcode] at hinstr
      simp only [↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      have hnone := exec_r290_none (Or.inl rfl) hexec
      cases hnone
    · rw [hpc, hcode] at hinstr
      simp only [show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      have hnone := exec_r290_none (Or.inr rfl) hexec
      cases hnone

/-- The start of a loop text satisfies the invariant. -/
theorem inv290r_init {M : CodeModel} {t : String}
    (hentry : (M.code t).entry 0 = 4) : Inv290r (M.init t) := by
  refine ⟨?_, rfl, fun c => rfl, Or.inl ?_⟩
  · intro c hc
    have h2 : decide (c = 0) = true := hc
    simp only [decide_eq_true_eq] at h2
    exact h2
  · show (Ctl.init (M.code t) 0).pc = 4
    simp only [Ctl.init, hentry]

/-- The loop texts cannot progress at context `0`. -/
theorem notProgressEnabled_r290 {M : CodeModel} {t : String} {h : Hw}
    (hcode : ∀ pc, (M.code t).instr pc =
      if pc = 4 then some (.const 0 7)
      else if pc = 5 then some (.jump 4) else none)
    (hout : ∀ c, (M.decl t).outside c = false)
    (hcrashes : h.crashes = false)
    (hna : h.noUndeclaredAccess = true) (hnr : h.noRestore = true)
    (hentry : (M.code t).entry 0 = 4) :
    ¬ ProgressEnabled (M.code t) (M.decl t) h (M.init t) 0 := by
  rintro ⟨es, u', st, v, d, cell, w, rd, t', hreach, hlabels, hsyncStep, -, -⟩
  have hu' := inv290r_reaches hcode hout hcrashes hna hnr hreach
    (fun e he => hlabels e he) (inv290r_init hentry)
  exact inv290r_no_sync hcode hu' hsyncStep

end Gabbro.Core.Goal.M1.RefNamed
