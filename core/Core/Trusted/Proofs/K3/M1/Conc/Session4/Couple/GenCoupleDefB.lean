module

public import Core.Trusted.Proofs.K3.M1.Conc.Session4.GenTransientDetB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.Session2
open Gabbro.Core.Goal.M1.Session
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB3

/-!
  Coupling of thread derivations over B for the generalised session body
  (assignment K3-W5 r6, the `F1/FamB3` pattern of `thread_couple`): two
  derivations from phase-related strengthened-invariant controls, whose
  event lists agree below `N`, advance together to the first event at or
  after `N`, staying phase-related throughout. The slack is the three silent
  steps (take, payload read, jump), which have no event: a derivation may
  take one before or after an answer while the other takes it after, so the
  phases in `SessGenBRel` may differ by a silent step. `SessGenCoupleFrom`
  packages the statement so the tick, touch, transient, answer and crash
  cases are separate lemmas; `couple_lift_sessGen`/`couple_stop_sessGen`
  lift a coupled remainder past a consumed head or stop at the bound.
-/

/-- The coupling statement from a fixed first control and event list: for
    every second derivation from a phase-related control agreeing below `N`,
    the two derivations advance together to the bound. -/
def SessGenCoupleFrom (z z' : Execution) (C : Code) (hw : Hw) (outFirst : Bool)
    (N : Nat) (t : TCtl) (evs : List (Nat × Ev)) : Prop :=
  ∀ {t2 : TCtl} {evs' : List (Nat × Ev)}, Thread z' C hw 0 t2 evs' →
    SessGenBInvD outFirst hw t → SessGenBInvD outFirst hw t2 → SessGenBRel t t2 →
    evs.Pairwise (fun p q => p.1 < q.1) → evs'.Pairwise (fun p q => p.1 < q.1) →
    (∀ p ∈ evs, p.1 < N → p ∈ evs') → (∀ p ∈ evs', p.1 < N → p ∈ evs) →
    ∃ th th2 eh eh', Thread z C hw 0 th eh ∧ Thread z' C hw 0 th2 eh' ∧
      SessGenBInvD outFirst hw th ∧ SessGenBInvD outFirst hw th2 ∧ SessGenBRel th th2 ∧
      (∀ p ∈ eh, N ≤ p.1) ∧ (∀ p ∈ eh', N ≤ p.1) ∧
      (∀ p ∈ evs, N ≤ p.1 → p ∈ eh) ∧ (∀ p ∈ evs', N ≤ p.1 → p ∈ eh') ∧
      List.Sublist eh evs ∧ List.Sublist eh' evs'

/-- Lifting a coupled remainder below `N` to the lists with their consumed
    heads. -/
theorem couple_lift_sessGen {C : Code} {outFirst : Bool} {hw : Hw}
    {z z' : Execution} {N i : Nat} {e : Ev} {evs evs2 : List (Nat × Ev)}
    (hiN : i < N) {th th2 : TCtl} {eh eh' : List (Nat × Ev)}
    (hth1 : Thread z C hw 0 th eh) (hth2 : Thread z' C hw 0 th2 eh')
    (hB1 : SessGenBInvD outFirst hw th) (hB2 : SessGenBInvD outFirst hw th2)
    (hrel' : SessGenBRel th th2)
    (hb1 : ∀ p ∈ eh, N ≤ p.1) (hb2 : ∀ p ∈ eh', N ≤ p.1)
    (hm1 : ∀ p ∈ evs, N ≤ p.1 → p ∈ eh) (hm2 : ∀ p ∈ evs2, N ≤ p.1 → p ∈ eh')
    (hsub1 : List.Sublist eh evs) (hsub2 : List.Sublist eh' evs2) :
    ∃ th th2 eh eh', Thread z C hw 0 th eh ∧ Thread z' C hw 0 th2 eh' ∧
      SessGenBInvD outFirst hw th ∧ SessGenBInvD outFirst hw th2 ∧ SessGenBRel th th2 ∧
      (∀ p ∈ eh, N ≤ p.1) ∧ (∀ p ∈ eh', N ≤ p.1) ∧
      (∀ p ∈ (i, e) :: evs, N ≤ p.1 → p ∈ eh) ∧
      (∀ p ∈ (i, e) :: evs2, N ≤ p.1 → p ∈ eh') ∧ List.Sublist eh ((i, e) :: evs) ∧
      List.Sublist eh' ((i, e) :: evs2) := by
  refine ⟨th, th2, eh, eh', hth1, hth2, hB1, hB2, hrel', hb1, hb2, ?_, ?_,
    List.Sublist.cons _ hsub1, List.Sublist.cons _ hsub2⟩
  · intro p hp hge
    exact hm1 p (mem_tail_of_cons_ge hp hge hiN) hge
  · intro p hp hge
    exact hm2 p (mem_tail_of_cons_ge hp hge hiN) hge

/-- At or after the bound, coupled derivations stop where they are. -/
theorem couple_stop_sessGen {C : Code} {outFirst : Bool} {hw : Hw}
    {z z' : Execution} {N i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    (hi : ¬ i < N) {t t2 : TCtl} {evs' : List (Nat × Ev)}
    (hth : Thread z C hw 0 t ((i, e) :: evs))
    (h2 : Thread z' C hw 0 t2 evs') (ht : SessGenBInvD outFirst hw t)
    (ht2 : SessGenBInvD outFirst hw t2)
    (hrel : SessGenBRel t t2) (hpair1 : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1))
    (hmem2 : ∀ p ∈ evs', p.1 < N → p ∈ (i, e) :: evs) :
    ∃ th th2 eh eh', Thread z C hw 0 th eh ∧ Thread z' C hw 0 th2 eh' ∧
      SessGenBInvD outFirst hw th ∧ SessGenBInvD outFirst hw th2 ∧ SessGenBRel th th2 ∧
      (∀ p ∈ eh, N ≤ p.1) ∧ (∀ p ∈ eh', N ≤ p.1) ∧
      (∀ p ∈ (i, e) :: evs, N ≤ p.1 → p ∈ eh) ∧
      (∀ p ∈ evs', N ≤ p.1 → p ∈ eh') ∧ List.Sublist eh ((i, e) :: evs) ∧
      List.Sublist eh' evs' := by
  have hb1 : ∀ p ∈ (i, e) :: evs, N ≤ p.1 := mem_ge_cons (by omega) hpair1
  refine ⟨t, t2, (i, e) :: evs, evs', hth, h2, ht, ht2, hrel, hb1,
    mem_ge_trans hb1 hmem2, ?_, ?_, List.Sublist.refl _, List.Sublist.refl _⟩
  · intro p hp _
    exact hp
  · intro p hp _
    exact hp

/-- The phase pair of an unticked owed instruction and its ticked successor:
    the head instruction's phases `10`/`11`, the take's `12`/`13`, the payload
    read's `14`/`15`, the loop send's `16`/`17`, the jump's `18`/`19`. -/
theorem sessGenPhase_tick_pair {outFirst : Bool} {hw : Hw} {t : TCtl} {p : Pending}
    (ht : SessGenBInvD outFirst hw t) (h0 : t.owed = some p) (htk : p.ticked = false) :
    (sessGenPhase t = 10 ∧ sessGenPhase { t with owed := some { p with ticked := true } } = 11) ∨
    (sessGenPhase t = 12 ∧ sessGenPhase { t with owed := some { p with ticked := true } } = 13) ∨
    (sessGenPhase t = 14 ∧ sessGenPhase { t with owed := some { p with ticked := true } } = 15) ∨
    (sessGenPhase t = 16 ∧ sessGenPhase { t with owed := some { p with ticked := true } } = 17) ∨
    (sessGenPhase t = 18 ∧ sessGenPhase { t with owed := some { p with ticked := true } } = 19) := by
  rcases sessGenBInvD_phase ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨-, -, hn⟩ := h
    rw [h0] at hn
    cases hn
  · obtain ⟨-, -, hn⟩ := h
    rw [h0] at hn
    cases hn
  · obtain ⟨-, -, hn⟩ := h
    rw [h0] at hn
    cases hn
  · obtain ⟨-, -, hn⟩ := h
    rw [h0] at hn
    cases hn
  · obtain ⟨-, -, hn⟩ := h
    rw [h0] at hn
    cases hn
  · obtain ⟨p0, h0b, hins, -, hpc, hph⟩ := h
    have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    subst hpp
    by_cases ho : outFirst = true
    · subst ho
      simp only [↓reduceIte] at hins
      exact Or.inl ⟨hph, by simp only [sessGenPhase, hins, hpc]⟩
    · have hf : outFirst = false := by simp only [Bool.not_eq_true] at ho; exact ho
      subst hf
      have hins' : p0.ins = .ask 0 := hins
      exact Or.inl ⟨hph, by simp only [sessGenPhase, hins', hpc]⟩
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨p0, h0b, hins, -, hpc, hph⟩ := h
    have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    subst hpp
    exact Or.inr (Or.inl ⟨hph, by simp only [sessGenPhase, hins, hpc]⟩)
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨p0, h0b, hins, -, hpc, hph⟩ := h
    have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    subst hpp
    exact Or.inr (Or.inr (Or.inl ⟨hph, by simp only [sessGenPhase, hins, hpc]⟩))
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨p0, h0b, hins, -, hpc, hph⟩ := h
    have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    subst hpp
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hph, by simp only [sessGenPhase, hins, hpc]⟩)))
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨p0, h0b, hins, -, hpc, hph⟩ := h
    have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    subst hpp
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hph, by simp only [sessGenPhase, hins, hpc]⟩)))
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'

/-- The phase pair of a ticked owed instruction and its touch successor: the
    ticked phases `11`, `13`, `15`, `17`, `19` become the owing-nothing
    phases `2`, `3`, `4`, `5`, `2` at the post-instruction address. -/
theorem sessGenPhase_touch_pair {outFirst : Bool} {hw : Hw} {t : TCtl} {p : Pending}
    (ht : SessGenBInvD outFirst hw t) (h0 : t.owed = some p) (htk : p.ticked = true) :
    (sessGenPhase t = 11 ∧ sessGenPhase { t with owed := none } = 2 ∧ t.pc = 2) ∨
    (sessGenPhase t = 13 ∧ sessGenPhase { t with owed := none } = 3 ∧ t.pc = 3) ∨
    (sessGenPhase t = 15 ∧ sessGenPhase { t with owed := none } = 4 ∧ t.pc = 4) ∨
    (sessGenPhase t = 17 ∧ sessGenPhase { t with owed := none } = 5 ∧ t.pc = 5) ∨
    (sessGenPhase t = 19 ∧ sessGenPhase { t with owed := none } = 2 ∧ t.pc = 2) := by
  rcases sessGenBInvD_phase ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨-, -, hn⟩ := h
    rw [h0] at hn
    cases hn
  · obtain ⟨-, -, hn⟩ := h
    rw [h0] at hn
    cases hn
  · obtain ⟨-, -, hn⟩ := h
    rw [h0] at hn
    cases hn
  · obtain ⟨-, -, hn⟩ := h
    rw [h0] at hn
    cases hn
  · obtain ⟨-, -, hn⟩ := h
    rw [h0] at hn
    cases hn
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨-, -, -, -, hpc, hph⟩ := h
    exact Or.inl ⟨hph, by simp only [sessGenPhase, hpc], hpc⟩
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨-, -, -, -, hpc, hph⟩ := h
    exact Or.inr (Or.inl ⟨hph, by simp only [sessGenPhase, hpc], hpc⟩)
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨-, -, -, -, hpc, hph⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨hph, by simp only [sessGenPhase, hpc], hpc⟩))
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨-, -, -, -, hpc, hph⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hph, by simp only [sessGenPhase, hpc], hpc⟩)))
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨-, -, -, -, hpc, hph⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hph, by simp only [sessGenPhase, hpc], hpc⟩)))

end Gabbro.Core.Goal.M1.Session4
