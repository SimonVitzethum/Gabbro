module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Ends.EndsHist

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Iterating the target adversary at `p_ends` along the two paths: the
  long-path predicate is preserved with one acting step per iteration, and
  the short-path predicate ends within its distance to the stop; both
  predicates hold after the drawn receive.
-/

/-- Iterating the target adversary on the long path at `p_ends`. -/
theorem ends_iterHist1 {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) :
    ∀ n {h : List Choice}, EndsHist1 (M.init p_ends) h →
      EndsHist1 (M.init p_ends) (iterHist (endsAdv hw (M.init p_ends)) h n) ∧
        actsCount 0 (iterHist (endsAdv hw (M.init p_ends)) h n) = actsCount 0 h + n := by
  intro n
  induction n with
  | zero =>
    intro h hP
    exact ⟨hP, by show actsCount 0 h = actsCount 0 h + 0; simp only [add_zero]⟩
  | succ n ih =>
    intro h hP
    have hstep := endsHist1_step hE hf hc hP
    have hih := ih hstep.2.1
    refine ⟨?_, ?_⟩
    · show EndsHist1 (M.init p_ends)
        (iterHist (endsAdv hw (M.init p_ends)) (h ++ [endsAdv hw (M.init p_ends) h]) n)
      exact hih.1
    · show actsCount 0
        (iterHist (endsAdv hw (M.init p_ends)) (h ++ [endsAdv hw (M.init p_ends) h]) n) =
        actsCount 0 h + (n + 1)
      rw [hih.2, hstep.2.2]
      omega

/-- Iterating the target adversary on the short path at `p_ends`: after as
    many steps as the distance to the stop, the context has ended with an
    ending choice in the history. -/
theorem ends_iterHist0 {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) :
    ∀ n {h : List Choice}, EndsHist0 (M.init p_ends) h →
      EndsHist0 (M.init p_ends) (iterHist (endsAdv hw (M.init p_ends)) h n) ∧
        ((lastState (M.init p_ends) h).ref.ended 0 = true →
          ∃ ch ∈ iterHist (endsAdv hw (M.init p_ends)) h n, ∃ vv dd cell w rd, ch.1 =
            some (.act 0 (some (.endCtx 0)) vv dd cell w rd)) ∧
        (endsDist0 (lastState (M.init p_ends) h) ≤ n →
          (lastState (M.init p_ends) (iterHist (endsAdv hw (M.init p_ends)) h n)).ref.ended 0 =
            true ∧
          ∃ ch ∈ iterHist (endsAdv hw (M.init p_ends)) h n, ∃ vv dd cell w rd, ch.1 =
            some (.act 0 (some (.endCtx 0)) vv dd cell w rd)) := by
  intro n
  induction n with
  | zero =>
    intro h hP
    refine ⟨hP, ?_, ?_⟩
    · intro hend
      exact hP.2.2.2.2.2.2.2 hend
    · intro hdist
      by_cases hend : (lastState (M.init p_ends) h).ref.ended 0 = true
      · exact ⟨hend, hP.2.2.2.2.2.2.2 hend⟩
      · exfalso
        have hpcases := hP.2.2.2.1
        rcases hpcases with hpc | hpc | hpc | hpc
        · have hd : endsDist0 (lastState (M.init p_ends) h) = 4 := by
            simp only [endsDist0, if_neg hend, if_pos hpc]
          omega
        · have hd : endsDist0 (lastState (M.init p_ends) h) = 3 := by
            simp only [endsDist0, if_neg hend,
              if_neg (show ¬(((lastState (M.init p_ends) h).ctl 0).pc = pEndsD.length + 1) by omega),
              if_pos hpc]
          omega
        · have hd : endsDist0 (lastState (M.init p_ends) h) = 2 := by
            simp only [endsDist0, if_neg hend,
              if_neg (show ¬(((lastState (M.init p_ends) h).ctl 0).pc = pEndsD.length + 1) by omega),
              if_neg (show ¬(((lastState (M.init p_ends) h).ctl 0).pc = pEndsD.length + 2) by omega),
              if_pos hpc]
          omega
        · have hd : endsDist0 (lastState (M.init p_ends) h) = 1 := by
            simp only [endsDist0, if_neg hend,
              if_neg (show ¬(((lastState (M.init p_ends) h).ctl 0).pc = pEndsD.length + 1) by omega),
              if_neg (show ¬(((lastState (M.init p_ends) h).ctl 0).pc = pEndsD.length + 2) by omega),
              if_neg (show ¬(((lastState (M.init p_ends) h).ctl 0).pc = pEndsD.length + 3) by omega),
              if_pos hpc]
          omega
  | succ n ih =>
    intro h hP
    have hstep := endsHist0_step hE hf hc hP
    have hih := ih hstep.2.1
    refine ⟨?_, ?_, ?_⟩
    · show EndsHist0 (M.init p_ends)
        (iterHist (endsAdv hw (M.init p_ends)) (h ++ [endsAdv hw (M.init p_ends) h]) n)
      exact hih.1
    · intro hend
      exact hih.2.1 (hstep.2.2.1 hend)
    · intro hdist
      by_cases hend : (lastState (M.init p_ends) h).ref.ended 0 = true
      · have hend' := hstep.2.2.1 hend
        have hdist' : endsDist0
            (lastState (M.init p_ends) (h ++ [endsAdv hw (M.init p_ends) h])) ≤ n := by
          have hd0 : endsDist0
              (lastState (M.init p_ends) (h ++ [endsAdv hw (M.init p_ends) h])) = 0 := by
            simp only [endsDist0, if_pos hend']
          omega
        exact hih.2.2 hdist'
      · have hendF : (lastState (M.init p_ends) h).ref.ended 0 = false := by
          cases hb : (lastState (M.init p_ends) h).ref.ended 0 with
          | false => rfl
          | true => exact absurd hb hend
        have hdistEq := hstep.2.2.2 hendF
        have hdist' : endsDist0
            (lastState (M.init p_ends) (h ++ [endsAdv hw (M.init p_ends) h])) ≤ n := by
          omega
        exact hih.2.2 hdist'

/-- No choice in the ask/receive prefix at `p_ends` ends the context. -/
theorem ends_noEndCtx_h2 {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) {d : Nat}
    (hd : d < 2) :
    ∀ ch ∈ ([endsAdv hw (M.init p_ends) []] ++
        [withDraw (Decl.ofText p_ends)
          (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
          (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) d]),
      ∀ vv dd cell w rd, ch.1 ≠ some (.act 0 (some (.endCtx 0)) vv dd cell w rd) := by
  have hfirst := endsAdv_first hE hf hc
  have hsecond := endsAdv_second hE hf hc hd
  intro ch hmem vv dd cell w rd hcon
  rw [List.mem_append] at hmem
  rcases hmem with h1 | h1
  · simp only [List.mem_singleton] at h1
    subst h1
    rw [hfirst.1] at hcon
    have hi : (elaborateText p_ends).instr ((M.init p_ends).ctl 0).pc = some (.ask 0) := by
      rw [ends_pc_init hE, ends_instr_elab]
      rfl
    obtain ⟨v2, d2, c2, w2, r2, hev⟩ := actChoice_ask_event hi
    rw [hev] at hcon
    simp only [Option.some.injEq, CEv.act.injEq] at hcon
    obtain ⟨-, hstepEq, -⟩ := hcon
    cases hstepEq
  · simp only [List.mem_singleton] at h1
    subst h1
    have hAdv2 := hsecond.1
    rw [hAdv2] at hcon
    have hr : (Decl.ofText p_ends).random (endsMsg 0).qid = [1, 1] := pEnds_decl.2
    have hrne : (Decl.ofText p_ends).random (endsMsg 0).qid ≠ [] := by
      rw [hr]; exact List.cons_ne_nil _ _
    have hwdeq : withDraw (Decl.ofText p_ends)
        (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
        (recvChoice (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 0
          (endsMsg 0)) d =
        recvChoice (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 0
          (endsMsg d) :=
      withDraw_recvChoice (Decl.ofText p_ends) _ 0 (endsMsg 0) d hrne
    rw [hwdeq] at hcon
    simp only [recvChoice, Option.some.injEq] at hcon
    cases hcon

/-- The long-path predicate holds after the drawn receive with payload `1`
    at `p_ends`. -/
theorem endsHist1_h2 {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) :
    EndsHist1 (M.init p_ends)
      ([endsAdv hw (M.init p_ends) []] ++
        [withDraw (Decl.ofText p_ends)
          (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
          (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 1]) := by
  have hsecond := endsAdv_second hE hf hc (show (1 : Nat) < 2 by omega)
  have hlast : lastState (M.init p_ends)
      ([endsAdv hw (M.init p_ends) []] ++
        [withDraw (Decl.ofText p_ends)
          (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
          (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 1]) =
      (withDraw (Decl.ofText p_ends)
        (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
        (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 1).2 :=
    lastState_append_singleton
  refine ⟨?_, ?_, hsecond.2.2.2.2.2.1, hsecond.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [hlast]; exact hsecond.2.1
  · rw [hlast]; exact hsecond.2.2.1
  · exact Or.inl hsecond.2.2.2.1
  · intro hpc
    have hpc3 := hsecond.2.2.2.1
    rcases hpc with h1 | h1 | h1 | h1 | h1 <;> omega
  · intro hpc5
    have hpc3 := hsecond.2.2.2.1
    omega
  · exact ends_noEndCtx_h2 hE hf hc (show (1 : Nat) < 2 by omega)

/-- The short-path predicate holds after the drawn receive with payload `0`
    at `p_ends`. -/
theorem endsHist0_h2 {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) :
    EndsHist0 (M.init p_ends)
      ([endsAdv hw (M.init p_ends) []] ++
        [withDraw (Decl.ofText p_ends)
          (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
          (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 0]) := by
  have hsecond := endsAdv_second hE hf hc (show (0 : Nat) < 2 by omega)
  have hlast : lastState (M.init p_ends)
      ([endsAdv hw (M.init p_ends) []] ++
        [withDraw (Decl.ofText p_ends)
          (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
          (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 0]) =
      (withDraw (Decl.ofText p_ends)
        (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
        (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 0).2 :=
    lastState_append_singleton
  refine ⟨?_, ?_, hsecond.2.2.2.2.2.1, Or.inl hsecond.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [hlast]; exact hsecond.2.1
  · rw [hlast]; exact hsecond.2.2.1
  · intro hpc
    have hpc3 := hsecond.2.2.2.1
    rcases hpc with h1 | h1 | h1 <;> omega
  · intro hpc5
    have hpc3 := hsecond.2.2.2.1
    omega
  · intro hend
    have hendF := hsecond.2.2.2.2.1
    rw [hendF] at hend
    cases hend
  · intro hend
    have hendF := hsecond.2.2.2.2.1
    rw [hendF] at hend
    cases hend
