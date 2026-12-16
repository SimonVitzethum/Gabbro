module

public import Core.Trusted.Proofs.K3.M1.Conc.Session4.Couple.GenCoupleDefB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.Session2
open Gabbro.Core.Goal.M1.Session
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB3

/-!
  The transient form of the next event of a coupled thread of the
  generalised session body over B (`thread_head_spec_sessGen`, the spec case
  of `thread_head_form` in `F1/FamB3`): a transient run stands at its own
  address, in an owing-nothing phase, with its script's transient run from
  the timing state before it.
-/

/-- A transient run is the next event of a coupled thread only from an
    owing-nothing control, at its own address, with the run the script
    determines from the timing state before it. -/
theorem thread_head_spec_sessGen {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {hw : Hw} (hc : hw.cpuFaults = false)
    {z : Execution}
    (hDom : ∀ i d, z.DomainAt 0 i d → d = 0)
    (hNoRecv : ∀ j c m, z.event j ≠ some (.recv c m))
    {N : Nat} {t : TCtl} {eh : List (Nat × Ev)} {pc n cell w ds : Nat} {sc : List TChoice}
    (hth : Thread z (M.code txt) hw 0 t eh) (ht : SessGenBInvD outFirst hw t)
    (hpair : eh.Pairwise (fun p q => p.1 < q.1)) (hmin : ∀ p ∈ eh, N ≤ p.1)
    (hmem : (N, .spec 0 pc n cell w sc ds) ∈ eh) :
    cell = hw.timingCell 0 ∧ pc = t.pc ∧ t.owed = none ∧ sessGenPhase t = pc ∧
    TransientB z (M.code txt) hw 0 N [] [] n { t with pc := pc }
      (z.uarchAt N cell) w ds sc := by
  have hInstr6 : ∀ pc i, (M.code txt).instr pc = some i →
      (pc = 1 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 1 ∧ i = .ask 0) ∨
      (pc = 2 ∧ i = .take 1 0) ∨ (pc = 3 ∧ i = .msgPayload 2 1) ∨
      (pc = 4 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 5 ∧ i = .jump 2) :=
    fun pc i h => instrCases_sessGen_six F.instrCases h
  obtain ⟨rest, heh⟩ := pairwise_head_eq hpair hmem hmin
  subst heh
  cases hth with
  | @silent t t' ins evs dm w hown hins hs hdm htail =>
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ |
        ⟨hpc1, rins⟩) := hInstr6 t.pc ins hins
      · rw [rins] at hs
        cases hs
      · rw [rins] at hs
        cases hs
      · subst rins
        cases hs with
        | take m q j msg hev _ _ _ =>
            exact (hNoRecv j 0 msg hev).elim
        | takeNone m q _ =>
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @spec t1 i1 pc1 n1 w1 ds1 sc1 evs1 dm1 hown1 hdom1 hpcEq1 hn1 htr1 _ =>
                cases hown1
      · subst rins
        cases hs with
        | msgPayload r m =>
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @spec t1 i1 pc1 n1 w1 ds1 sc1 evs1 dm1 hown1 hdom1 hpcEq1 hn1 htr1 _ =>
                cases hown1
      · rw [rins] at hs
        cases hs
      · subst rins
        cases hs with
        | jump k =>
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @spec t1 i1 pc1 n1 w1 ds1 sc1 evs1 dm1 hown1 hdom1 hpcEq1 hn1 htr1 _ =>
                cases hown1
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ =>
      have hdm0 : dm = 0 := hDom N dm hdom
      refine ⟨by rw [hdm0], hpcEq, hown, ?_, by rw [hdm0] at htr ⊢; exact htr⟩
      rcases sessGenPhase_none_pre ht hown with ⟨hph, hpc⟩ | ⟨hph, hpc⟩ | ⟨hph, hpc⟩ |
        ⟨hph, hpc⟩ | ⟨hph, hpc⟩ <;>
        rw [hph, hpcEq, hpc]
  | @emit t t' ins i e evs dm w hown hins hem hdm htail =>
      cases hem

end Gabbro.Core.Goal.M1.Session4
