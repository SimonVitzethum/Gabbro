module

public import Core.Trusted.Proofs.K3.M1.Conc.Session.Rows
public import Core.Trusted.Proofs.K3.M1.Conc.Session.Pair
public import Core.Trusted.Goal.StatementNonVacuous
public import Core.Trusted.Proofs.Platform.S.Contract
public import Core.Trusted.Proofs.K3.M1.Conc.Session.SessionS.SessionS1

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The starting thread on S. -/
def sessThread0 : S.Thread :=
  S.Thread.start S.genericOs.startRegs S.genericOs.startFlags

/-- The thread after the first move. -/
def sessThread1 : S.Thread := (sessThread0.set .rax 0).next

/-- The thread after the second move, standing at the input call. -/
def sessThread2 : S.Thread := (sessThread1.set .rdi 0).next

/-- The state after the first move. -/
def sessState1 : S.SState :=
  ⟨fun j => if j = 0 then some sessThread1 else (S.SState.start S.genericOs).threads j,
   (S.SState.start S.genericOs).mem, (S.SState.start S.genericOs).durable,
   (S.SState.start S.genericOs).stale, (S.SState.start S.genericOs).starts,
   (S.SState.start S.genericOs).quot, (S.SState.start S.genericOs).flushing,
   (S.SState.start S.genericOs).mapped, (S.SState.start S.genericOs).offer, (S.SState.start S.genericOs).hist, (S.SState.start S.genericOs).stopping⟩

/-- The state after the second move. -/
def sessState2 : S.SState :=
  ⟨fun j => if j = 0 then some sessThread2 else sessState1.threads j,
   sessState1.mem, sessState1.durable, sessState1.stale, sessState1.starts, sessState1.quot,
   sessState1.flushing, sessState1.mapped, sessState1.offer, sessState1.hist, sessState1.stopping⟩

/-- The two-move prefix trace of a session image. -/
def sessTrace : S.STrace :=
  [(S.SState.start S.genericOs, .exec 0 0), (sessState1, .exec 0 1)]

/-- The first move step on S. -/
theorem sess_step0 {img : S.SImage} {hw : S.SHw} (hbuf : hw.bufLimit = some 0)
    (hcode0 : img.code 0 = some (.movRI .rax 0)) :
    S.SStep img.code S.genericOs hw (S.SState.start S.genericOs) (.exec 0 0) sessState1 := by
  have hstep : S.SStep img.code S.genericOs hw (S.SState.start S.genericOs) (.exec 0 0)
      ⟨fun j => if j = 0 then some sessThread1 else (S.SState.start S.genericOs).threads j,
       (S.SState.start S.genericOs).mem, (S.SState.start S.genericOs).durable,
       (S.SState.start S.genericOs).stale, (S.SState.start S.genericOs).starts,
       (S.SState.start S.genericOs).quot, (S.SState.start S.genericOs).flushing,
       (S.SState.start S.genericOs).mapped, (S.SState.start S.genericOs).offer, (S.SState.start S.genericOs).hist, (S.SState.start S.genericOs).stopping⟩ :=
    S.SStep.exec rfl rfl rfl hcode0 (by
      simp only [S.SInstr.encodable, decide_eq_true_eq]
      exact pow_pos (show (0 : Nat) < 2 by omega) 64) (S.Exec.movRI .rax 0)
      (fun n hn => by
        rw [hbuf] at hn
        injection hn with hn
        subst hn
        show sessThread1.buf.length ≤ 1
        exact Nat.zero_le _) (fun h => by cases h) (fun o r h => by
        rcases h with h | h <;> cases h)
      (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  exact hstep

/-- The second move step on S. -/
theorem sess_step1 {img : S.SImage} {hw : S.SHw} (hbuf : hw.bufLimit = some 0)
    (hcode1 : img.code 1 = some (.movRI .rdi 0))
    (hrip1 : sessThread1.rip = 1) :
    S.SStep img.code S.genericOs hw sessState1 (.exec 0 1) sessState2 := by
  have hcode : img.code sessThread1.rip = some (.movRI .rdi 0) := by
    rw [hrip1]
    exact hcode1
  have hstep : S.SStep img.code S.genericOs hw sessState1 (.exec 0 sessThread1.rip)
      ⟨fun j => if j = 0 then some sessThread2 else sessState1.threads j,
       sessState1.mem, sessState1.durable, sessState1.stale, sessState1.starts,
       sessState1.quot, sessState1.flushing, sessState1.mapped, sessState1.offer, sessState1.hist, sessState1.stopping⟩ :=
    S.SStep.exec rfl rfl rfl hcode (by
      simp only [S.SInstr.encodable, decide_eq_true_eq]
      exact pow_pos (show (0 : Nat) < 2 by omega) 64) (S.Exec.movRI .rdi 0)
      (fun n hn => by
        rw [hbuf] at hn
        injection hn with hn
        subst hn
        show sessThread2.buf.length ≤ 1
        exact Nat.zero_le _) (fun h => by cases h) (fun o r h => by
        rcases h with h | h <;> cases h)
      (by show (0 : Nat) ∉ sessState1.stopping.map Prod.fst; decide)
  rw [hrip1] at hstep
  exact hstep

/-- The two-move trace is a run on S of a session image. -/
theorem sess_run {img : S.SImage} {hw : S.SHw} (hbuf : hw.bufLimit = some 0)
    (hcode0 : img.code 0 = some (.movRI .rax 0))
    (hcode1 : img.code 1 = some (.movRI .rdi 0)) :
    S.SRun img S.genericOs hw (S.SState.start S.genericOs) sessTrace sessState2 := by
  have hrip1 : sessThread1.rip = 1 := rfl
  exact S.SRun.cons (sess_step0 hbuf hcode0)
    (S.SRun.cons (sess_step1 hbuf hcode1 hrip1) (S.SRun.nil _))

/-- The end thread of the two-move trace stands at address `2`, not done, holding the
    input call `0` on question `0`. -/
theorem sessThread2_facts :
    sessThread2.rip = 2 ∧ sessThread2.done = false ∧ sessThread2.reg .rax = 0 ∧
      sessThread2.reg .rdi = 0 ∧ sessThread2.buf = [] := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- No send stands on the two-move trace. -/
theorem sessTrace_noSends {img : S.SImage} (i ch v : Nat) :
    ¬ S.SendsOn img sessTrace i ch v := by
  rintro ⟨k, q, s, n, args, r, ps, htr, -⟩
  by_cases hi0 : i = 0
  · subst hi0
    simp only [sessTrace, List.getElem?_cons_zero] at htr
    cases htr
  · by_cases hi1 : i = 1
    · subst hi1
      simp only [sessTrace, List.getElem?_cons_succ, List.getElem?_cons_zero] at htr
      cases htr
    · have hnone : sessTrace[i]? = none :=
        List.getElem?_eq_none_iff.mpr (by
          simp only [sessTrace, List.length_cons, List.length_nil]; omega)
      rw [hnone] at htr
      cases htr

/-- No receive stands on the two-move trace. -/
theorem sessTrace_noRecvs {img : S.SImage} (j ch v : Nat) :
    ¬ S.RecvsOn img sessTrace j ch v := by
  rintro ⟨k, l, s, n, args, r, ps, htr, -, -, -⟩
  by_cases hj0 : j = 0
  · subst hj0
    simp only [sessTrace, List.getElem?_cons_zero] at htr
    cases htr
  · by_cases hj1 : j = 1
    · subst hj1
      simp only [sessTrace, List.getElem?_cons_succ, List.getElem?_cons_zero] at htr
      cases htr
    · have hnone : sessTrace[j]? = none :=
        List.getElem?_eq_none_iff.mpr (by
          simp only [sessTrace, List.length_cons, List.length_nil]; omega)
      rw [hnone] at htr
      cases htr

/-- The pair of traces for the system run: the two-move trace inside the pair, empty
    outside it. -/
def sessPairTrace (k : Nat) : S.STrace := if k < 2 then sessTrace else []

/-- The two-move trace has no outside step, so it keeps every window. -/
theorem sessOutsideKeeps {img : S.SImage} {hw : S.SHw} :
    S.OutsideKeeps sessTrace img hw hw.confined := by
  refine ⟨fun i s party a v hi => ?_, fun i s party a hi => ?_⟩
  · by_cases hi0 : i = 0
    · subst hi0
      simp only [sessTrace, List.getElem?_cons_zero] at hi
      cases hi
    · by_cases hi1 : i = 1
      · subst hi1
        simp only [sessTrace, List.getElem?_cons_succ, List.getElem?_cons_zero] at hi
        cases hi
      · have hnone : sessTrace[i]? = none :=
          List.getElem?_eq_none_iff.mpr (by
            have hlen : sessTrace.length = 2 := rfl
            rw [hlen]; omega)
        rw [hnone] at hi
        cases hi
  · by_cases hi0 : i = 0
    · subst hi0
      simp only [sessTrace, List.getElem?_cons_zero] at hi
      cases hi
    · by_cases hi1 : i = 1
      · subst hi1
        simp only [sessTrace, List.getElem?_cons_succ, List.getElem?_cons_zero] at hi
        cases hi
      · have hnone : sessTrace[i]? = none :=
          List.getElem?_eq_none_iff.mpr (by
            have hlen : sessTrace.length = 2 := rfl
            rw [hlen]; omega)
        rw [hnone] at hi
        cases hi

end Gabbro.Core.Goal.M1.Session
