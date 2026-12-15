module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.TracesS
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  No crash, outside write or outside read occurs in the ping-pong traces
  of `p_sessC` and `p_sessB` on S (assignment K3-W5), so each trace keeps
  every window (`OutsideKeeps`).
-/

/-- No step of the `p_sessC` trace is a crash. -/
theorem cTrace_no_crash (hw : S.SHw) : ∀ (i : Nat) (s : S.SState),
    (cTrace hw)[i]? ≠ some (s, .crash) := by
  intro i s hi
  have hlt : i < 12 := by
    by_contra hc
    have hnone : (cTrace hw)[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by
        have hlen : (cTrace hw).length = 12 := rfl
        omega)
    rw [hnone] at hi
    cases hi
  interval_cases i <;> simp only [cTrace, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
    and_false, false_and] at hi <;> cases hi.2

/-- No step of the `p_sessC` trace is an outside write. -/
theorem cTrace_no_outside (hw : S.SHw) : ∀ (i : Nat) (s : S.SState) (p a v : Nat),
    (cTrace hw)[i]? ≠ some (s, .outside p a v) := by
  intro i s p a v hi
  have hlt : i < 12 := by
    by_contra hc
    have hnone : (cTrace hw)[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by
        have hlen : (cTrace hw).length = 12 := rfl
        omega)
    rw [hnone] at hi
    cases hi
  interval_cases i <;> simp only [cTrace, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
    and_false, false_and] at hi <;> cases hi.2

/-- No step of the `p_sessC` trace is an outside read. -/
theorem cTrace_no_outsideRead (hw : S.SHw) : ∀ (i : Nat) (s : S.SState) (p a : Nat),
    (cTrace hw)[i]? ≠ some (s, .outsideRead p a) := by
  intro i s p a hi
  have hlt : i < 12 := by
    by_contra hc
    have hnone : (cTrace hw)[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by
        have hlen : (cTrace hw).length = 12 := rfl
        omega)
    rw [hnone] at hi
    cases hi
  interval_cases i <;> simp only [cTrace, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
    and_false, false_and] at hi <;> cases hi.2

/-- No step of the `p_sessB` trace is a crash. -/
theorem bTrace_no_crash (hw : S.SHw) : ∀ (i : Nat) (s : S.SState),
    (bTrace hw)[i]? ≠ some (s, .crash) := by
  intro i s hi
  have hlt : i < 12 := by
    by_contra hc
    have hnone : (bTrace hw)[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by
        have hlen : (bTrace hw).length = 12 := rfl
        omega)
    rw [hnone] at hi
    cases hi
  interval_cases i <;> simp only [bTrace, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
    and_false, false_and] at hi <;> cases hi.2

/-- No step of the `p_sessB` trace is an outside write. -/
theorem bTrace_no_outside (hw : S.SHw) : ∀ (i : Nat) (s : S.SState) (p a v : Nat),
    (bTrace hw)[i]? ≠ some (s, .outside p a v) := by
  intro i s p a v hi
  have hlt : i < 12 := by
    by_contra hc
    have hnone : (bTrace hw)[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by
        have hlen : (bTrace hw).length = 12 := rfl
        omega)
    rw [hnone] at hi
    cases hi
  interval_cases i <;> simp only [bTrace, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
    and_false, false_and] at hi <;> cases hi.2

/-- No step of the `p_sessB` trace is an outside read. -/
theorem bTrace_no_outsideRead (hw : S.SHw) : ∀ (i : Nat) (s : S.SState) (p a : Nat),
    (bTrace hw)[i]? ≠ some (s, .outsideRead p a) := by
  intro i s p a hi
  have hlt : i < 12 := by
    by_contra hc
    have hnone : (bTrace hw)[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by
        have hlen : (bTrace hw).length = 12 := rfl
        omega)
    rw [hnone] at hi
    cases hi
  interval_cases i <;> simp only [bTrace, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
    and_false, false_and] at hi <;> cases hi.2

/-- The `p_sessC` trace keeps every window (it has no outside step). -/
theorem cTrace_outsideKeeps {img : S.SImage} {hw : S.SHw} :
    S.OutsideKeeps (cTrace hw) img hw hw.confined :=
  ⟨fun i s p a v hi => absurd hi (cTrace_no_outside hw i s p a v),
   fun i s p a hi => absurd hi (cTrace_no_outsideRead hw i s p a)⟩

/-- The `p_sessB` trace keeps every window (it has no outside step). -/
theorem bTrace_outsideKeeps {img : S.SImage} {hw : S.SHw} :
    S.OutsideKeeps (bTrace hw) img hw hw.confined :=
  ⟨fun i s p a v hi => absurd hi (bTrace_no_outside hw i s p a v),
   fun i s p a hi => absurd hi (bTrace_no_outsideRead hw i s p a)⟩

end Gabbro.Core.Goal.M1.Session2
