module

public import Core.Trusted.Proofs.K3.M1.RefS.Images.ImagesG

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The input-to-output gadget invariant over arbitrary runs, its concrete run, and
  the `Secure` refuters (NV:235, indices `0` and `1`).
-/

/-- The gadget invariant over a whole run: the phase at the end, the payload of
    every output call is the seen input answer, and a seen answer was either seen
    before the run or received at an input call inside it. -/
theorem inOut_inv {img : S.SImage} {hw : S.SHw}
    (hcode0 : img.code 0 = some (.movRI .rax 0))
    (hcode1 : img.code 1 = some .syscall)
    (hcode2 : img.code 2 = some (.movRR .rdx .rax))
    (hcode3 : img.code 3 = some (.movRI .rax 1))
    (hcode4 : img.code 4 = some .syscall)
    (hcode5 : ∀ a, 5 ≤ a → img.code a = none)
    (hcrashes : hw.crashes = false) (hfaults : hw.faults = false)
    (hcpu : hw.cpuFaults = false) (hsamp : hw.sampling = false)
    (hspec : hw.specFollowsCode = true) :
    ∀ {s0 : S.SState} {tr : S.STrace} {s : S.SState} {seen : Option Nat},
      S.SRun img S.genericOs hw s0 tr s → InOutState s0 seen →
      ∃ seen', InOutState s seen' ∧
        (∀ (i : Nat) st args r ps, tr[i]? = some (st, S.SEv.call 0 1 args r ps) →
          ∃ r', args.getD 2 0 = S.word r' ∧
            (seen = some r' ∨ ∃ (i' : Nat) (st' : S.SState) (args' : List Nat), i' < i ∧
              tr[i']? = some (st', S.SEv.call 0 0 args' r' []) ∧ args'.getD 0 0 = 0)) ∧
        (∀ r', seen' = some r' →
          seen = some r' ∨ ∃ (i' : Nat) (st' : S.SState) (args' : List Nat),
            tr[i']? = some (st', S.SEv.call 0 0 args' r' []) ∧ args'.getD 0 0 = 0) := by
  intro s0 tr s seen hrun
  induction hrun generalizing seen with
  | nil s =>
      intro hstate
      refine ⟨seen, hstate, ?_, fun r' h => Or.inl h⟩
      intro i st args r ps hi
      simp only [List.getElem?_nil] at hi
      cases hi
  | cons hstep hrest ih =>
      rename_i s s' s'' e rest
      intro hstate
      obtain ⟨seen1, hstate1, hfact1, hfact2, hlink⟩ :=
        inOut_step hcode0 hcode1 hcode2 hcode3 hcode4 hcode5 hcrashes hfaults hcpu
          hsamp hspec hstep hstate
      obtain ⟨seen', hstate', hfactout, hlink'⟩ := ih hstate1
      refine ⟨seen', hstate', ?_, ?_⟩
      · intro i st args r ps hi
        cases i with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl⟩ := hi
            obtain ⟨r', hseenr', hget⟩ := hfact2 args r ps rfl
            exact ⟨r', hget, Or.inl hseenr'⟩
        | succ i =>
            simp only [List.getElem?_cons_succ] at hi
            obtain ⟨r', hget, hdisj⟩ := hfactout i st args r ps hi
            refine ⟨r', hget, ?_⟩
            rcases hdisj with hseen1 | ⟨i', st', args', hi'lt, hi'eq, hget0⟩
            · rcases hlink r' hseen1 with hseen | ⟨-, args', ps', heq, hps, hget0⟩
              · exact Or.inl hseen
              · refine Or.inr ⟨0, s, args', Nat.zero_lt_succ i, ?_, hget0⟩
                subst hps
                simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq]
                exact ⟨trivial, heq⟩
            · refine Or.inr ⟨i' + 1, st', args', by omega, ?_, hget0⟩
              simp only [List.getElem?_cons_succ]
              exact hi'eq
      · intro r'' hseen'
        rcases hlink' r'' hseen' with hseen1 | ⟨i', st', args', hi'eq, hget0⟩
        · rcases hlink r'' hseen1 with hseen | ⟨-, args', ps', heq, hps, hget0⟩
          · exact Or.inl hseen
          · refine Or.inr ⟨0, s, args', ?_, hget0⟩
            subst hps
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq]
            exact ⟨trivial, heq⟩
        · refine Or.inr ⟨i' + 1, st', args', ?_, hget0⟩
          simp only [List.getElem?_cons_succ]
          exact hi'eq

end Gabbro.Core.Goal.M1.RefS
