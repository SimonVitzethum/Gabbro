module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Images.ImagesG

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
        (∀ (i : Nat) st k args r ps, tr[i]? = some (st, S.SEv.call k 1 args r ps) →
          k = 0 ∧ ∃ r', args.getD 2 0 = S.word r' ∧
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
      intro i st k args r ps hi
      simp only [List.getElem?_nil] at hi
      cases hi
  | cons hstep hrest ih =>
      rename_i s s' s'' e rest
      intro hstate
      obtain ⟨thr0, hthreads0, hphase0⟩ := hstate
      have hres := inOut_step hcode0 hcode1 hcode2 hcode3 hcode4 hcode5 hcrashes hfaults hcpu
        hsamp hspec hstep ⟨thr0, hthreads0, hphase0⟩
      obtain ⟨seen1, hstate1⟩ := hres
      have hfact1 : ∀ r args ps, e = S.SEv.call 0 0 args r ps →
          seen1 = some r ∧ seen = none ∧ ps = [] ∧ args.getD 0 0 = 0 := hstate1.2.1
      have hfact2 : ∀ args r ps, e = S.SEv.call 0 1 args r ps →
          ∃ r', seen = some r' ∧ args.getD 2 0 = S.word r' := hstate1.2.2.1
      have hkfact : ∀ k args r ps, e = S.SEv.call k 1 args r ps → k = 0 :=
        hstate1.2.2.2.1
      have hlink : ∀ r', seen1 = some r' → seen = some r' ∨
          (seen = none ∧ ∃ args ps, e = S.SEv.call 0 0 args r' ps ∧ ps = [] ∧
            args.getD 0 0 = 0) := hstate1.2.2.2.2
      have hstate1' : InOutState s' seen1 := hstate1.1
      have hres' := ih hstate1'
      obtain ⟨seen', hstate'⟩ := hres'
      have hfactout := hstate'.2.1
      have hlink' := hstate'.2.2
      have hstate'' : InOutState s'' seen' := hstate'.1
      refine ⟨seen', hstate'', ?_, ?_⟩
      · intro i st k args r ps hi
        cases i with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
            obtain ⟨rfl, heq_e⟩ := hi
            have hk0 : k = 0 := hkfact k args r ps heq_e
            subst hk0
            obtain ⟨r', hseenr', hget⟩ := hfact2 args r ps heq_e
            exact ⟨rfl, r', hget, Or.inl hseenr'⟩
        | succ i =>
            simp only [List.getElem?_cons_succ] at hi
            obtain ⟨hk0, r', hget, hdisj⟩ := hfactout i st k args r ps hi
            refine ⟨hk0, r', hget, ?_⟩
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

/-- An input call step whose question is `0` at level `0` contributes its answer
    to the low inputs. -/
theorem inputs_mem_of_call {img : S.SImage} (hio : img.io = S.genericContract.io)
    (hqlabel : img.decl.qlabel 0 = 1) {tr : S.STrace} {i : Nat} {st : S.SState}
    {args : List Nat} {r : Nat} {ps : List S.Pending}
    (hi : tr[i]? = some (st, S.SEv.call 0 0 args r ps)) (hargs0 : args.getD 0 0 = 0) :
    (0, r, ps) ∈ S.inputs img false 0 tr := by
  have hlen : i < tr.length := (List.getElem?_eq_some_iff.mp hi).1
  apply List.mem_filterMap.mpr
  refine ⟨i, List.mem_range.mpr hlen, ?_⟩
  show (match tr[i]? with
    | some (_, S.SEv.call _ n args r ps) => match img.io.input n args with
      | some q => if decide (img.decl.qlabel q &&& 0 = img.decl.qlabel q) = false then
          some (q, r, ps) else none
      | none => none
    | _ => none) = some (0, r, ps)
  rw [hi, hio]
  simp only [S.genericContract, hargs0, hqlabel, if_true]
  rw [if_pos (show decide (1 &&& 0 = 1) = false from rfl)]

end Gabbro.Core.Goal.M1.RefS
