module

public import Core.Trusted.Goal.Legs2
public import Core.Trusted.Axiomatic.IdealB
public import Core.Trusted.Platform.S.IdealS

/-
  The equivalence fields of the three instances. On A the core agreement (ref/ctl/uarch equal, timelines
  as multisets) already carries the next-step extension the enriched equivalence asks for, because the
  step relation chooses its wall per step; on B the enriched equivalence is inhabited by distinct lists;
  on S it is equality.
-/

@[expose] public section

namespace Gabbro.Core.IdealRun

open Gabbro.Core.Ref

/-- One direction of the extension machine A's core agreement carries: from the agreeing state, the
    same code step can be made (with the constant wall naming the clock value the first state gave),
    ending in core-agreeing states. -/
theorem cstep_exists_congr {code : Code} {decl : Decl} {hw : Hw} {a b : CSys}
    (href : a.ref = b.ref) (hctl : a.ctl = b.ctl) (hu : a.uarch = b.uarch)
    (hperm : a.timeline.Perm b.timeline) :
    ∀ (e' : Option CEv) (u : CSys),
      (∃ w, CStep code decl { hw with isolated := fun _ => false, wall := w } a e' u) →
      ∃ v, (∃ w, CStep code decl { hw with isolated := fun _ => false, wall := w } b e' v) ∧
        v.ref = u.ref ∧ v.ctl = u.ctl ∧ v.uarch = u.uarch ∧ v.timeline.Perm u.timeline := by
  intro e' u hst
  obtain ⟨w, hst⟩ := hst
  cases hst with
  | act hfin hout hstart hend hinstr hexec hclock =>
      rw [href, hctl, hu]
      refine ⟨_, ⟨fun _ => w a.wallTimeline, CStep.act ?_ hout ?_ ?_ ?_ ?_ ?_⟩, rfl, rfl, rfl, List.Perm.append hperm.symm (List.Perm.refl _)⟩
      · intro h; apply hfin; unfold CodeFinal at h ⊢; rwa [← href] at h
      · rw [← href]; exact hstart
      · rw [← href]; exact hend
      · rw [← hctl]; exact hinstr
      · rw [← href, ← hctl, ← hu]; cases hexec <;> constructor <;> assumption
      · exact fun v hv _ => hclock v hv rfl
  | env hfin houtside =>
      rw [href, hctl, hu]
      refine ⟨_, ⟨fun _ => w a.wallTimeline, CStep.env ?_ ?_⟩, rfl, rfl, rfl, hperm.symm⟩
      · rcases hfin with h | h
        · exact Or.inl (by intro hb; apply h; unfold CodeFinal at hb ⊢; rwa [← href] at hb)
        · exact Or.inr h
      · rw [← href]; exact houtside
  | spec hfin hout hstart hend hpc htrans =>
      rename_i cc pcc nn ww scc
      rw [href, hctl, hu]
      refine ⟨_, ⟨fun _ => w a.wallTimeline, CStep.spec ?_ hout ?_ ?_ ?_ ?_⟩, rfl, rfl, rfl, hperm.symm⟩
      · intro h; apply hfin; unfold CodeFinal at h ⊢; rwa [← href] at h
      · rw [← href]; exact hstart
      · rw [← href]; exact hend
      · rw [← hctl]; exact hpc
      · have key : ∀ {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w0 w' : Nat} {sc : List TChoice},
            Transient code { hw with isolated := fun _ => false, wall := w } a.ref cc a.wallTimeline fw n l w0 w' sc →
            Transient code { hw with isolated := fun _ => false, wall := fun _ => w a.wallTimeline }
              a.ref cc b.wallTimeline fw n l w0 w' sc := by
          intro fw n l w0 w' sc ht
          induction ht with
          | stop => exact .stop
          | step hinstr htr hpass hexec hclock _tail ih =>
              exact .step hinstr htr hpass (by cases hexec <;> constructor <;> assumption)
                (fun v hv _ => hclock v hv rfl) ih
          | stale i hinstr hcond hbypass _tail ih => exact .stale i hinstr hcond hbypass ih
          | redirect pc' hprem _tail ih => exact .redirect pc' hprem ih
          | forward i hinstr hfw haddr _tail ih => exact .forward i hinstr hfw haddr ih
          | pass hinstr hpass _tail ih => exact .pass hinstr hpass ih
          | alloc base hinstr _tail ih => exact .alloc base hinstr ih
          | allocS base hinstr _tail ih => exact .allocS base hinstr ih
          | squash hnot => exact .squash hnot
          | current a' hinstr hcond _tail ih => exact .current a' hinstr hcond ih
        rw [← href, ← hctl, ← hu]
        exact key htrans
  | noise hfin htouch =>
      rw [href, hctl, hu]
      refine ⟨_, ⟨fun _ => w a.wallTimeline, CStep.noise ?_ htouch⟩, rfl, rfl, rfl, hperm.symm⟩
      intro h; apply hfin; unfold CodeFinal at h ⊢; rwa [← href] at h
  | glitch hfin hcpu hout hstart hend =>
      rw [href, hctl, hu]
      refine ⟨_, ⟨fun _ => w a.wallTimeline, CStep.glitch ?_ hcpu hout ?_ ?_⟩, rfl, rfl, rfl, hperm.symm⟩
      · intro h; apply hfin; unfold CodeFinal at h ⊢; rwa [← href] at h
      · rw [← href]; exact hstart
      · rw [← href]; exact hend

/-- Machine A's core agreement (ref/ctl/uarch equal, timelines as multisets) is an `equiv` of the
    enriched form: the extension clauses hold by `cstep_exists_congr`. -/
theorem implOf_equiv_of_core {code : Code} {decl : Decl} {hw : Hw} {a b : CSys}
    (href : a.ref = b.ref) (hctl : a.ctl = b.ctl) (hu : a.uarch = b.uarch)
    (hperm : a.timeline.Perm b.timeline) :
    (Gabbro.Core.Goal.implOf code decl hw).equiv a b :=
  ⟨href, hctl, hu, hperm, cstep_exists_congr href hctl hu hperm,
    cstep_exists_congr href.symm hctl.symm hu.symm hperm.symm⟩

/-- A private clause event. -/
def clA : Gabbro.Core.Axiomatic.Ev := .clause 0 true

/-- A second private clause event. -/
def clB : Gabbro.Core.Axiomatic.Ev := .clause 0 false

/-- Machine B's enriched equivalence holds of two distinct lists: the two two-event executions, in
    either order, extend by nothing. -/
theorem implB_equiv_erfuellbar : ∃ (E : Gabbro.Core.Axiomatic.Execution → Prop) (a b : List Gabbro.Core.Axiomatic.Ev),
    a ≠ b ∧ (Gabbro.Core.Axiomatic.implB E (fun _ => false) none).equiv a b := by
  refine ⟨fun x => x = Gabbro.Core.Axiomatic.Execution.ofList [clA, clB] (fun _ => 0) ∨
      x = Gabbro.Core.Axiomatic.Execution.ofList [clB, clA] (fun _ => 0),
    [clA, clB], [clB, clA], ?_, List.Perm.swap clB clA [], ?_, ?_⟩
  · intro h
    unfold clA clB at h
    simp only [List.cons.injEq] at h
    cases h.1
  · intro es e he
    obtain ⟨x, hx, hst⟩ := he
    exfalso
    have hsize := hst.1
    simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil] at hsize
    rcases hx with rfl | rfl <;> change _ ≤ 2 at hsize <;> omega
  · intro es e he
    obtain ⟨x, hx, hst⟩ := he
    exfalso
    have hsize := hst.1
    simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil] at hsize
    rcases hx with rfl | rfl <;> change _ ≤ 2 at hsize <;> omega

/-- Machine S's equivalence is equality, so its congruence fields hold by substitution. -/
theorem implS_equiv_eq (img : Gabbro.Core.S.SImage) (os : Gabbro.Core.S.Os) (hw : Gabbro.Core.S.SHw) :
    (Gabbro.Core.S.implS img os hw).equiv = fun a b => a = b := rfl

end Gabbro.Core.IdealRun
