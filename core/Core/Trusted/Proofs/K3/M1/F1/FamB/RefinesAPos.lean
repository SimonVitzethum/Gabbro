module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.RefinesASteps
public import Core.Trusted.Proofs.K3.M1.F1.SegAF1

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  The A leg of `RefinesIdeal` for a family program, proved positively: a run groups into
  the sending instruction as one unit (the send, any middle steps -- receives the jump
  cannot read, write-backs, noise, transient runs, faults -- and the jump), single
  environment steps, and a suspended beginning when a crash or the end of the run
  intervenes. Middle steps are shown and count not. This is the `p0` segmentation
  (`RefinesAPos.lean`) with the model, head, send label and declared labels as parameters.
-/

/-- Every run at `p0` from an invariant state groups into ideal units and environment steps. -/
theorem f1_refines_aux {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q) :
    ∀ (ls : List (Option (impl M p h).Label)) {s t : CSys}, f1AInv head qlab s →
      Path (impl M p h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (impl M p h) (fun c => ¬ Done (impl M p h) c t') [] s obs t' ∧
        (impl M p h).equiv t' t ∧ Hoist (impl M p h) obs (ls.filter (impl M p h).shown) ∧
        f1AInv head qlab t' := by
  have key : ∀ (N : Nat) (ls : List (Option (impl M p h).Label)) {s t : CSys},
      ls.length = N → f1AInv head qlab s → Path (impl M p h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (impl M p h) (fun c => ¬ Done (impl M p h) c t') [] s obs t' ∧
        (impl M p h).equiv t' t ∧ Hoist (impl M p h) obs (ls.filter (impl M p h).shown) ∧
        f1AInv head qlab t' := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ihN =>
        intro ls s t hlen hu hpath
        rcases Path.inv hpath with ⟨rfl, rfl⟩ | ⟨l', u, ls', hls, hstep, -, hpathrest⟩
        · exact ⟨s, [], IRun.nil (M := impl M p h) (E := fun c => ¬ Done (impl M p h) c s) s (by intro c hc; exact absurd hc List.not_mem_nil), impl_lawful.1 s, Hoist.refl [],
            hu⟩
        · subst hls
          obtain ⟨hu', hform, hsendPc, hjumpPc, -, -, -⟩ :=
            implStep_f1_class hc hInstrF hInstr hentry hout hqlab hu hstep
          have hlen' : ls'.length < N := by
            have e1 : (l' :: ls').length = ls'.length + 1 :=
              @List.length_cons _ l' ls'
            omega
          have ihmain : ∀ (ls'' : List (Option (impl M p h).Label)) {s' t' : CSys},
              ls''.length < N → f1AInv head qlab s' →
              Path (impl M p h) (fun _ _ => True) s' ls'' t' →
              ∃ t'' obs, IRun (impl M p h) (fun c => ¬ Done (impl M p h) c t'') [] s' obs t'' ∧
                (impl M p h).equiv t'' t' ∧
                Hoist (impl M p h) obs (ls''.filter (impl M p h).shown) ∧ f1AInv head qlab t'' :=
            fun ls'' _ _ hlt hu'' hp'' => ihN ls''.length hlt ls'' rfl hu'' hp''
          rcases hform with rfl | rfl | ⟨m, rfl⟩ | rfl | ⟨x, rfl⟩ |
            ⟨pc, n, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨fl, fv, rfl⟩
          · -- send: the segmented unit
            have hup0 : UnitPath (impl M p h) 0 (f1UnitPred M p h 0) s [some (f1SendLabel lbl ch)] u 1 :=
              UnitPath.cons hstep (Or.inl ⟨impl_actor_send, impl_error_send⟩) (.nil u)
            exact f1_seg_aux hc hInstrF hInstr hentry hout hqlab ihmain ls' hup0 (Path.nil u)
              (fun l hl => (List.not_mem_nil l hl).elim) hu hu' (hsendPc rfl).2 (by
              have e1 : ((some (f1SendLabel lbl ch) :: ls') : List (Option (impl M p h).Label)).length = ls'.length + 1 :=
                @List.length_cons (Option (impl M p h).Label) (some (f1SendLabel lbl ch)) ls'
              simp only [List.length_nil]
              omega) hpathrest
          · -- jump alone is a unit
            have hunit : IsUnit (impl M p h) 0 s [some f1JumpLabel] u :=
              ⟨List.cons_ne_nil _ _, ⟨0, UnitPath.cons hstep
                (Or.inl ⟨impl_actor_jump, impl_error_jump⟩) (.nil u), Nat.zero_le 1⟩,
                f1_done hc hInstrF hInstr hentry hout hqlab hu' (hjumpPc rfl).2⟩
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc) hrun',
              hequiv', ?_, hinv'⟩
            exact hhoist'
          · -- receive: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_recv)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
          · -- crash: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_crash)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
          · -- write-back: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_writeBack)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
          · -- transient run: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_spec)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
          · -- noise: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_noise)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
          · -- fault: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_fault)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
  intro ls s t hu hpath
  exact key ls.length ls rfl hu hpath

/-- The A leg of `RefinesIdeal` (LegsGoal:38, first conjunct) at a family program. -/
theorem f1_refinesIdealA {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    (hdomains : ∀ c, domainsOfText p c = 0) (hdurable : durableOfText p = none) :
    IdealRun.RefinesIdeal (impl M p h) (M.init p) := by
  refine ⟨impl_lawful, fun ls t hpath => ?_⟩
  obtain ⟨t', obs, hrun, hequiv, hhoist, -⟩ :=
    f1_refines_aux hc hInstrF hInstr hentry hout hqlab ls
      (f1AInv_init hentry hdomains hdurable) hpath
  exact ⟨t', obs, hrun, hequiv, hhoist⟩

end Gabbro.Core.Goal.M1.FamB
