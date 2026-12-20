module

public import Core.Trusted.Proofs.K3.M1.Inout.GuaranteesA
public import Core.Trusted.Proofs.AB.Agree.All
public import Core.Trusted.Proofs.AB.Runtime.Reads
public import Core.Trusted.Proofs.AB.Runtime.Alloc

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The bridge from A to B for the ask-once family (assignment K3-W2): every run of A,
  read event by event, is an execution of B. The generic bridge
  `aRunsAreBExecutions` gives `ExecutionOf` from the A guarantees
  (`k3m1_inoutFam_aGuarantees`); the four extra clauses of `execsB` are discharged from
  the A classification: a read answer is a receive step of context `0` at label `0`
  with a word payload -- the label its text declares -- and no access, fault or
  allocation step occurs.
-/

/-- An allowed step is no fault. -/
theorem allowed_ne_fault {r : Step} (hr : AllowedStepInout r) {l v : Nat} :
    r ≠ .fault l v := by
  rcases hr with rfl | ⟨vv, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l0, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no allocation. -/
theorem allowed_ne_alloc {r : Step} (hr : AllowedStepInout r) {c : Ctx}
    {base size purpose dur : Nat} {label : Label} {kind : Kind}
    {layout : Nat → Option (Nat × Nat)} {exec : Bool} {shp : Nat} :
    r ≠ .alloc c base size label kind purpose dur layout exec shp := by
  rcases hr with rfl | ⟨vv, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ <;> intro h <;> cases h

/-- A step read as a fault is a fault step. -/
theorem readStep_fault_inv {s : State} {evs : List Ev} {r : Step} {l v : Nat}
    (h : AB.readStep s evs r = .fault l v) : r = .fault l v := by
  cases r with
  | fault l' v' =>
    simp only [AB.readStep] at h
    cases h
    rfl
  | _ => cases h

/-- The label a text declares for answers is the label its declarations read. -/
theorem labelOfText_eq_qlabel {M : CodeModel} {txt : String} (q : Nat) :
    labelOfText txt q = (M.decl txt).qlabel q := rfl

/-- The A-to-B bridge conjunct for the ask-once family: every A run is a B execution. -/
theorem k3m1_inoutFam_execsAB {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) :
    ∀ h, M.rowsHold txt h → ∀ x, M.execsA txt h x → M.execsB txt h x := by
  intro h hrows x hx
  obtain ⟨es, u, hr, hxeq⟩ := hx
  subst hxeq
  obtain ⟨hfaults, hcpu⟩ := F.rowsFF h hrows
  have hstable : h.stableHw = true := hrows.1 29 (by
    show 29 ∈ rowsOfText txt
    simp only [rowsOfText]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  have hag : RunGuarantees (M.decl txt) (M.start txt) (emitted CEv.emit es) h :=
    (k3m1_inoutFam_aGuarantees F h hrows hfaults hcpu hr).1
  have hexec : ExecutionOf (M.code txt) h (M.decl txt).outside (M.decl txt).device
      (M.initDom txt) (Execution.ofList
        (AB.readRun (M.start txt) [] (emitted CEv.emit es)) (M.initDom txt)
        (durableOfText txt)) :=
    AB.aRunsAreBExecutions (M.code txt) (M.decl txt) h (M.initDom txt)
      (durableOfText txt) es u hr hag
  obtain ⟨-, -, hallowed⟩ := a_class_inout F hfaults hcpu hstable (inoutInv_init F) hr
  refine ⟨hexec, rfl, ?_, ?_, ?_, ?_⟩
  · intro i c m hi
    have hR : (AB.readRun (M.start txt) [] (emitted CEv.emit es))[i]? =
        some (.recv c m) := hi
    obtain ⟨hk, hstep⟩ := AB.reading_at hR
    obtain ⟨m', hrstep, hm⟩ := AB.readStep_recv_inv hstep.symm
    have hall : AllowedStepInout (emitted CEv.emit es)[i] :=
      hallowed _ (List.mem_of_getElem? (List.getElem?_eq_getElem hk))
    subst hm
    rcases hall with heq | ⟨vv, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m'', heq, hl, hpl⟩ | heq | ⟨l, heq⟩ | ⟨pc, n, cell, w, sc, ds, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l', heq⟩
    · rw [hrstep] at heq
      cases heq
    · rw [hrstep] at heq
      cases heq
    · rw [hrstep] at heq
      cases heq
    · rw [hrstep] at heq
      cases heq
    · rw [hrstep] at heq
      cases heq
      refine ⟨?_, hpl⟩
      show m'.label = labelOfText txt m'.qid
      rw [hl, labelOfText_eq_qlabel, F.qlabelF]
    · rw [hrstep] at heq
      cases heq
    · rw [hrstep] at heq
      cases heq
    · rw [hrstep] at heq
      cases heq
    · rw [hrstep] at heq
      cases heq
    · rw [hrstep] at heq
      cases heq
  · intro i hh e a d hi _
    have hR : (AB.readRun (M.start txt) [] (emitted CEv.emit es))[i]? =
        some (.access hh e a d) := hi
    obtain ⟨hk, hstep⟩ := AB.reading_at hR
    obtain ⟨c', via, ev, authBy, hrstep, -⟩ := AB.readStep_access_inv hstep.symm
    have hall : AllowedStepInout (emitted CEv.emit es)[i] :=
      hallowed _ (List.mem_of_getElem? (List.getElem?_eq_getElem hk))
    exact (allowed_ne_access hall hrstep).elim
  · intro i l v hi
    have hR : (AB.readRun (M.start txt) [] (emitted CEv.emit es))[i]? =
        some (.fault l v) := hi
    obtain ⟨hk, hstep⟩ := AB.reading_at hR
    have hrstep := readStep_fault_inv hstep.symm
    have hall : AllowedStepInout (emitted CEv.emit es)[i] :=
      hallowed _ (List.mem_of_getElem? (List.getElem?_eq_getElem hk))
    exact (allowed_ne_fault hall hrstep).elim
  · intro i c base size gen owner label kind purpose dur ly shp hi _
    have hR : (AB.readRun (M.start txt) [] (emitted CEv.emit es))[i]? =
        some (.alloc c base size gen owner label kind purpose dur ly shp) := hi
    obtain ⟨hk, hstep⟩ := AB.reading_at hR
    obtain ⟨label', kind', layout, exec, _, hrstep, -⟩ := AB.readStep_alloc_inv hstep.symm
    have hall : AllowedStepInout (emitted CEv.emit es)[i] :=
      hallowed _ (List.mem_of_getElem? (List.getElem?_eq_getElem hk))
    exact (allowed_ne_alloc hall hrstep).elim

/-- The A-to-B bridge conjunct at `p_inout`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_inout_execsAB {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_inout h → ∀ x, M.execsA p_inout h x → M.execsB p_inout h x :=
  k3m1_inoutFam_execsAB (inoutFacts_p_inout hE)

end Gabbro.Core.Goal.M1.Inout
