module

public import Core.Trusted.Proofs.K3.M1.Inout2.MemGuaranteesA
public import Core.Trusted.Proofs.K3.M1.Inout.BridgeB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The bridge from A to B for `p_mem` (assignment K3-W2b): every run of A, read event
  by event, is an execution of B. The generic bridge `aRunsAreBExecutions` gives
  `ExecutionOf` from the A guarantees (`k3m1_memFam_aGuarantees`); the extra clauses
  of `execsB` read the A classification: a read answer is a receive of context `0`
  at label `0` with a word payload, an access is by context `0` (not outside), no
  fault step occurs, and the allocation is by context `0` (not outside).
-/

/-- An allowed step is no fault. -/
theorem allowed_ne_fault_mem {r : Step} (hr : AllowedStepMem r) {l v : Nat} :
    r ≠ .fault l v := by
  rcases hr with ⟨b, d, shp, rfl, -⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, d, rf, rfl⟩ |
    ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨m, rfl, -, -⟩ | rfl | ⟨l0, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨l', rfl⟩ <;> intro h <;> cases h

/-- The A-to-B bridge conjunct for `p_mem`: every A run is a B execution. -/
theorem k3m1_memFam_execsAB {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) :
    ∀ h, M.rowsHold txt h → ∀ x, M.execsA txt h x → M.execsB txt h x := by
  intro h hrows x hx
  obtain ⟨es, u, hr, hxeq⟩ := hx
  subst hxeq
  obtain ⟨hfaults, hcpu⟩ := F.rowsFF h hrows
  have hag : RunGuarantees (M.decl txt) (M.start txt) (emitted CEv.emit es) h :=
    (k3m1_memFam_aGuarantees F h hrows hfaults hcpu hr).1
  have hexec : ExecutionOf (M.code txt) h (M.decl txt).outside (M.decl txt).device
      (M.decl txt).clearance (M.initDom txt) (Execution.ofList
        (AB.readRun (M.start txt) [] (emitted CEv.emit es)) (M.initDom txt)
        (durableOfText txt)) :=
    AB.aRunsAreBExecutions (M.code txt) (M.decl txt) h (M.initDom txt)
      (durableOfText txt) es u hr hag
  obtain ⟨-, -, hallowed⟩ := a_class_mem F hfaults hcpu (memInv_init F) hr
  refine ⟨hexec, rfl, ?_, ?_, ?_, ?_⟩
  · intro i c m hi
    have hR : (AB.readRun (M.start txt) [] (emitted CEv.emit es))[i]? =
        some (.recv c m) := hi
    obtain ⟨hk, hstep⟩ := AB.reading_at hR
    obtain ⟨m', hrstep, hm⟩ := AB.readStep_recv_inv hstep.symm
    have hall : AllowedStepMem (emitted CEv.emit es)[i] :=
      hallowed _ (List.mem_of_getElem? (List.getElem?_eq_getElem hk))
    subst hm
    rcases hall with ⟨b, d, shp, heq, -⟩ | ⟨b, g, d, heq⟩ | ⟨b, g, d, rf, heq⟩ |
      ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m'', heq, hl, hpl⟩ | heq |
      ⟨l, heq⟩ | ⟨pc, n, cell, w, sc, ds, heq⟩ | ⟨cell, w, heq⟩ | ⟨d, heq⟩ | ⟨l', heq⟩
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
    · rw [hrstep] at heq
      cases heq
  · intro i hh e a d hi hout
    have hR : (AB.readRun (M.start txt) [] (emitted CEv.emit es))[i]? =
        some (.access hh e a d) := hi
    obtain ⟨hk, hstep⟩ := AB.reading_at hR
    obtain ⟨c', via, ev, authBy, hrstep, hev⟩ := AB.readStep_access_inv hstep.symm
    have hall : AllowedStepMem (emitted CEv.emit es)[i] :=
      hallowed _ (List.mem_of_getElem? (List.getElem?_eq_getElem hk))
    rw [hrstep] at hall
    have hctx : ev.ctx = 0 := (allowed_access_ctx_mem hall).2
    rw [hev] at hout
    change (M.decl txt).outside ev.ctx = true at hout
    rw [hctx, F.outsideF 0] at hout
    cases hout
  · intro i l v hi
    have hR : (AB.readRun (M.start txt) [] (emitted CEv.emit es))[i]? =
        some (.fault l v) := hi
    obtain ⟨hk, hstep⟩ := AB.reading_at hR
    have hrstep := readStep_fault_inv hstep.symm
    have hall : AllowedStepMem (emitted CEv.emit es)[i] :=
      hallowed _ (List.mem_of_getElem? (List.getElem?_eq_getElem hk))
    exact (allowed_ne_fault_mem hall hrstep).elim
  · intro i c base size gen owner label kind purpose dur ly shp hi hout
    have hR : (AB.readRun (M.start txt) [] (emitted CEv.emit es))[i]? =
        some (.alloc c base size gen owner label kind purpose dur ly shp) := hi
    obtain ⟨hk, hstep⟩ := AB.reading_at hR
    obtain ⟨label', kind', layout, exec, _, hrstep, -⟩ := AB.readStep_alloc_inv hstep.symm
    have hall : AllowedStepMem (emitted CEv.emit es)[i] :=
      hallowed _ (List.mem_of_getElem? (List.getElem?_eq_getElem hk))
    rw [hrstep] at hall
    rcases hall with ⟨b, d, shp, heq, -⟩ | ⟨b, g, d, heq⟩ | ⟨b, g, d, rf, heq⟩ |
      ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq | ⟨m'', heq, -, -⟩ | heq |
      ⟨l, heq⟩ | ⟨pc, n, cell, w, sc, ds, heq⟩ | ⟨cell, w, heq⟩ | ⟨d, heq⟩ | ⟨l', heq⟩
    · cases heq
      rw [F.outsideF 0] at hout
      cases hout
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq

/-- The A-to-B bridge conjunct at `p_mem`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_mem_execsAB {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_mem h → ∀ x, M.execsA p_mem h x → M.execsB p_mem h x :=
  k3m1_memFam_execsAB (memFacts_p_mem hE)

end Gabbro.Core.Goal.M1.Inout
