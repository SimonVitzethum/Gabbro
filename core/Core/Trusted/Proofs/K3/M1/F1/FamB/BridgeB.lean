module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.GuaranteesA
public import Core.Trusted.Proofs.AB.Agree.All
public import Core.Trusted.Proofs.AB.Runtime.Reads
public import Core.Trusted.Proofs.AB.Runtime.Alloc

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The bridge from A to B at a family program (assignment K3-W1b): every run of A, read
  event by event, is an execution of B.
-/


/-- An allowed step that is a fault carries a word value. -/
theorem f1_allowed_fault_payload {lbl ch : Nat} {qlab : Nat → Nat} {r : Step}
    (hr : f1AllowedStep lbl ch qlab r) {l v : Nat} (h : r = .fault l v) : v < 2 ^ 64 := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l0, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l0, v0, rfl, hv⟩ <;> cases h
  exact hv

/-- An allowed step is no allocation. -/
theorem f1_allowed_ne_alloc {lbl ch : Nat} {qlab : Nat → Nat} {r : Step}
    (hr : f1AllowedStep lbl ch qlab r) {c : Ctx} {base size purpose dur : Nat}
    {label : Label} {kind : Kind} {layout : Nat → Option (Nat × Nat)} {exec : Bool} {shp : Nat} :
    r ≠ .alloc c base size label kind purpose dur layout exec shp := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, v, rfl, -⟩ <;> intro h <;> cases h

/-- A step read as a fault is a fault step. -/
theorem readStep_fault_inv {s : State} {evs : List Ev} {r : Step} {l v : Nat}
    (h : AB.readStep s evs r = .fault l v) : r = .fault l v := by
  cases r with
  | fault l' v' =>
    simp only [AB.readStep] at h
    cases h
    rfl
  | _ => cases h

/-- The A-to-B bridge conjunct of `GabbroGoal` (LegsGoal:33) at a family program: every
    A run is a B execution. The generic bridge `aRunsAreBExecutions` gives `ExecutionOf`
    from the A guarantees (`f1_aGuarantees`); the four extra clauses of `execsB` are
    discharged from the A classification (`f1_a_class`): a read answer is a receive step of
    context `0` at the declared label with a word payload, a read fault carries a word
    value, and no access or allocation step occurs. -/
theorem f1_execsAB {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    (hproto : ∀ ch, (M.decl p).protocol ch = none)
    (hreach : ∀ c, (M.decl p).reach c = none)
    (hbudget : ∀ d, (M.decl p).budget d = none)
    (hmem : ∀ d, (M.decl p).memLimit d = none)
    (hhold : ∀ l, (M.decl p).holdLimit l = none)
    (hrecover : ∀ w, (M.decl p).recover w = true)
    (hdomains : ∀ c, domainsOfText p c = 0) (hdurable : durableOfText p = none)
    (hndf : Flows lbl ch) {h : Hw} (hc : h.cpuFaults = false)
    {x : Execution} (hx : M.execsA p h x) : M.execsB p h x := by
  obtain ⟨es, u, hr, hxeq⟩ := hx
  subst hxeq
  have hag : RunGuarantees (M.decl p) (M.start p) (emitted CEv.emit es) h :=
    (f1_aGuarantees hInstr hentry hout hqlab hproto hreach hbudget hmem hhold hrecover hdomains
      hdurable hndf hc hr).1
  have hexec : ExecutionOf (M.code p) h (M.decl p).outside (M.decl p).device
      (M.decl p).clearance (M.initDom p) (Execution.ofList
        (AB.readRun (M.start p) [] (emitted CEv.emit es)) (M.initDom p)
        (durableOfText p)) :=
    AB.aRunsAreBExecutions (M.code p) (M.decl p) h (M.initDom p) (durableOfText p) es u
      hr hag
  obtain ⟨-, -, hallowed⟩ :=
    f1_a_class hc hInstr hentry hout hqlab (f1AInv_init hentry hdomains hdurable) hr
  refine ⟨hexec, rfl, ?_, ?_, ?_, ?_⟩
  · intro i c m hi
    have hR : (AB.readRun (M.start p) [] (emitted CEv.emit es))[i]? =
        some (.recv c m) := hi
    obtain ⟨hk, hstep⟩ := AB.reading_at hR
    obtain ⟨m', hrstep, hm⟩ := AB.readStep_recv_inv hstep.symm
    have hall : f1AllowedStep lbl ch qlab (emitted CEv.emit es)[i] :=
      hallowed _ (List.mem_of_getElem? (List.getElem?_eq_getElem hk))
    subst hm
    rcases hall with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m'', heq, hl, hpl⟩ | heq |
      ⟨l, heq⟩ | ⟨pc, n, cell, w, sc, ds, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, v, heq, -⟩
    · rw [hrstep] at heq
      cases heq
    · rw [hrstep] at heq
      cases heq
    · rw [hrstep] at heq
      cases heq
    · rw [hrstep] at heq
      cases heq
      refine ⟨?_, hpl⟩
      show m'.label = labelOfText p m'.qid
      rw [hl, hlabel]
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
    have hR : (AB.readRun (M.start p) [] (emitted CEv.emit es))[i]? =
        some (.access hh e a d) := hi
    obtain ⟨hk, hstep⟩ := AB.reading_at hR
    obtain ⟨c', via, ev, authBy, hrstep, -⟩ := AB.readStep_access_inv hstep.symm
    have hall : f1AllowedStep lbl ch qlab (emitted CEv.emit es)[i] :=
      hallowed _ (List.mem_of_getElem? (List.getElem?_eq_getElem hk))
    exact (allowed_ne_access hall hrstep).elim
  · intro i l v hi
    have hR : (AB.readRun (M.start p) [] (emitted CEv.emit es))[i]? =
        some (.fault l v) := hi
    obtain ⟨hk, hstep⟩ := AB.reading_at hR
    have hrstep := readStep_fault_inv hstep.symm
    have hall : f1AllowedStep lbl ch qlab (emitted CEv.emit es)[i] :=
      hallowed _ (List.mem_of_getElem? (List.getElem?_eq_getElem hk))
    exact f1_allowed_fault_payload hall hrstep
  · intro i c base size gen owner label kind purpose dur ly shp hi _
    have hR : (AB.readRun (M.start p) [] (emitted CEv.emit es))[i]? =
        some (.alloc c base size gen owner label kind purpose dur ly shp) := hi
    obtain ⟨hk, hstep⟩ := AB.reading_at hR
    obtain ⟨label', kind', layout, exec, _, hrstep, -⟩ := AB.readStep_alloc_inv hstep.symm
    have hall : f1AllowedStep lbl ch qlab (emitted CEv.emit es)[i] :=
      hallowed _ (List.mem_of_getElem? (List.getElem?_eq_getElem hk))
    exact (f1_allowed_ne_alloc hall hrstep).elim

end Gabbro.Core.Goal.M1.FamB
