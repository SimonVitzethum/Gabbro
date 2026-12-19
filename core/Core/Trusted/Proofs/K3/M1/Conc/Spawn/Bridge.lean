module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.GuaranteesMainA
public import Core.Trusted.Proofs.K3.B.BridgeB

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The A-to-B bridge at `p_spawnjoin` (assignment K3-W6): every run of A at `p_spawnjoin`, read
  event by event, is an execution of B. The generic bridge `aRunsAreBExecutions` gives
  `ExecutionOf` from the A guarantees (`k3m1_spawnjoin_aGuarantees`); the four extra clauses of
  `execsB` are discharged from the A classification (`sj_a_class_of`): a read answer is a receive
  step of context `0` or `1` at label `0` (the label its text declares) with a word payload, and
  no access, fault or allocation step occurs.
-/

/-- An allowed step at `p_spawnjoin` is no fault. -/
theorem sj_allowed_ne_fault {r : Step} (hr : SjAllowedStep r) {l v : Nat} :
    r ≠ .fault l v := by
  rcases hr with rfl | rfl | rfl | ⟨_shp, rfl⟩ | ⟨c₁, d₁, rd, rfl, -⟩ | ⟨c₁, cell, w, rfl, -⟩ |
    ⟨c₁, m, rfl, -, -, -⟩ | rfl | ⟨l₁, rfl⟩ | ⟨c₁, pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step at `p_spawnjoin` is no allocation. -/
theorem sj_allowed_ne_alloc {r : Step} (hr : SjAllowedStep r) {c : Ctx} {base size purpose dur :
    Nat} {label : Label} {kind : Kind} {layout : Nat → Option (Nat × Nat)} {exec : Bool} {shp : Nat} :
    r ≠ .alloc c base size label kind purpose dur layout exec shp := by
  rcases hr with rfl | rfl | rfl | ⟨_shp, rfl⟩ | ⟨c₁, d₁, rd, rfl, -⟩ | ⟨c₁, cell, w, rfl, -⟩ |
    ⟨c₁, m, rfl, -, -, -⟩ | rfl | ⟨l₁, rfl⟩ | ⟨c₁, pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- The labels `p_spawnjoin` declares are all `0`. -/
theorem sj_labelOfText : ∀ q, labelOfText p_spawnjoin q = 0 := by
  intro q
  simp only [p_spawnjoin, labelOfText_printTextOf pSpawnJoin_declPrintable pSpawnJoin_textOk
    pSpawnJoin_ne]
  simp only [pSpawnJoinD]
  rfl

/-- The A-to-B bridge conjunct at `p_spawnjoin` under an elaboration pinning. -/
theorem k3m1_spawnjoin_execsAB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_spawnjoin h) : ∀ x, M.execsA p_spawnjoin h x →
      M.execsB p_spawnjoin h x := by
  intro x hx
  obtain ⟨es, u, hr, hxeq⟩ := hx
  subst hxeq
  obtain ⟨hfaults, hcpu⟩ := pSpawnJoin_rowsHold_faultfree hE hrows
  have hag : RunGuarantees (M.decl p_spawnjoin) (M.start p_spawnjoin) (emitted CEv.emit es) h :=
    (k3m1_spawnjoin_aGuarantees hE hrows hfaults hcpu hr).1
  have hexec : ExecutionOf (M.code p_spawnjoin) h (M.decl p_spawnjoin).outside
      (M.decl p_spawnjoin).device (M.decl p_spawnjoin).clearance (M.initDom p_spawnjoin) (Execution.ofList
        (AB.readRun (M.start p_spawnjoin) [] (emitted CEv.emit es)) (M.initDom p_spawnjoin)
        (durableOfText p_spawnjoin)) :=
    AB.aRunsAreBExecutions (M.code p_spawnjoin) (M.decl p_spawnjoin) h (M.initDom p_spawnjoin)
      (durableOfText p_spawnjoin) es u hr hag
  obtain ⟨-, -, hallowed⟩ := sj_a_class_of hE hrows hr
  refine ⟨hexec, rfl, ?_, ?_, ?_, ?_⟩
  · intro i c m hi
    have hR : (AB.readRun (M.start p_spawnjoin) [] (emitted CEv.emit es))[i]? =
        some (.recv c m) := hi
    obtain ⟨hk, hstep⟩ := AB.reading_at hR
    obtain ⟨m', hrstep, hm⟩ := AB.readStep_recv_inv hstep.symm
    have hall : SjAllowedStep (emitted CEv.emit es)[i] :=
      hallowed _ (List.mem_of_getElem? (List.getElem?_eq_getElem hk))
    subst hm
    rcases hall with heq | heq | heq | ⟨_shp, heq⟩ | ⟨c₁, dd, rd, heq, -⟩ | ⟨c₁, cell, w, heq, -⟩ |
      ⟨c₁, mm, heq, -, hl, hp⟩ | heq | ⟨l, heq⟩ | ⟨c₁, pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨cell, w, heq⟩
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
      refine ⟨?_, hp⟩
      show m'.label = labelOfText p_spawnjoin m'.qid
      rw [hl]
      exact (sj_labelOfText _).symm
    · rw [hrstep] at heq
      cases heq
    · rw [hrstep] at heq
      cases heq
    · rw [hrstep] at heq
      cases heq
    · rw [hrstep] at heq
      cases heq
  · intro i hh e a d hi _
    have hR : (AB.readRun (M.start p_spawnjoin) [] (emitted CEv.emit es))[i]? =
        some (.access hh e a d) := hi
    obtain ⟨hk, hstep⟩ := AB.reading_at hR
    obtain ⟨c', via, ev, authBy, hrstep, -⟩ := AB.readStep_access_inv hstep.symm
    have hall : SjAllowedStep (emitted CEv.emit es)[i] :=
      hallowed _ (List.mem_of_getElem? (List.getElem?_eq_getElem hk))
    exact (sj_allowed_ne_access hall hrstep).elim
  · intro i l v hi
    have hR : (AB.readRun (M.start p_spawnjoin) [] (emitted CEv.emit es))[i]? =
        some (.fault l v) := hi
    obtain ⟨hk, hstep⟩ := AB.reading_at hR
    have hrstep := readStep_fault_inv hstep.symm
    have hall : SjAllowedStep (emitted CEv.emit es)[i] :=
      hallowed _ (List.mem_of_getElem? (List.getElem?_eq_getElem hk))
    exact (sj_allowed_ne_fault hall hrstep).elim
  · intro i c base size gen owner label kind purpose dur ly shp hi _
    have hR : (AB.readRun (M.start p_spawnjoin) [] (emitted CEv.emit es))[i]? =
        some (.alloc c base size gen owner label kind purpose dur ly shp) := hi
    obtain ⟨hk, hstep⟩ := AB.reading_at hR
    obtain ⟨label', kind', layout, exec, _, hrstep, -⟩ := AB.readStep_alloc_inv hstep.symm
    have hall : SjAllowedStep (emitted CEv.emit es)[i] :=
      hallowed _ (List.mem_of_getElem? (List.getElem?_eq_getElem hk))
    exact (sj_allowed_ne_alloc hall hrstep).elim

end Gabbro.Core.Goal.M1
