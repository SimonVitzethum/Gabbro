module

public import Core.Ast.LowLevel.Mem.VirtObligations
public import Core.Ast.LowLevel.Mem.Proofs.VirtEntry

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Text Katalog Maschine

theorem vmNewOrigin : VmNewOriginAussage := by
  intro form k scope tree slot clauses resolved
  cases tree
  case vmNew name source =>
    simp only [elaborateMemIn, elaborateMemAt, elaborateMem] at resolved
    split at resolved
    · rename_i valid
      obtain ⟨index, found, equal⟩ := Option.map_eq_some_iff.mp resolved
      cases equal
      exact ⟨name, HEq.rfl, found, valid⟩
    · cases resolved
  case mapSpace space address frames rights kind =>
    cases kind <;> simp only [elaborateMemIn, elaborateMemAt] at resolved
    all_goals
      first
      | (split at resolved <;> simp only [elaborateMem, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, reduceCtorEq, and_false,
          exists_false] at resolved)
      | simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq, reduceCtorEq, and_false, exists_false, ite_eq_right_iff] at resolved
  all_goals
    simp only [elaborateMemIn, elaborateMemAt, elaborateMem, Option.map_eq_some_iff,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      reduceCtorEq, and_false, exists_false] at resolved

theorem vmNewMeaning : VmNewMeaningAussage := by
  intro z s c slot clauses next
  change evaluateVmNew z s c slot clauses = some next ↔ _
  constructor
  · intro eval
    unfold evaluateVmNew at eval
    split at eval
    · rename_i ready
      cases host : (s.lokal c).virtHost with
      | none => simp only [MemFrame.virtCoreReady, host, Option.any_none, Bool.false_eq_true] at ready
      | some binding =>
        obtain ⟨core, unit⟩ := binding
        simp only [MemFrame.virtCoreReady, host, Option.any_some, decide_eq_true_eq] at ready
        cases found : (s.lokal c).spaces[slot]? with
        | none => simp only [found, Option.bind_eq_bind, Option.bind_none] at eval; cases eval
        | some space =>
          simp only [found, Option.bind_eq_bind, Option.bind_some] at eval
          split at eval
          · rename_i table
            exact ⟨core, unit, space, host, ready.1, ready.2, found, table.1, table.2,
              (Option.some.inj eval).symm⟩
          · cases eval
    · cases eval
  · rintro ⟨core, host, space, binding, running, privilege, found, table, clausesOk, rfl⟩
    have ready : MemFrame.virtCoreReady s c = true := by
      simp only [MemFrame.virtCoreReady, binding, Option.any_some, decide_eq_true_eq, running, privilege,
        and_self]
    simp only [evaluateVmNew, ready, if_true, found, Option.bind_eq_bind, Option.bind_some,
      if_pos (And.intro table clausesOk)]

private theorem memBoot_virtBinding {k code start host s}
    (reachable : (memProgram k code host).system.ImplErreichbar
      (I.startzustand (memProgram k code host) start).2 s) :
    (s.lokal entryContext).deviceCatalogue = some k ∧
    (s.lokal entryContext).virtHost = host.bind (fun unit => (start.assignment 0).map (·, unit)) ∧
    s.kerne = (I.startzustand (memProgram k code host) start).2.kerne := by
  induction reachable with
  | start => exact ⟨rfl, rfl, rfl⟩
  | @schritt previous _ c w plans _ step ih =>
    obtain ⟨op, _, frame, _, _, rfl⟩ := step
    have loader := op.interior_loader frame c entryContext previous
    exact ⟨loader.1.trans ih.1, loader.2.2.trans ih.2.1,
      (op.interior_kerne frame c previous).trans ih.2.2⟩

theorem vmNewRun : VmNewRunAussage := by
  intro k h unit code start hw t s next trace slot clauses E c config hardware row reachable head step
  obtain ⟨op, frame, head', evaluated, _, successor⟩ := memKontextSchrittGenau step
  cases Option.some.inj (head'.symm.trans head)
  obtain ⟨core, host, space, binding, running, privilege, found, table, _, made⟩ :=
    (vmNewMeaning _ _ _ _ _ _).mp evaluated
  obtain ⟨catalogue, boundAtBoot, cores⟩ := memBoot_virtBinding reachable
  change (s.lokal c).deviceCatalogue = some k at catalogue
  have assigned : start.assignment 0 = some core := by
    rw [binding] at boundAtBoot
    cases assigned : start.assignment 0 with
    | none =>
      simp only [assigned, Option.bind_eq_bind, Option.bind_some, Option.map_none] at boundAtBoot
      cases boundAtBoot
    | some other =>
      simp only [assigned, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at boundAtBoot
      rw [boundAtBoot.1]
  have choice : hw.gelegenheit t core := by
    cases step with
    | kontext _ ready _ _ =>
      obtain ⟨scheduled, offered, dispatch, _⟩ := ready
      rw [cores] at dispatch
      change (if some scheduled = start.assignment 0 then some c else none) = some c at dispatch
      split at dispatch
      · rename_i designated
        cases Option.some.inj (designated.trans assigned)
        exact offered
      · cases dispatch
  have hostIsRow : host = MemVirtHost.ofUnit h unit := by
    rw [binding, assigned] at boundAtBoot
    exact congrArg Prod.snd (Option.some.inj boundAtBoot)
  have ready : stageTwoReady h.ziel s c core slot space := by
    rw [hardware.ziel]
    exact ⟨running, table⟩
  let entry : VirtEntry := ⟨core, config, space.tabellen, space.abbildung, (s.lokal c).pc + 1⟩
  have bound := (stageTwoBinding _ _ _ _ _ _ entry).mpr ⟨space, found, ready, rfl⟩
  have supported : (s.lokal c).virtSupported k.plattform.ziel config = true ↔
      k.enthaelt .virtUnit ∧ core < h.kernzahl ∧ unit.supports core config = true := by
    simp only [MemFrame.virtSupported, binding, Option.any_some, catalogue, hostIsRow, MemVirtHost.ofUnit,
      Bool.and_eq_true, decide_eq_true_eq, true_and, eq_self] <;> exact and_assoc
  refine ⟨core, entry, assigned, choice, privilege, bound, ?_⟩
  rw [successor, made]
  simp only [MemInstruction.successor, MemInstruction.interior, MemFrame.advance, Function.update_self]
  unfold MemFrame.vmCreation
  split
  · rename_i enabled
    obtain ⟨selected, live, available⟩ := supported.mp enabled
    exact Or.inl ⟨rfl, rfl, fun request => (row entry request _).mpr ⟨selected, live, available,
      entry.perform_permitted h.ziel request⟩⟩
  · rename_i disabled
    refine Or.inr ⟨rfl, rfl, ?_⟩
    intro request outcome action
    obtain ⟨selected, live, available, _⟩ := (row entry request outcome).mp action
    exact disabled (supported.mpr ⟨selected, live, available⟩)

end Gabbro.Core.Ast.LowLevel
