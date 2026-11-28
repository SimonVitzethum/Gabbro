module

public import Core.Ast.LowLevel.Mem.Enter.Program

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Speicher

def GuestEnterPreservationAussage : Prop :=
  ∀ k code host vmId cpuId,
    let E := guestProgram k code host
    let op : GuestProgramInstruction := .inr (.enterVm vmId cpuId)
    I.RegelAbgleich E op ∧ I.RegelKomponierbar E.einrichtung E.system op

theorem guestEnterPreservation : GuestEnterPreservationAussage := by
  intro k code host vmId cpuId
  constructor
  · intro hw t c w s u next ideal p trace related normal ready head step execute
    have same : s = ideal := by
      have localEq : s.lokal = ideal.lokal := related.2
      have shared := related.1
      change { s with lokal := ideal.lokal } = ideal at shared
      rwa [← localEq] at shared
    subst ideal
    exact Or.inl ⟨next, .kontext normal ready ⟨_, head, step⟩ execute,
      I.ProtokollBezug.refl _, rfl⟩
  · intro t s c w plans u head graph step
    cases w with
    | inl _ => exact False.elim step
    | inr choice =>
      obtain ⟨launch, plan, ready, eq, action⟩ :=
        (show guestMachineStep k.plattform.ziel vmId cpuId c s choice plans u from step)
      obtain ⟨trace, next, execute⟩ := action.execute t
      exact ⟨plan, trace, next, eq, execute⟩

/-- A composed entry step takes exactly one of the bound guest decisions. Non-exits
    preserve the continuation. An exit advances it and records the catalogue's reason. -/
def GuestEnterFrameAussage : Prop :=
  ∀ {k code host vmId cpuId hw t s next c w trace},
    let E := guestProgram k code host
    E.system.kopf s c = some (.inr (.enterVm vmId cpuId)) →
    ImplSchritt E.einrichtung E.system k hw t s (.kontext c w, trace) next →
    trace.aussen = [] ∧
    ∃ launch, guestMachineLaunch k.plattform.ziel s c vmId cpuId = some launch ∧
      ((∃ address access location physical generation,
        w = .inr (.byte address access location) ∧
        launch.entry.perform k.plattform.ziel (.memory address access.right) =
          .translated physical generation ∧
        GuestMachineByteRight s c access physical location ∧
        Speicherfolge s.initial (.kontext c) s.graph [access.label location] trace.speicher next.graph ∧
        next = { bookGuestByte s c location with graph := next.graph }) ∨
      (∃ request, w = .inr (.proceed request) ∧
        launch.entry.perform k.plattform.ziel request = .proceed ∧
        trace.speicher = [] ∧ next = s) ∨
      (∃ request saved resume reason, w = .inr (.exit request reason saved) ∧
        launch.entry.permits k.plattform.ziel request (.exit resume reason) ∧
        reason.WordSized ∧ launch.cpu.SavedImage saved ∧ trace.speicher = [] ∧
        next = launch.save s c vmId saved reason))

private theorem guestInternalExact {t c s u trace next} (frame : u.graph = s.graph)
    (execute : FuehrtSchrittAus guestMachineSetup t c s u plan trace next) :
    trace.aussen = [] ∧ trace.speicher = [] ∧ next = u := by
  obtain ⟨_, _, _, _, action, memory, eq⟩ := execute
  generalize trace.aussen = events at action memory
  cases action with
  | intern =>
    change Speicherfolge s.initial (.kontext c) s.graph [] trace.speicher next.graph at memory
    have empty {events graph}
        (follow : Speicherfolge s.initial (.kontext c) s.graph [] events graph) :
        events = [] ∧ graph = s.graph := by
      cases follow
      exact ⟨rfl, rfl⟩
    have same := empty memory
    refine ⟨rfl, same.1, ?_⟩
    rw [eq, same.2, ← frame]

theorem guestEnterFrame : GuestEnterFrameAussage := by
  intro k code host vmId cpuId hw t s next c w trace E head step
  cases step with
  | kontext normal ready rule execute =>
    obtain ⟨op, actual, impl⟩ := rule
    have same := Option.some.inj (actual.symm.trans head)
    subst op
    cases w with
    | inl _ => exact False.elim impl
    | inr choice =>
      obtain ⟨launch, p, bound, eq, action⟩ :=
        (show guestMachineStep k.plattform.ziel vmId cpuId c s choice [_] _ from impl)
      cases (List.cons.inj eq).1
      cases action with
      | byte translation right _ =>
        obtain ⟨_, outside, next, memory⟩ := GuestByteAccess.executeWith_iff.mp execute
        exact ⟨outside, launch, bound, Or.inl ⟨_, _, _, _, _, rfl, translation, right, memory, next⟩⟩
      | proceed continues =>
        obtain ⟨outside, events, next⟩ := guestInternalExact rfl execute
        exact ⟨outside, launch, bound, Or.inr (Or.inl ⟨_, rfl, continues, events, next⟩)⟩
      | @exit request reason saved exits sized image =>
        have frame : (launch.save s c vmId saved reason).graph = s.graph := rfl
        obtain ⟨outside, events, next⟩ := guestInternalExact frame execute
        exact ⟨outside, launch, bound, Or.inr (Or.inr ⟨_, _, _, _, rfl, exits, sized, image, events, next⟩)⟩

/-- Each machine decision uses the rule of the bound catalogue unit. The machine's
    executable guard reads the loader's catalogue and support predicate. -/
def GuestEnterRowAussage : Prop :=
  ∀ {k h unit s c vmId cpuId launch},
    Hardware k h → VirtUnitAussage k h unit →
    (s.lokal c).deviceCatalogue = some k →
    (s.lokal c).virtHost = some (launch.core, MemVirtHost.ofUnit h unit) →
    guestMachineLaunch k.plattform.ziel s c vmId cpuId = some launch →
    ∀ request result, launch.entry.permits k.plattform.ziel request result →
      BoundVirtStep h unit s c launch.core launch.vm.space launch.vm.config request result

theorem guestEnterRow : GuestEnterRowAussage := by
  intro k h unit s c vmId cpuId launch hardware row catalogue host selected request result permitted
  obtain ⟨_, _, _, _, _, _, supported, _, _, _, binding⟩ := guestMachineLaunch_exact.mp selected
  simp only [MemFrame.virtSupported, host, Option.any_some, catalogue, MemVirtHost.ofUnit] at supported
  obtain ⟨both, usable⟩ := Bool.and_eq_true_iff.mp supported
  obtain ⟨enabled, core⟩ := Bool.and_eq_true_iff.mp both
  have bound : bindVirtEntry h.ziel s c launch.core launch.vm.space launch.vm.config =
      some launch.entry := by
    rw [hardware.ziel]
    exact binding
  obtain ⟨table, _, _, entry⟩ := (stageTwoBinding _ _ _ _ _ _ _).mp bound
  refine ⟨launch.entry, bound, (row _ _ _).mpr ⟨(decide_eq_true_eq.mp enabled).2, ?_, ?_, ?_⟩⟩
  · rw [entry]
    exact decide_eq_true_eq.mp core
  · rw [entry]
    exact usable
  · rw [hardware.ziel]
    exact permitted

/-- The completed entry exposes the neutral value selected by the catalogue and resumes
    the host at its original continuation with precisely the selected vCPU saved. -/
def GuestExitReturnAussage : Prop :=
  ∀ {k code host vmId cpuId hw t s next c request reported saved trace},
    let E := guestProgram k code host
    E.system.kopf s c = some (.inr (.enterVm vmId cpuId)) →
    ImplSchritt E.einrichtung E.system k hw t s
      (.kontext c (.inr (.exit request reported saved)), trace) next →
    ∃ launch resume reason,
      guestMachineLaunch k.plattform.ziel s c vmId cpuId = some launch ∧
      reason = reported ∧ launch.entry.permits k.plattform.ziel request (.exit resume reason) ∧ reason.WordSized ∧
      resume = (s.lokal c).pc + 1 ∧ launch.cpu.SavedImage saved ∧
      trace = ⟨[], []⟩ ∧
      next = { s with lokal := Function.update s.lokal c { s.lokal c with
        pc := resume
        vms := (s.lokal c).vms.set vmId
          { launch.vm with vcpus := launch.vm.vcpus.set launch.index saved }
        result := some (.vmExit reason) } } ∧
      ∃ vm, (next.lokal c).vms[vmId]? = some vm ∧ vm.vcpus[launch.index]? = some saved

theorem guestExitReturn : GuestExitReturnAussage := by
  intro k code host vmId cpuId hw t s next c request reported saved trace E head step
  obtain ⟨outside, launch, launchReady, actions⟩ := guestEnterFrame head step
  rcases actions with ⟨_, _, _, _, _, impossible, _⟩ |
    ⟨_, impossible, _⟩ | ⟨req, image, resume, reason, choice, exits, sized, stored, empty, rfl⟩
  · cases impossible
  · cases impossible
  · obtain ⟨rfl, rfl, rfl⟩ := GuestDecision.exit.inj (Sum.inr.inj choice)
    obtain ⟨_, _, vmFound, _, cpuFound, _, _, _, _, _, binding⟩ :=
      guestMachineLaunch_exact.mp launchReady
    obtain ⟨_, _, _, entry⟩ := (stageTwoBinding _ _ _ _ _ _ _).mp binding
    have savedPc : resume = (s.lokal c).pc + 1 := (VirtEntry.permits_exit_resume exits).trans
      (congrArg VirtEntry.resumePc entry)
    have traceEq : trace = ⟨[], []⟩ := by
      cases trace
      simp only [SchrittSpur.mk.injEq]
      exact ⟨empty, outside⟩
    refine ⟨launch, resume, _, launchReady, rfl, exits, sized, savedPc, stored, traceEq, ?_, ?_⟩
    · rw [savedPc]
      rfl
    · simp only [GuestVcpuLaunch.save, Function.update_self]
      exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.mp vmFound).1,
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp cpuFound).1⟩

end Gabbro.Core.Ast.LowLevel
