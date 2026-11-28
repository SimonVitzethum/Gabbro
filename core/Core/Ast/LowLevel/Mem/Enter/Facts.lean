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
      (∃ request saved resume reason, w = .inr (.exit request saved) ∧
        launch.entry.perform k.plattform.ziel request = .exit resume reason ∧
        launch.cpu.SavedImage saved ∧ trace.speicher = [] ∧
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
      | @exit request saved resume reason exits image =>
        have frame : (launch.save s c vmId saved reason).graph = s.graph := rfl
        obtain ⟨outside, events, next⟩ := guestInternalExact frame execute
        exact ⟨outside, launch, bound, Or.inr (Or.inr ⟨_, _, _, _, rfl, exits, image, events, next⟩)⟩

/-- Each machine decision uses the rule of the bound catalogue unit. The machine's
    executable guard reads the loader's catalogue and support predicate. -/
def GuestEnterRowAussage : Prop :=
  ∀ {k h unit s c vmId cpuId launch},
    Hardware k h → VirtUnitAussage k h unit →
    (s.lokal c).deviceCatalogue = some k →
    (s.lokal c).virtHost = some (launch.core, MemVirtHost.ofUnit h unit) →
    guestMachineLaunch k.plattform.ziel s c vmId cpuId = some launch →
    ∀ request, BoundVirtStep h unit s c launch.core launch.vm.space launch.vm.config request
      (launch.entry.perform k.plattform.ziel request)

theorem guestEnterRow : GuestEnterRowAussage := by
  intro k h unit s c vmId cpuId launch hardware row catalogue host selected request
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

end Gabbro.Core.Ast.LowLevel
