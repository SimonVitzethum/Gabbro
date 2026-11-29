module

public import Core.Ast.LowLevel.Mem.Enter.Facts

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Speicher

private theorem nestedQuietExecution {s next : MemState} {t c}
    (frame : Zustandsrahmen s next) (graph : next.graph = s.graph) :
    FuehrtSchrittAus guestMachineSetup t c s next plan ⟨[], []⟩ next := by
  refine ⟨frame, fun _ absent => (List.not_mem_nil absent).elim, [], next, .intern, ?_, rfl⟩
  change Speicherfolge s.initial (.kontext c) s.graph [] [] next.graph
  rw [graph]
  exact .nil _

private theorem nestedByteExecution {s : MemState} {t c} {access : GuestByteAccess} {location}
    (frame : Zustandsrahmen s (bookGuestByte s c location))
    (recordable : ∃ events graph, Speicherfolge s.initial (.kontext c) s.graph [access.label location] events graph) :
    ∃ trace next, FuehrtSchrittAus guestMachineSetup t c s (bookGuestByte s c location)
      (access.plan location) trace next := by
  obtain ⟨events, graph, memory⟩ := recordable
  exact ⟨⟨events, []⟩, { bookGuestByte s c location with graph := graph },
    GuestByteAccess.executeWith_iff.mpr ⟨frame, rfl, rfl, memory⟩⟩

theorem NestedGuestAction.execute {z vm s c launch choice p interior}
    (action : NestedGuestAction z vm s c launch choice p interior) (t : Nat) :
    ∃ trace next, FuehrtSchrittAus guestMachineSetup t c s interior p trace next := by
  have frame := action.stateFrame
  have graph := action.graphEq
  cases action with
  | hypervisorByte _ _ _ recordable | guestByte _ _ _ recordable => exact nestedByteExecution frame recordable
  | control _ _ | guestFault _ _ _ | guestExit _ _ _ _ | hostFault _ _ _ _ | hostExit _ _ _ _ | proceed _ =>
    exact ⟨⟨[], []⟩, _, nestedQuietExecution frame graph⟩

theorem NestedGuestAction.executeQuiet {z vm s c launch choice p next t}
    (action : NestedGuestAction z vm s c launch choice p next) (silent : p = plan) :
    FuehrtSchrittAus guestMachineSetup t c s next p ⟨[], []⟩ next := by
  rw [silent]
  exact nestedQuietExecution action.stateFrame action.graphEq

def IsNestedVcpuInstruction : GuestInstruction → Prop
  | .createNestedVcpu .. | .enterNestedVm .. => True
  | _ => False

def NestedVcpuComposeAussage : Prop :=
  ∀ k code host i, IsNestedVcpuInstruction i →
    let E := guestProgram k code host
    let op : GuestProgramInstruction := .inr i
    I.RegelAbgleich E op ∧ I.RegelKomponierbar E.einrichtung E.system op

theorem nestedVcpuCompose : NestedVcpuComposeAussage := by
  intro k code host instruction nested
  constructor
  · intro hw t c w s u next ideal p trace related normal ready head step execute
    have localEq : s.lokal = ideal.lokal := related.2
    have shared := related.1
    change { s with lokal := ideal.lokal } = ideal at shared
    have same : s = ideal := by rwa [← localEq] at shared
    subst ideal
    have idealStep : ((guestProgram k code host).system.regel (.inr instruction)).ideal c s w [p] u := by
      cases instruction <;> exact step
    exact Or.inl ⟨next, .kontext normal ready ⟨_, head, idealStep⟩ execute,
      I.ProtokollBezug.refl _, rfl⟩
  · intro t s c w plans u head graph step
    cases instruction <;> try exact nested.elim
    case createNestedVcpu vm cpu pc width =>
      cases w with
      | inr _ => exact False.elim step
      | inl _ =>
        obtain ⟨frame, _, rfl, rfl⟩ :=
          (show createNestedVcpuStep k.plattform.ziel vm cpu pc width c s plans u from step)
        exact ⟨plan, ⟨[], []⟩, frame.advance c s, rfl,
          ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            fun _ absent => (List.not_mem_nil absent).elim, [], _, .intern, .nil _, rfl⟩⟩
    case enterNestedVm vm cpu =>
      cases w with
      | inl _ => exact False.elim step
      | inr decision =>
        cases decision <;> try exact False.elim step
        case nested choice =>
          obtain ⟨_, p, _, rfl, action⟩ := (show nestedGuestStep k.plattform.ziel vm cpu c s choice plans u from step)
          obtain ⟨trace, next, executed⟩ := action.execute t
          exact ⟨p, trace, next, rfl, executed⟩

/-- A child access commits only if the same right succeeds at both stages and the
    outer physical byte is held. The chosen byte is the actual memory-graph event. -/
def NestedGuestByteAussage : Prop :=
  ∀ {k code host vm cpu hw t s c address access location trace next},
    let E := guestProgram k code host
    E.system.kopf s c = some (.inr (.enterNestedVm vm cpu)) →
    ImplSchritt E.einrichtung E.system k hw t s
      (.kontext c (.inr (.nested (.guestByte address access location))), trace) next →
    ∃ (launch : NestedGuestLaunch) (child : NestedGuestCpu) (translation : NestedGuestTranslation),
      nestedGuestLaunch k.plattform.ziel s c vm cpu = some launch ∧ launch.control = .guest child ∧
      (child.table.entry launch.outer.entry).translated k.plattform.ziel address access.right =
        .ok (translation.intermediary, translation.innerGeneration) ∧
      launch.outer.entry.translated k.plattform.ziel translation.intermediary access.right =
        .ok (translation.physical, translation.outerGeneration) ∧
      GuestMachineByteRight s c access translation.physical location ∧ trace.aussen = [] ∧
      Speicherfolge s.initial (.kontext c) s.graph [access.label location] trace.speicher next.graph ∧
      next = { bookGuestByte s c location with graph := next.graph }

theorem nestedGuestByte : NestedGuestByteAussage := by
  intro k code host vm cpu hw t s c address access location trace next E head step
  cases step with
  | kontext _ _ rule execute =>
    obtain ⟨op, selected, checked⟩ := rule
    have same := Option.some.inj (selected.symm.trans head)
    subst op
    obtain ⟨launch, p, ready, plans, action⟩ := (show
      nestedGuestStep k.plattform.ziel vm cpu c s (.guestByte address access location) [_] _ from checked)
    cases List.singleton_inj.mp plans
    cases action with
    | guestByte childMode translated authority _ =>
      obtain ⟨_, outside, frame, memory⟩ := GuestByteAccess.executeWith_iff.mp execute
      obtain ⟨inner, outer⟩ := nestedGuestTranslation.mp translated
      exact ⟨launch, _, _, ready, childMode, inner, outer, authority, outside, memory, frame⟩

def NestedGuestHostReturnAussage : Prop :=
  ∀ {k code host vm cpu hw t s c request reason saved trace next},
    let E := guestProgram k code host
    E.system.kopf s c = some (.inr (.enterNestedVm vm cpu)) →
    ImplSchritt E.einrichtung E.system k hw t s
      (.kontext c (.inr (.nested (.hostExit request reason saved))), trace) next →
    ∃ launch,
      nestedGuestLaunch k.plattform.ziel s c vm cpu = some launch ∧
      launch.control.hostMayHandle request ∧
      launch.outer.entry.permits k.plattform.ziel request (.exit launch.outer.entry.resumePc reason) ∧
      launch.outer.cpu.SavedImage saved ∧ trace.aussen = [] ∧ trace.speicher = [] ∧
      next = launch.outer.save s c vm saved reason

theorem nestedGuestHostReturn : NestedGuestHostReturnAussage := by
  intro k code host vm cpu hw t s c request reason saved trace next E head step
  cases step with
  | kontext _ _ rule execute =>
    obtain ⟨op, selected, checked⟩ := rule
    have same := Option.some.inj (selected.symm.trans head)
    subst op
    obtain ⟨launch, p, ready, plans, action⟩ := (show
      nestedGuestStep k.plattform.ziel vm cpu c s (.hostExit request reason saved) [_] _ from checked)
    cases List.singleton_inj.mp plans
    have graph := action.graphEq
    cases action with
    | hostExit handled permits _ image =>
      obtain ⟨outside, memory, frame⟩ := guestInternalExact graph execute
      exact ⟨launch, ready, handled, permits, image, outside, memory, frame⟩

end Gabbro.Core.Ast.LowLevel
