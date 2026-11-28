module

public import Core.Ast.Semantik.Runtime.Faden.Async.PollJoin
public import Core.Ast.Declaration.AsyncExecutorSteps
public import Core.Ast.Semantik.Elaborierung

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine Katalog

/-- A Pending poll records the continuation and its live locals. A Ready
    poll takes its result from the child's designated temporary, if any. -/
inductive AsyncPollOutput where
  | pending (continuation : Nat) (mask : List Bool)
  | ready (resultSlot : Option Nat)

def AsyncPollOutput.result : AsyncPollOutput → AsyncPollResult
  | .pending .. => .pending
  | .ready _ => .ready

def AsyncPollOutput.tag : AsyncPollOutput → Int
  | .pending .. => 0
  | .ready _ => 1

def AsyncPollOutput.handoff (owner : Kontext) (frame : Rahmen) : AsyncPollOutput → AsyncPollHandoff
  | .pending _ mask => .pending owner mask
  | .ready slot => .ready owner (slot.bind frame.temp)

/-- The executor's worker number identifies a scheduling slot. Its concrete
    poll child is the context started by the owner for that particular poll. -/
structure AsyncPollReturnSite where
  owner : Kontext
  task : Nat
  worker : Nat
  child : Nat
  childSlot : Nat
  tagSlot : Nat
  output : AsyncPollOutput

def AsyncPollReturnSite.handoff (site : AsyncPollReturnSite) (s : Zustand) : AsyncPollHandoff :=
  site.output.handoff site.owner (s.lokal (.faden site.child))

def AsyncPollReturnSite.instruction (site : AsyncPollReturnSite) : Befehl :=
  .faden (.verbinde site.tagSlot site.childSlot (.int 0 1))

structure AsyncPollReturnSite.Enabled (site : AsyncPollReturnSite)
    (scheduler : AsyncExecutorState capacity) (s : Zustand) : Prop where
  reachable : AsyncExecutorReachable capacity scheduler
  worker : scheduler.worker site.worker = some site.task
  phase : ∃ notified, scheduler.phase site.task = .polling notified
  unlocked : ∀ lock, (s.sperren lock).besitzer ≠ some (.faden site.child)
  outputAvailable : match site.output with
    | .pending _ mask => mask.length = (s.lokal (.faden site.child)).lokale.length
    | .ready none => True
    | .ready (some slot) => ((s.lokal (.faden site.child)).temp slot).isSome = true
  joins : AsyncPollJoin s site.child site.childSlot site.output.tag (site.handoff s)

/-- Returning from a reachable poll frees the scheduling slot and transfers
    the payload's rights by a machine join. The context has a step only if
    the join is at its head and the hardware offers it an opportunity. -/
def AsyncScheduledPollReturnAussage : Prop :=
  ∀ (capacity : Nat) (p : Fragment) (platform : Katalog.Plattform) (hw : HwLauf)
    (tick : Nat) (site : AsyncPollReturnSite) (scheduler : AsyncExecutorState capacity) (s : Zustand)
    (enabled : site.Enabled scheduler s),
    let E := p.einheit platform
    E.system.kopf s site.owner = some site.instruction →
    (hw.angebot tick).crash = false →
    KannSchreiten hw tick site.owner s →
    let result := scheduler.step (.returnPoll site.worker site.output.result)
    result.1 = .task site.task ∧ AsyncExecutorReachable capacity result.2 ∧
      result.2.worker site.worker = none ∧
      (∀ notified, scheduler.phase site.task = .polling notified →
        result.2.phase site.task = match site.output.result with
          | .pending => if notified then .notified else .waiting
          | .ready => .finished) ∧
      ∃ next,
        I.Schritt E.einrichtung E.system E.katalog hw tick s (.kontext site.owner (), ⟨[], []⟩) next ∧
        ImplSchritt E.einrichtung E.system E.katalog hw tick s (.kontext site.owner (), ⟨[], []⟩) next ∧
        next.rechte = s.rechte ∧
        next.buchung = ((site.handoff s).move s (.faden site.child) enabled.joins.authorized).buchung ∧
        (s.buchung.Eindeutig → next.buchung.Eindeutig) ∧
        next.lokal (.faden site.child) = s.lokal (.faden site.child) ∧
        next.erzeuger (.faden site.child) = none

theorem asyncScheduledPollReturn : AsyncScheduledPollReturnAussage := by
  intro capacity p platform hw tick site scheduler s enabled
  dsimp only
  intro head noCrash opportunity
  have recipient : (site.handoff s).recipient = site.owner := by
    unfold AsyncPollReturnSite.handoff
    cases site.output <;> rfl
  let op := AsyncExecutorOp.returnPoll site.worker site.output.result
  obtain ⟨notified, phase⟩ := enabled.phase
  have transition := AsyncExecutorReachable.step enabled.reachable op
  have worker : (scheduler.step op).2.worker site.worker = none := by
    simp only [op, AsyncExecutorState.step, enabled.worker, phase, Function.update_self]
  refine ⟨?_, transition, worker, ?_, ?_⟩
  · simp only [op, AsyncExecutorState.step, enabled.worker, phase]
  · intro wake phaseAt
    simp only [op, AsyncExecutorState.step, enabled.worker, phaseAt, Function.update_self]
    rfl
  · obtain ⟨u, next, ideal, impl, executes, rights, booking, unique, _, frame, creator⟩ :=
      asyncPollJoin (p.einheit platform).einrichtung tick s site.child site.childSlot
        site.tagSlot (.int 0 1) site.output.tag (site.handoff s) enabled.joins
    have liftedIdeal : (p.einheit platform).system.ISchritt site.owner s ()
        [site.instruction.plan (s.lokal site.owner) 0] u := by
      refine ⟨site.instruction, head, ?_⟩
      rw [← recipient]
      exact ideal
    have liftedImpl : (p.einheit platform).system.ImplSchritt site.owner s ()
        [site.instruction.plan (s.lokal site.owner) 0] u := by
      refine ⟨site.instruction, head, ?_⟩
      rw [← recipient]
      exact impl
    rw [recipient] at executes
    exact ⟨next, .kontext noCrash opportunity liftedIdeal executes,
      .kontext noCrash opportunity liftedImpl executes, rights, booking, unique, frame, creator⟩

/-- Both poll results occur at an enabled machine cut with a reachable
    polling worker and a nonempty authority transfer. -/
def AsyncScheduledPollReturnErfuellbarAussage : Prop :=
  ∀ outcome : AsyncPollResult,
    ∃ (site : AsyncPollReturnSite) (scheduler : AsyncExecutorState 0) (s : Zustand)
      (p : Fragment) (hw : HwLauf),
      site.output.result = outcome ∧ site.Enabled scheduler s ∧
        (p.einheit .x86_64).system.kopf s site.owner = some site.instruction ∧
        (hw.angebot 0).crash = false ∧ KannSchreiten hw 0 site.owner s ∧
        ∃ g, g ∈ (site.handoff s).handles (s.lokal (.faden site.child)) ∧
          s.buchung.haelt (.faden site.child) g .freigeben

theorem asyncScheduledPollReturn_erfuellbar : AsyncScheduledPollReturnErfuellbarAussage := by
  intro outcome
  obtain ⟨scheduler, reachable, worker, phase, _⟩ := asyncExecutorWake_erfuellbar
  let owner := Kontext.faden 0
  let child := Kontext.faden 1
  let g : Griff := ⟨0, 0⟩
  let value : Option Dynamisch := some ⟨.ownedRegion, (0 : Nat)⟩
  let output : AsyncPollOutput := match outcome with
    | .pending => .pending 1 [true]
    | .ready => .ready (some 0)
  let site : AsyncPollReturnSite := ⟨owner, 0, 0, 1, 0, 0, output⟩
  let polled := { (Rahmen.start []).schreibe 0 value with lokale := [value] }
  let caller := (Rahmen.start []).schreibe 0 (some ⟨.int 1 1, Zahl.literal 1⟩)
  let s : Zustand := { Leerzustand with
    lokal := fun c => if c = child then polled else caller
    status := fun c => if c = child then .beendet (.wert output.tag) else .laeuft
    erzeuger := fun c => if c = child then some owner else none
    rechte := ⟨fun _ => true, fun _ => 0⟩
    buchung := { Leerzustand.buchung with haelt := fun c h right =>
      c = child ∧ h = g ∧ right = .freigeben } }
  let p := { Fragment.leer with code := [.ende, site.instruction] }
  let hw := Umgebung.referenzLauf Plattform.x86_64.katalog 1 (fun _ _ => AussenSicht.leer)
  have recipient : (site.handoff s).recipient = owner := by
    cases outcome <;> rfl
  have handles : (site.handoff s).handles (s.lokal child) = [g] := by
    cases outcome <;> rfl
  have distinct : child ≠ owner := fun eq => Nat.one_ne_zero (Kontext.faden.inj eq)
  refine ⟨site, scheduler, s, p, hw, ?_, ?_, ?_, rfl, ?_,
    g, handles.symm ▸ List.mem_singleton_self _, rfl, rfl, rfl⟩
  · cases outcome <;> rfl
  · refine ⟨reachable, worker, ⟨false, phase⟩, ?_, ?_, ?_⟩
    · intro lock impossible
      cases impossible
    · cases outcome <;> rfl
    · refine ⟨?_, rfl, ?_, ?_, ?_⟩
      · rw [recipient]
        rfl
      · rw [recipient]
        rfl
      · refine ⟨fun eq => distinct (eq.trans recipient), ?_⟩
        intro handle member
        rw [handles] at member
        cases List.mem_singleton.mp member
        exact ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
      · intro h right held
        rw [handles, held.2.1]
        exact List.mem_singleton_self _
  · rfl
  · exact ⟨0, rfl, rfl, rfl⟩

end Gabbro.Core.Ast.Semantik
