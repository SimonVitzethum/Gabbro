module

public import Core.Ast.Declaration.AsyncFrameTransfer
public import Core.Ast.Semantik.Runtime.Faden.Aussagen

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine Sicherheit

/-- When every remaining right of a poll child belongs to its output, the
    ordinary machine join performs exactly the selected payload transfer. -/
theorem Buchung.zurueckgegeben_eq_uebergeben (booking : Buchung Zelle)
    (child owner : Kontext) (handles : List Griff) (distinct : child ≠ owner)
    (accounted : ∀ g right, booking.haelt child g right → g ∈ handles) :
    booking.zurueckgegeben child owner = booking.uebergeben child owner handles := by
  funext actor handle right
  by_cases included : handle ∈ handles
  · by_cases isOwner : actor = owner
    · simp only [Buchung.zurueckgegeben, Buchung.uebergeben, if_pos included, if_pos isOwner, or_comm]
    · simp only [Buchung.zurueckgegeben, Buchung.uebergeben, if_pos included, if_neg isOwner]
  · have absent : ¬ booking.haelt child handle right := fun held => included (accounted _ _ held)
    by_cases isOwner : actor = owner
    · subst actor
      simp only [Buchung.zurueckgegeben, Buchung.uebergeben, if_neg included, if_true, absent, or_false]
    · by_cases isChild : actor = child
      · subst actor
        simp only [Buchung.zurueckgegeben, Buchung.uebergeben, if_neg included, if_neg distinct,
          if_true, absent]
      · simp only [Buchung.zurueckgegeben, Buchung.uebergeben, if_neg included,
          if_neg isOwner, if_neg isChild]

/-- A poll child returns an integer outcome tag to its creator. The right
    inventory comes from the Pending save slots or the Ready result, whose
    publication is a separate part of poll lowering. -/
structure AsyncPollJoin (s : Zustand) (worker source : Nat) (tag : Int)
    (handoff : AsyncPollHandoff) : Prop where
  readsChild : (s.lokal handoff.recipient).fadennr source = some worker
  ended : s.status (.faden worker) = .beendet (.wert tag)
  creator : s.erzeuger (.faden worker) = some handoff.recipient
  authorized : handoff.authorized s (.faden worker)
  accounted : ∀ g right, s.buchung.haelt (.faden worker) g right →
    g ∈ handoff.handles (s.lokal (.faden worker))

/-- The existing join rule and protocol realize the selected authority
    transfer, preserve exclusivity and consume the creator's join right. -/
def AsyncPollJoinAussage : Prop :=
  ∀ (e : Einrichtung Nat Zelle Int Nat Rahmen PUnit PUnit) (tick : Nat)
    (s : Zustand) (worker source target : Nat) (type : Ty .value) (tag : Int)
    (handoff : AsyncPollHandoff) (ready : AsyncPollJoin s worker source tag handoff),
    let b := Befehl.faden (.verbinde target source type)
    let owner := handoff.recipient
    let plan := b.plan (s.lokal owner) 0
    ∃ u next, b.ideal owner s () [plan] u ∧ b.impl owner s () [plan] u ∧
      FuehrtSchrittAus e tick owner s u plan ⟨[], []⟩ next ∧
      next.rechte = s.rechte ∧
      next.buchung = (handoff.move s (.faden worker) ready.authorized).buchung ∧
      (s.buchung.Eindeutig → next.buchung.Eindeutig) ∧
      next.lokal owner = (s.lokal owner).bindeGelesen target type tag ∧
      next.lokal (.faden worker) = s.lokal (.faden worker) ∧
      next.erzeuger (.faden worker) = none

theorem asyncPollJoin : AsyncPollJoinAussage := by
  intro e tick s worker source target type tag handoff ready
  let z := Fadenform.verbinde target source type
  let b := Befehl.faden z
  let owner := handoff.recipient
  let p := b.plan (s.lokal owner) 0
  let u := b.form.faedenNach owner s
  let next : Zustand := { u with
    erzeuger := Function.update u.erzeuger (.faden worker) none
    graph := s.graph }
  have kind : (b.form.operand (s.lokal owner)).faden.kind = worker := by
    change ((s.lokal owner).fadennr source).getD 0 = worker
    rw [ready.readsChild]
    rfl
  have allowed : b.form.klasse.befugt (b.form.operand (s.lokal owner)) s owner := by
    change ((s.lokal owner).fadennr source).isSome = true
    rw [ready.readsChild]
    rfl
  have step : b.ideal owner s () [p] u := Or.inr ⟨allowed, rfl, rfl⟩
  have action : p.aktion = .verbinde (.faden worker) := by
    change Aktion.verbinde (.faden (b.form.operand (s.lokal owner)).faden.kind) = _
    rw [kind]
  have state := Schrittform.faedenNach_verbinde_wert b.form rfl owner s worker tag kind ready.ended
  change u = _ at state
  refine ⟨u, next, step, step, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨frame, _, reads, writes⟩ :=
      Schrittform.lebenszyklus_ideal (Or.inr (Or.inr (Or.inl rfl))) step
    refine ⟨frame.rahmen, ?_, [], { u with erzeuger := Function.update u.erzeuger (.faden worker) none },
      ?_, ?_, rfl⟩
    · intro label member
      rw [reads] at member
      cases member
    · rw [action]
      exact FuehrtAus.verbinde ready.ended ready.creator
    · rw [action, reads, writes]
      exact Speicherfolge.nil s.graph
  · change u.rechte = s.rechte
    rw [state]
  · change u.buchung = _
    rw [state]
    exact congrArg (fun holds => { s.buchung with haelt := holds })
      (Buchung.zurueckgegeben_eq_uebergeben _ _ _ _ ready.authorized.1 ready.accounted)
  · intro unique
    change u.buchung.Eindeutig
    rw [state]
    exact Buchung.zurueckgegeben_eindeutig _ _ _ unique
  · change u.lokal owner = _
    rw [state]
    exact Function.update_self _ _ _
  · change u.lokal (.faden worker) = _
    rw [state]
    exact Function.update_of_ne ready.authorized.1 _ _
  · exact Function.update_self _ _ _

/-- The premises include an owned region which is actually returned by a
    child. Both Pending and Ready can describe that same authority output. -/
def AsyncPollJoinErfuellbarAussage : Prop :=
  ∀ tag : Int, ∃ (s : Zustand) (g : Griff) (value : Option Dynamisch),
    let pending := AsyncPollHandoff.pending (.faden 0) [true]
    let ready := AsyncPollHandoff.ready (.faden 0) value
    AsyncPollJoin s 1 0 tag pending ∧ AsyncPollJoin s 1 0 tag ready ∧
      pending.handles (s.lokal (.faden 1)) = [g] ∧ ready.handles (s.lokal (.faden 1)) = [g] ∧
      s.buchung.Eindeutig

theorem asyncPollJoin_erfuellbar : AsyncPollJoinErfuellbarAussage := by
  intro tag
  let owner := Kontext.faden 0
  let child := Kontext.faden 1
  let handle : Griff := ⟨0, 0⟩
  let value : Option Dynamisch := some ⟨.ownedRegion, (0 : Nat)⟩
  let caller := (Rahmen.start []).schreibe 0 (some ⟨.int 1 1, Zahl.literal 1⟩)
  let polled := { Rahmen.start [] with lokale := [value] }
  let s : Zustand := { Leerzustand with
    lokal := fun c => if c = child then polled else caller
    status := fun c => if c = child then .beendet (.wert tag) else .laeuft
    erzeuger := Function.update Leerzustand.erzeuger child (some owner)
    rechte := ⟨fun _ => true, fun _ => 0⟩
    buchung := { Leerzustand.buchung with haelt := fun c g right =>
      c = child ∧ g = handle ∧ right = .freigeben } }
  have distinct : child ≠ owner := fun eq => Nat.one_ne_zero (Kontext.faden.inj eq)
  have readsChild : (s.lokal owner).fadennr 0 = some 1 := by
    change (if owner = child then polled else caller).fadennr 0 = _
    rw [if_neg (Ne.symm distinct)]
    rfl
  have ended : s.status child = .beendet (.wert tag) := by
    change (if child = child then Status.beendet (.wert tag) else Status.laeuft) = _
    rw [if_pos rfl]
  have creator : s.erzeuger child = some owner := by
    change Function.update Leerzustand.erzeuger child (some owner) child = _
    exact Function.update_self _ _ _
  let pending := AsyncPollHandoff.pending owner [true]
  let ready := AsyncPollHandoff.ready owner value
  have saved : pending.handles (s.lokal child) = [handle] := by
    change pending.handles (if child = child then polled else caller) = _
    rw [if_pos rfl]
    rfl
  have returned : ready.handles (s.lokal child) = [handle] := rfl
  have allowed (h : AsyncPollHandoff) (recipient : h.recipient = owner)
      (handles : h.handles (s.lokal child) = [handle]) : AsyncPollJoin s 1 0 tag h := by
    refine ⟨?_, ended, ?_, ?_, ?_⟩
    · rw [recipient]
      exact readsChild
    · rw [recipient]
      exact creator
    · refine ⟨fun eq => distinct (eq.trans recipient), ?_⟩
      intro g member
      rw [handles] at member
      cases List.mem_singleton.mp member
      exact ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    · intro g right held
      rw [handles, held.2.1]
      exact List.mem_singleton_self _
  exact ⟨s, handle, value, allowed pending rfl saved, allowed ready rfl returned,
    saved, returned, fun _ _ _ _ _ left right => left.1.trans right.1.symm⟩

end Gabbro.Core.Ast.Semantik
