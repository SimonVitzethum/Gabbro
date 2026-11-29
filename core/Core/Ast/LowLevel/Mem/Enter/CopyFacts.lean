module

public import Core.Ast.LowLevel.Mem.Enter.Acceptance

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

def GuestCopyComposeAussage : Prop :=
  ∀ k code host (copy : GuestCopySpan),
    let E := guestProgram k code host
    let op : GuestProgramInstruction := .inr (.copyVm copy)
    I.RegelAbgleich E op ∧ I.RegelKomponierbar E.einrichtung E.system op

theorem guestCopyCompose : GuestCopyComposeAussage := by
  intro k code host copy
  constructor
  · intro hw t c w s u next ideal p trace related normal ready head step execute
    have same : s = ideal := by
      have localEq : s.lokal = ideal.lokal := related.2
      have shared := related.1
      change { s with lokal := ideal.lokal } = ideal at shared
      rwa [← localEq] at shared
    subst ideal
    exact Or.inl ⟨next, .kontext normal ready ⟨_, head, step⟩ execute, I.ProtokollBezug.refl _, rfl⟩
  · intro t s c w plans u head graph step
    cases w with
    | inl _ =>
      obtain ⟨outcome, _, rfl, rfl⟩ :=
        (show copy.step k.plattform.ziel c s (.inl ()) plans u from step)
      refine ⟨plan, ⟨[], []⟩, copy.update s c outcome, rfl, ?_⟩
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun _ absent => (List.not_mem_nil absent).elim, [], copy.update s c outcome, .intern, .nil _, rfl⟩
    | inr decision =>
      obtain ⟨_, _, p, progress, _, _, byte, rfl, rfl⟩ :=
        (show copy.step k.plattform.ziel c s (.inr decision) plans u from step)
      obtain ⟨trace, next, run⟩ := byte.execute (copy.resultFrame (s.lokal c) (.running progress)) t graph
      exact ⟨p, trace, next, rfl, run⟩

/-- Every composed byte step revalidates the active endpoints, records one
    memory access and books its address. A success or fault edge is internal. -/
def GuestCopyFrameAussage : Prop :=
  ∀ {k code host} {copy : GuestCopySpan} {hw : HwLauf} {t s c w trace next},
    let E := guestProgram k code host
    E.system.kopf s c = some (.inr (.copyVm copy)) →
    ImplSchritt E.einrichtung E.system k hw t s (.kontext c w, trace) next →
    trace.aussen = [] ∧
      ((∃ outcome,
        w = .inl () ∧ copy.AdministrativeStep k.plattform.ziel s c (copy.active (s.lokal c)) outcome ∧
        trace.speicher = [] ∧
        next = { s with lokal := Function.update s.lokal c (copy.resultFrame (s.lokal c) outcome) }) ∨
      (∃ (progress : GuestCopyProgress) (action : GuestCopyByteAction) (after : GuestCopyProgress),
        w = .inr (action.decision copy) ∧ copy.active (s.lokal c) = some progress ∧
        copy.ByteStep k.plattform.ziel s c progress action (action.access.plan action.location) after ∧
        Speicherfolge s.initial (.kontext c) s.graph [action.access.label action.location]
          trace.speicher next.graph ∧
        next = { installGuestCopyByte s c (copy.resultFrame (s.lokal c) (.running after))
          action.location with graph := next.graph }))

theorem guestCopyFrame : GuestCopyFrameAussage := by
  intro k code host copy hw t s c w trace next E head step
  cases step with
  | kontext quiet active rule execute =>
    obtain ⟨op, found, impl⟩ := rule
    cases Option.some.inj (found.symm.trans head)
    cases w with
    | inl ordinary =>
      cases ordinary
      obtain ⟨outcome, admin, listed, rfl⟩ :=
        (show copy.step k.plattform.ziel c s (.inl ()) [_] _ from impl)
      cases List.singleton_inj.mp listed
      have graph : (copy.update s c outcome).graph = s.graph := rfl
      obtain ⟨outside, memory, rfl⟩ := guestInternalExact graph execute
      exact ⟨outside, Or.inl ⟨outcome, rfl, admin, memory, rfl⟩⟩
    | inr decision =>
      obtain ⟨progress, action, p, after, ongoing, chosen, byte, listed, rfl⟩ :=
        (show copy.step k.plattform.ziel c s (.inr decision) [_] _ from impl)
      have planEq : p = action.access.plan action.location := by cases byte <;> rfl
      subst p
      cases List.singleton_inj.mp listed
      obtain ⟨_, outside, eq, memory⟩ := GuestByteAccess.executeWith_iff.mp execute
      exact ⟨outside, Or.inr ⟨progress, action, after, congrArg Sum.inr chosen.symm,
        ongoing, byte, memory, eq⟩⟩

end Gabbro.Core.Ast.LowLevel
