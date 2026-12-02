module

public import Core.Ast.LowLevel.Mem.Proofs.Activate.ActivateObligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter Aussen Annahme
open Gabbro.Core.Sicherheit (Absturz NeueWirkungen)

theorem memErhaltungActivate (form : MemForm) : MemErhaltungAussage form := by
  intro k scope tree op _
  constructor
  · intro hw t c w s u s' i plan spur related normal ready head impl execute
    obtain ⟨protocol, frames⟩ := related
    change s.lokal = i.lokal at frames
    change { s with lokal := i.lokal } = i at protocol
    rw [← frames] at protocol
    subst i
    obtain ⟨frame, evaluate, planEq, hu⟩ := impl
    subst u
    exact Or.inl ⟨s', .kontext normal ready ⟨op, head, ⟨frame, evaluate, planEq, rfl⟩⟩ execute,
      I.ProtokollBezug.refl _, rfl⟩
  · intro t s c w plans u head gut ideal
    obtain ⟨frame, evaluate, planEq, hu⟩ := ideal
    subst u
    exact ⟨op.schrittPlan s c, op.schrittSpur s c, op.successor frame t c s,
      planEq, op.vollzug frame t c s⟩

theorem MemInstruction.regelSicher (k : Katalog) (op : MemInstruction) :
    Gabbro.Core.Sicherheit.RegelSicher (memSafetyUnit k op) op := by
  intro H ρ t c w vor zwischen nach plan spur head impl execute
  obtain ⟨frame, eval, planEq, _⟩ := (show _ from impl)
  obtain ⟨spurEq, nextEq⟩ := MemInstruction.vollzugGenau (w := w) eval impl execute
  subst zwischen
  cases (List.cons.inj planEq).1
  subst spur
  subst nach
  have ohneAbsturz : ¬ Absturz (op.schrittSpur vor c) := by
    intro mem
    obtain ⟨_, eq⟩ := MemInstruction.schrittSpur_aussen mem
    cases eq
  have wirkungen : NeueWirkungen vor (op.successor frame t c vor) (op.schrittSpur vor c) [] := by
    refine Or.inr ⟨ohneAbsturz, ?_⟩
    cases op <;> exact (List.append_nil _).symm
  have rights : (op.successor frame t c vor).rechte = vor.rechte := by cases op <;> rfl
  have locks : (op.successor frame t c vor).sperren = vor.sperren := by cases op <;> rfl
  have hverb : (op.successor frame t c vor).verbraucht = vor.verbraucht := by
    cases op <;> rfl
  refine ⟨⟨?_, [], wirkungen, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i actor access recorded _
    cases recorded
  · refine ⟨List.nodup_nil, fun _ _ mem => (List.not_mem_nil mem).elim, ?_⟩
    intro _ obj alive lost
    rw [rights] at lost
    exact nomatch alive.symm.trans lost
  · intro _
    refine ⟨fun _ _ => trivial, ?_⟩
    intro i d declared _
    change [][i]? = some d at declared
    cases declared
  · intro _ l changeOwner
    exact (changeOwner (congrArg SperrZustand.besitzer (congrFun locks _)).symm).elim
  · intro ordered
    rw [op.graph_successor]
    exact ordered
  · refine ⟨?_, [], wirkungen, fun _ mem => (List.not_mem_nil mem).elim⟩
    intro event mem
    obtain ⟨_, rfl⟩ := MemInstruction.schrittSpur_aussen mem
    constructor
    · intro _ eq
      cases eq
    · intro _ commit
      cases commit.1
  · refine ⟨?_, [], wirkungen, fun _ mem => (List.not_mem_nil mem).elim⟩
    intro event mem _ commit
    obtain ⟨_, rfl⟩ := MemInstruction.schrittSpur_aussen mem
    exact nomatch commit.1
  · intro c a used
    have hused := used.2.1
    have hgleich := congrFun hverb c
    omega

theorem memRegelSicherActivate (form : MemForm) : MemRegelSicherAussage form :=
  fun k _ _ op _ => op.regelSicher k

theorem memAussenLokalActivate (form : MemForm) : MemAussenLokalAussage form := by
  intro k scope tree op _
  exact memProgramAussenLokal k [op]

theorem memKostenActivate (form : MemForm) : MemKostenAussage form := by
  intro k scope tree op _
  intro t c s w middle next p trace impl execute
  obtain ⟨_, eval, _, _⟩ := (show _ from impl)
  exact ⟨(MemInstruction.vollzugGenau (w := w) eval impl execute).1, rfl⟩

end Gabbro.Core.Ast.LowLevel
