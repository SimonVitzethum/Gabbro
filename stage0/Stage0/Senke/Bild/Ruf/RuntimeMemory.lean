module

public import Stage0.Senke.Bild.Ruf.BodyMemory

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options} [Kern]
  {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
  {O : Orakel (declOf output.compiled.unit)}

/-- A thread-local read or buffered store preserves the complete runtime
    relation when the active instruction is in its scoped body or prologue.
    A root still in the startup stub is identified for the startup rules. -/
theorem ImageIRState.private_answer {history before state thread request resume answer memory}
    (matched : ImageIRState output E O history before state)
    (running : before.ths[thread]? = some (some (.ask request resume)))
    (ordinary : match request with | .rd .. | .wr .. => True | _ => False)
    (answered : imageTSO.ans before.ms thread request answer memory)
    (bodyScope : ∀ {body snapshots positions committed},
        MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
          ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) before.ms).1, body⟩
          state snapshots positions committed →
        ∀ {solo}, snapshots thread = some solo → solo.r = .ask request resume → ImFuss solo ∧ Blind solo.r) :
    let after : Cfg imageTSO (Res T) := ⟨memory, before.ths.set thread (some (resume answer))⟩
    (ProcessStep imageTSO actI before [] after ∧ ImageIRState output E O history after state) ∨
      ImageRootPhase output E history (before.ms.1.view thread) thread (.ask request resume) state := by
  intro after
  have committed : memory.1.m = before.ms.1.m := by
    cases request with
    | rd width address => rw [answered.1.1]
    | wr address word =>
      rcases answered.1 with ⟨_, _, denied⟩ | ⟨_, _, queued⟩
      · rw [denied]
      · rw [queued]
        rfl
    | cas | fp | sys => cases ordinary
  obtain ⟨body, partition⟩ := matched.runtime
  have roots := partition.2.2.2
  rcases roots thread with same | ⟨control, vacant, active, phase⟩
  · have ready := same.trans running
    rcases partition.2.2.1 with ⟨empty, _⟩ | ⟨snapshots, positions, initial, related, indices⟩
    · exact (empty thread _ ready).elim
    · obtain ⟨solo, present⟩ := related.lebend thread _ ready
      have exactControl := Option.some.inj (Option.some.inj ((related.zustand thread solo present).symm.trans ready))
      obtain ⟨scope, blind⟩ := bodyScope related present exactControl
      obtain ⟨step, retained⟩ :=
        image_body_read_store partition.1 partition.2.1 related indices roots present scope blind
          exactControl (by cases request <;> exact ordinary) answered
      exact .inl ⟨step, matched.stutter (.ofStep step) committed ⟨_, retained⟩⟩
  · have exactControl := Option.some.inj (Option.some.inj (active.symm.trans running))
    subst control
    rcases phase with stub | entering
    · exact .inr stub
    · obtain ⟨prologue⟩ := entering
      suffices next : ProcessStep imageTSO actI before [] after ∧
          ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m) output E O history after state body
            (ImagePendingRoot output E history state) from
        .inl ⟨next.1, matched.stutter (.ofStep next.1) committed ⟨body, next.2⟩⟩
      cases request with
      | rd width addr =>
        exact partition.prologue_read_answer vacant running prologue
          (fun _ _ _ _ _ impossible => by cases impossible) rfl answered
      | wr addr word =>
        exact partition.prologue_store
          (fun _ _ owned => Faeden.imageRuntimeFootprint_placed output.layout_checked.1.withIdle owned)
          (fun _ stack => .inl (.inl stack)) vacant running prologue answered
      | fp | cas | sys => cases ordinary

end Gabbro.Stage0
