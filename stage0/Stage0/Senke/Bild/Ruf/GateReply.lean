module

public import Stage0.Senke.Bild.Ruf.GateTrace

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options}

/-- An actual reply determines the raw source answer and its memory
    effects before the source decoder selects an outcome. -/
theorem image_plain_gate_response [Kern] {output : Emitted src reserve options}
    {O : Orakel (declOf output.compiled.unit)} (answers : ImageGateAnswers output.image.Y O)
    {before after : Cfg imageTSO (Res T)} {thread : Nat} {req : Req} {answer : Ans}
    (ordinary : (Op.sys req).special = false)
    (answered : imageTSO.ans before.ms thread (.sys req) answer after.ms)
    (routine : (declOf output.compiled.unit).Ax) (gate : TorB)
    (selected : output.image.Y.tor routine = some gate)
    (transport : torGut gate ((declOf output.compiled.unit).aparams routine).length = true)
    (scalar : ptrParam ((declOf output.compiled.unit).aparams routine) = none)
    (world : World (declOf output.compiled.unit))
    (args : Env (declOf output.compiled.unit) ((declOf output.compiled.unit).aparams routine))
    (number : req.nr = BitVec.ofNat 64 gate.nr) (registers : ArgsW output.image.Y (reqArg req) args)
    (unused : ∀ i, ((declOf output.compiled.unit).aparams routine).length ≤ i → i < 6 → reqArg req i = 0)
    (represented : WeltAt (before.ms.1.view thread) output.image.Y world) :
    ∃ word extra, answer = some (word, extra) ∧
      KernW output.image.Y (before.ms.1.view thread) (after.ms.1.view thread) ∧
      WeltAt (after.ms.1.view thread) output.image.Y (O.wirkt routine world args).1 ∧
      (O.wirkt routine world args).2 = rohW gate ((declOf output.compiled.unit).agruende routine) word ∧
      ∀ footprint, PrivateBuffers footprint before.ms.1 →
        GleichAuf (fun byte => ¬ footprint thread byte ∧ ¬ InWelt output.image.Y byte) before.ms.1.m after.ms.1.m := by
  obtain ⟨answeredByHost, sameBuffers⟩ := image_host_answer ordinary answered
  obtain ⟨word, extra, response, frame, nextWorld, outcome⟩ :=
    answers.plain routine gate selected transport scalar world args req (before.ms.1.view thread)
      number registers unused represented answer (after.ms.1.view thread) answeredByHost
  refine ⟨word, extra, response, frame, nextWorld, outcome, ?_⟩
  intro footprint buffers byte outside
  apply image_gate_committed buffers sameBuffers outside.1
  exact ⟨(frame.2.2 byte outside.2).symm, congrFun frame.1.symm byte, congrFun frame.2.1.symm byte⟩

/-- The exact scalar response accounts for the typed foreign event
    once the issuing GX step has completed. -/
theorem image_plain_gate_event [Kern] {output : Emitted src reserve options}
    {E : Einheit (declOf output.compiled.unit)} {O : Orakel (declOf output.compiled.unit)}
    {after : Cfg imageTSO (Res T)} {thread : Nat} {req : Req} {answer : Ans}
    (routine : (declOf output.compiled.unit).Ax) (gate : TorB)
    (selected : output.image.Y.tor routine = some gate)
    (transport : torGut gate ((declOf output.compiled.unit).aparams routine).length = true)
    (world : World (declOf output.compiled.unit))
    (args : Env (declOf output.compiled.unit) ((declOf output.compiled.unit).aparams routine))
    (number : req.nr = BitVec.ofNat 64 gate.nr) (registers : ArgsW output.image.Y (reqArg req) args)
    {word extra : W} (response : answer = some (word, extra))
    (outcome : (O.wirkt routine world args).2 = rohW gate ((declOf output.compiled.unit).agruende routine) word)
    {first site last : FadenMaschine (declOf output.compiled.unit).mitRuhe}
    (atCall : ImageReach output E O first site) (afterCall : ImageReach output E O site last)
    (alive : site.lebt thread = true) (sourceMemory : Speicher (declOf output.compiled.unit).mitRuhe)
    (key : (mitSpeicher site.m sourceMemory).foreignCallKey thread = some ⟨routine, worldR world, envR args⟩)
    (carriers : ∀ carrier, ¬ GeteiltV (D := declOf output.compiled.unit) E.P E.ws carrier →
      TraegerGleich sourceMemory site.m.speicher carrier)
    (observed : imageSourceForeignEvents last.m.lauf = imageSourceForeignEvents first.m.lauf ++ [(thread, routine)]) :
    ImageGateEvent output E O first last after (thread, req, answer) := by
  have noArea : gate.resultArea = none := by
    have checked := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp transport).2).2
    exact Option.isNone_iff_eq_none.mp checked
  refine ⟨site, sourceMemory, routine, worldR world, envR args, atCall, afterCall, alive, key, observed,
    carriers, gate, word, extra, selected, number, (ArgsW.withIdle_iff args _).mpr registers, response, .inl ⟨noArea, ?_⟩⟩
  rw [wirkt_mitRuhe O]
  exact outcome

end Gabbro.Stage0
