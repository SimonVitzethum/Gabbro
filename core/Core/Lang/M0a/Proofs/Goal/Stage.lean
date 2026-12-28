module

public import Core.Lang.M0a.Proofs.Goal.Assembly
public import Core.Lang.M0a.Proofs.Image.Forward.Answered
public import Core.Lang.M0a.Proofs.Parse.Compiled
public import Core.Lang.M0a.Proofs.Together.Preserve

/-
  What holds of the first stage, next to the legs of the goal (`stage_legs`): the compiler makes accepted texts with the
  runs of the program it read, every accepted text is one of a program with its runs, and accepted texts and answered
  runs exist.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- Every text the compiler makes is accepted and is the core text of the program it read from the source, which is in
    order, never goes wrong and has the runs of the model over the text: those of all its contexts together, and,
    when it has one context, those of this one. -/
def StageCompilesStatement : Prop :=
  ∀ source text : String, compile source = .ok text → stage.accepts text = true ∧
    ∃ p : Prog, parse source.toList = .ok p ∧ p.Ok ∧ p.text = text ∧ (∀ c ∈ p.contexts, p.Sound c) ∧
        p.RunsTogether stage ∧ (p.code.alone = true → p.RunsAlike stage)

/-- Every accepted text is the core text of a program in order that never goes wrong and has the runs of the model over
    the text: those of all its contexts together, and, when it has one context, those of this one. -/
def StagePreservesStatement : Prop :=
  ∀ text : String, stage.accepts text = true →
    ∃ p : Prog, p.Ok ∧ p.text = text ∧ (∀ c ∈ p.contexts, p.Sound c) ∧
      p.RunsTogether stage ∧ (p.code.alone = true → p.RunsAlike stage)

theorem stage_compiles : StageCompilesStatement := fun _ _ h =>
  let ⟨p, h1, hp, h2⟩ := compile_ok h
  ⟨compile_accepts h, p, h1, hp, h2, fun _ => hp.sound, hp.preserved stage fun _ => ⟨rfl, rfl⟩,
    fun h => Prog.Lone.preserved ⟨hp, h⟩ stage fun _ => ⟨rfl, rfl⟩⟩

/-- The compiler has texts to compile: the source text of every program in order that can be written, one that asks,
    polls and sends among them. -/
theorem stage_compiles_erfuellbar : ∃ source text : String, compile source = .ok text :=
  ⟨_, _, compile_source Prog.asker_fits Prog.asker_ok⟩

theorem stage_preserves : StagePreservesStatement := fun _ h =>
  model_preserves stage (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) h

/-- The premises of the legs hold together of an answered run of an accepted text. -/
theorem stage_answered_erfuellbar : AnsweredRun stage :=
  OnS.answered_erfuellbar stage (fun _ => ⟨rfl, rfl⟩) stage_srules stage_ownMemory fun _ => rfl

end Gabbro.Core.Lang.M0a
