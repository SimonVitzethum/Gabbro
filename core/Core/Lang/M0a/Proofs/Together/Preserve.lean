module

public import Core.Lang.M0a.Proofs.Run.Preserve
public import Core.Lang.M0a.Proofs.Together.Back
public import Core.Lang.M0a.Proofs.Together.Some
public import Core.Lang.M0a.Proofs.Together.There

/-
  Preservation for all accepted programs: the runs of all contexts together are those of the model over the text.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog}

/-- Without durable memory machine A starts with zeros everywhere. -/
theorem start_zero (code : Code) (dom : Ctx → Domain) : codeInit code dom none = OnS.startA code dom fun _ => 0 := rfl

/-- Preservation for a given program in order, whatever the number of its contexts. -/
theorem Prog.Ok.preserved (hp : p.Ok) (M : CodeModel) (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none) :
    p.RunsTogether M := by
  have hcode : M.code p.text = elaborateText p.text := by
    rw [CodeModel.code, hp.headed.devices, (he _).1]
    rfl
  intro hw hr
  have hsel : Selected p.text hw := selected he hr
  have hinit : codeInit (elaborateText p.text) (M.initDom p.text) (durableOfText p.text) =
      OnS.startA (elaborateText p.text) (domainsOfText p.text) fun _ => 0 := by
    rw [hp.headed.durable]
    exact start_zero _ _
  rw [CodeModel.step, CodeModel.init, hcode, hinit]
  exact ⟨fun es u hg hn => hp.together_back hsel hg hn, fun G o hg hf => hp.together_there hsel hg hf⟩

/-- Preservation in the terms of the goal: every accepted text is the core text of a program in order that never goes
    wrong and has the runs of the model over the text, those of all its contexts together and, when it has one context,
    those of this one. -/
theorem model_preserves (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none) {t : String} (h : M.accepts t = true) :
    ∃ p : Prog, p.Ok ∧ p.text = t ∧ (∀ c ∈ p.contexts, p.Sound c) ∧ p.RunsTogether M ∧
      (p.code.alone = true → p.RunsAlike M) := by
  rw [ha] at h
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  exact ⟨p, hp, rfl, fun _ => hp.sound, hp.preserved M he, fun h => Prog.Lone.preserved ⟨hp, h⟩ M he⟩

end Gabbro.Core.Lang.M0a
