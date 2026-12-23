module

public import Core.Lang.M0a.Proofs.Run.Program
public import Core.Lang.M0a.Proofs.Run.Steady
public import Core.Lang.M0a.Proofs.Run.Tree

/-
  Preservation: the runs of the source and the runs of machine A over the code of a program have the same exchanges.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog} {hw : Hw}

/-- Every run of the lines of a program is one of machine A from the start of its text. -/
theorem Prog.Ok.performs (hp : p.Ok) (hw' : Selected p.text hw) {tr : List Exchange} {o : End}
    (h : Lines Regs.zero p.code tr o) (hf : space hw.pageWords tr ≤ 2 ^ 64) (hs : Steady [] tr) :
    ∃ n u, RunsA p.text hw n tr u ∧ (o = .ret → u.ref.ended 0 = true) := by
  have hc := hp.calm hw'
  have he := hp.entry 0
  have hl := Prog.Ok.holding (p := p)
  have hn := Prog.Ok.names (p := p)
  have : ∃ n u, Goes (elaborateText p.text) (Decl.ofText p.text) hw n
      (codeInit (elaborateText p.text) (domainsOfText p.text) none) tr u ∧ (o = .ret → u.ref.ended 0 = true) := by
    generalize elaborateText p.text = code at he hl ⊢
    generalize Decl.ofText p.text = decl at hc ⊢
    obtain ⟨n, u, _, h1, _, h2⟩ := M0a.performs hc hn h (b := 0) (A := []) hl (fun _ => id)
      (zero_carries decl hw _ _ code (domainsOfText p.text)) ((init_pc code _).trans he)
      ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩ (by rw [Nat.zero_add]; exact hf) hs
    exact ⟨n, u, h1, fun ho => by rw [ho] at h2; exact h2⟩
  rwa [← hp.headed.durable] at this

/-- Preservation, there: every run of a program in order that never goes wrong is one of machine A over its text, on
    every hardware with the selected rows, with the same exchanges and the same end, as far as the granted rooms fit the
    address space. -/
theorem Prog.Ok.there (hp : p.Ok) (hw' : Selected p.text hw) {tr : List Exchange} {o : Outcome}
    (h : p.Runs p.number tr o) (hf : space hw.pageWords tr ≤ 2 ^ 64) :
    ∃ n u, RunsA p.text hw n tr u ∧ (o.over → u.ref.ended 0 = true) := by
  obtain ⟨e, h1, h2⟩ := (hp.lines hp.sound).there _ _ h
  have ends : ∀ {e'}, Lines Regs.zero p.code tr e' → (o.over → e' = .ret) →
      ∃ n u, RunsA p.text hw n tr u ∧ (o.over → u.ref.ended 0 = true) := fun hl he =>
    let ⟨n, u, h3, h4⟩ := hp.performs hw' hl hf (hp.steady h)
    ⟨n, u, h3, fun ho => h4 (he ho)⟩
  cases o with
  | fin s =>
    obtain ⟨S, rfl, _⟩ := h2.fin
    have := app_fin h1 rfl (.stop S .done)
    rw [List.append_nil] at this
    exact ends this fun _ => rfl
  | ret =>
    cases e with
    | ret => exact ends (app_stops h1 trivial _) fun _ => rfl
    | _ => exact h2.elim
  | cut _ =>
    cases e with
    | cut => exact ends (app_stops h1 trivial _) False.elim
    | _ => exact h2.elim
  | wrong => exact (hp.sound _ h).elim

/-- What `Prog.Ok.there` asks of a run holds of some run of every program. -/
theorem there_erfuellbar (p : Prog) (hw : Hw) : ∃ tr o, p.Runs p.number tr o ∧ space hw.pageWords tr ≤ 2 ^ 64 :=
  ⟨[], .cut [], .cut _ _, Nat.zero_le _⟩

/-- Preservation in the terms of the goal: for every accepted text there is a program whose core text it is. It never
    goes wrong, and on every hardware on which the selected rows hold, each run of the model without a crash does the
    exchanges of a run of the program, and each run of the program that fits the address space is one of the model. -/
theorem model_preserves (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t) {t : String} (h : M.accepts t = true) :
    ∃ p : Prog, p.Ok ∧ p.text = t ∧ p.Sound ∧ ∀ hw, M.rowsHold t hw →
      (∀ es u, ReachesBy (M.step t hw) (M.init t) es u → (∀ e ∈ es, ¬ Crash e) →
        ∃ tr o, Goes (M.code t) (M.decl t) hw es.length (M.init t) tr u ∧ p.Runs p.number tr o ∧ o ≠ .wrong ∧
          (u.ref.ended 0 = true → o.over)) ∧
      ∀ tr o, p.Runs p.number tr o → space hw.pageWords tr ≤ 2 ^ 64 →
        ∃ n u, Goes (M.code t) (M.decl t) hw n (M.init t) tr u ∧ (o.over → u.ref.ended 0 = true) := by
  rw [ha] at h
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  have hcode : M.code p.text = elaborateText p.text := by
    rw [CodeModel.code, hp.headed.devices, he]
    rfl
  refine ⟨p, hp, rfl, hp.sound, fun hw hr => ?_⟩
  have hw' : Selected p.text hw := ⟨hr.1, hr.2.1⟩
  rw [CodeModel.step, CodeModel.init, hcode]
  exact ⟨fun es u hg hn => hp.backEvents hw' hg hn, fun tr o hg hf => hp.there hw' hg hf⟩

end Gabbro.Core.Lang.M0a
