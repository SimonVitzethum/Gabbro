module

public import Core.Lang.M0a.Proofs.Decls.Accepted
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
theorem Prog.Lone.performs (hp : p.Lone) (hw' : Selected p.text hw) {tr : List Exchange} {o : End}
    (h : Lines Regs.zero p.code tr o) (hf : space hw.pageWords tr ≤ 2 ^ 64) (hs : Tale.Fits ⟨[], []⟩ tr) :
    ∃ n u, PlaysA p.text hw n tr u ∧ (o = .ret → u.ref.ended 0 = true) := by
  have hc := hp.calm hw'
  have he := hp.entry 0
  have hl := Prog.Ok.holding (p := p)
  have hn := Prog.Ok.names (p := p)
  have : ∃ n u, Plays (elaborateText p.text) (Decl.ofText p.text) hw n
      (codeInit (elaborateText p.text) (domainsOfText p.text) none) tr u ∧ (o = .ret → u.ref.ended 0 = true) := by
    generalize elaborateText p.text = code at he hl ⊢
    generalize Decl.ofText p.text = decl at hc ⊢
    obtain ⟨n, u, _, h1, _, h2⟩ := M0a.performs hc hn h hp.code_plain (b := 0) (A := ⟨[], []⟩) hl (fun _ => id)
      (zero_carries decl hw _ _ code (domainsOfText p.text) hc.main) ((init_pc code _).trans he)
      ⟨fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun _ => Nat.zero_le _⟩
        (by rw [Nat.zero_add]; exact hf) hs
    exact ⟨n, u, h1, fun ho => by rw [ho] at h2; exact h2⟩
  rwa [← hp.headed.durable] at this

/-- Every run of a program in order is one of machine A over its text in which the outside does nothing but answer. -/
theorem Prog.Lone.played (hp : p.Lone) (hw' : Selected p.text hw) {tr : List Exchange} {o : Outcome}
    (h : p.Runs p.number tr o) (hf : space hw.pageWords tr ≤ 2 ^ 64) :
    ∃ n u, PlaysA p.text hw n tr u ∧ (o.over → u.ref.ended 0 = true) := by
  have h' : Run p.number [] (p.bodyOf 0) tr o := by
    rw [p.bodyOf_zero, p.main_eq hp.no_locks]
    exact (Prog.runs_iff hp.no_locks).mp h
  have hcode : p.code = ((p.bodyOf 0).low p.number [] 0).1.app (.atom .stop .done) := by
    rw [p.bodyOf_zero]
    rw [p.code_split hp.no_locks, p.lowBody_main hp.no_locks]
  obtain ⟨e, h1, h2⟩ := (p.numberAt_zero ▸ hp.lines hp.no_locks (hp.sound p.zero_context)).there _ _ h'
  have ends : ∀ {e'}, Lines Regs.zero (((p.bodyOf 0).low p.number [] 0).1.app (.atom .stop .done)) tr e' → (o.over →
      e' = .ret) →
      ∃ n u, PlaysA p.text hw n tr u ∧ (o.over → u.ref.ended 0 = true) := fun hl he =>
    let ⟨n, u, h3, h4⟩ := hp.performs hw' (hcode ▸ hl) hf (hp.fits h)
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
  | wrong => exact (hp.sound p.zero_context _ (by rw [p.numberAt_zero]; exact h')).elim

/-- Preservation, there: every run of a program in order that never goes wrong is one of machine A over its text, on
    every hardware with the selected rows, with the same exchanges and the same end, as far as the granted rooms fit the
    address space. -/
theorem Prog.Lone.there (hp : p.Lone) (hw' : Selected p.text hw) {tr : List Exchange} {o : Outcome}
    (h : p.Runs p.number tr o) (hf : space hw.pageWords tr ≤ 2 ^ 64) :
    ∃ n u, RunsA p.text hw n tr u ∧ (o.over → u.ref.ended 0 = true) :=
  let ⟨n, u, h1, h2⟩ := hp.played hw' h hf
  ⟨n, u, h1.1, h2⟩

/-- What `Prog.Lone.there` asks of a run holds of some run of every program. -/
theorem there_erfuellbar (p : Prog) (hw : Hw) : ∃ tr o, p.Runs p.number tr o ∧ space hw.pageWords tr ≤ 2 ^ 64 :=
  ⟨[], .cut [], .inl ⟨rfl, List.nil_prefix⟩, Nat.zero_le _⟩

/-- What `Prog.Ok.lines` asks of a program holds of one. -/
theorem Prog.Sound_erfuellbar : ∃ p : Prog, p.Ok ∧ ∀ c ∈ p.contexts, p.Sound c :=
  ⟨asker, asker_ok, fun _ => asker_ok.sound⟩

/-- The program and its core text under the model `M` have the same runs: on every hardware on which the selected rows
    hold, each run of the model without a crash does the exchanges of a run of the program that has not gone wrong, and
    each run of the program that fits the address space is one of the model. -/
def Prog.RunsAlike (p : Prog) (M : CodeModel) : Prop :=
  ∀ hw, M.rowsHold p.text hw →
    (∀ es u, ReachesBy (M.step p.text hw) (M.init p.text) es u → (∀ e ∈ es, ¬ Crash e) →
      ∃ tr o, Goes (M.code p.text) (M.decl p.text) hw es.length (M.init p.text) tr u ∧ p.Runs p.number tr o ∧
        o ≠ .wrong ∧ (u.ref.ended 0 = true → o.over)) ∧
    ∀ tr o, p.Runs p.number tr o → space hw.pageWords tr ≤ 2 ^ 64 →
      ∃ n u, Goes (M.code p.text) (M.decl p.text) hw n (M.init p.text) tr u ∧ (o.over → u.ref.ended 0 = true)

/-- Preservation for a given program in order. -/
theorem Prog.Lone.preserved (hp : p.Lone) (M : CodeModel) (he : ∀ t, M.elaborate t = elaborateText t) :
    p.RunsAlike M := by
  have hcode : M.code p.text = elaborateText p.text := by
    rw [CodeModel.code, hp.headed.devices, he]
    rfl
  intro hw hr
  have hw' : Selected p.text hw := ⟨hr.1, hr.2.1⟩
  rw [CodeModel.step, CodeModel.init, hcode]
  exact ⟨fun es u hg hn => hp.backEvents hw' hg hn, fun tr o hg hf => hp.there hw' hg hf⟩

/-- Preservation in the terms of the goal: every accepted text is the core text of a program in order that never goes
    wrong and, when it is the text of one context, has the runs of the model over the text. -/
theorem model_preserves (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t) {t : String} (h : M.accepts t = true) :
    ∃ p : Prog, p.Ok ∧ p.text = t ∧ (∀ c ∈ p.contexts, p.Sound c) ∧ (p.code.alone = true → p.RunsAlike M) := by
  rw [ha] at h
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  exact ⟨p, hp, rfl, fun _ => hp.sound, fun h => Prog.Lone.preserved ⟨hp, h⟩ M he⟩

end Gabbro.Core.Lang.M0a
