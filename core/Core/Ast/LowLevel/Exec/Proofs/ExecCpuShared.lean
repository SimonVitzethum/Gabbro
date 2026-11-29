module

public import Core.Ast.LowLevel.Exec.Registry
public import Core.Ast.LowLevel.Exec.Proofs.ExecKern

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter
open Gabbro.Core.Annahme
open Gabbro.Core.Aussen

/-- The exec image, setup and empty trace are catalogue-independent; the only
    place a catalogue enters acceptance is its well-formedness. -/
theorem execProgramAkzeptiert (k : Katalog) (hwk : KatalogWohlgeformt k)
    (code : List ExecInstruction) : Annahme.Akzeptiert (execProgram k code) := by
  let E := execProgram k code
  refine ⟨⟨hwk, ?_, ⟨zulassung_m2 _, ?_⟩,
    execProgramFlussLokal _ code, ?_, ?_, ?_, List.nodup_nil⟩, ?_, ?_⟩
  · intro i
    exact execRegelLokal k i
  · apply aussen_gueltig_aus_kontext
    intro run t s c w spur s' step
    cases step with
    | kontext _ _ regel execute =>
      obtain ⟨i, hi, frame, heval, planEq, hu⟩ := regel
      cases (List.cons.inj planEq).1
      obtain ⟨traceEq, nextEq⟩ := execGenauInternal execute
      subst spur
      rw [nextEq, hu]
      simp only [ExecFrame.advance]
      refine ⟨?_, ?_⟩
      · refine ⟨fun _ mem => (List.not_mem_nil mem).elim, [], ?_,
          fun _ mem => (List.not_mem_nil mem).elim⟩
        rw [List.append_nil]
      · intro h q hq hcut hans
        exact h q hq hcut hans
  · exact schrankenLokal_leer rfl rfl rfl
  · exact Gabbro.Core.Annahme.abschnittWartefrei_ohne_blockade _ fun _ _ _ hb => hb
  · exact execDomaenenLokal _ _
  · intro ρ lauf
    change (∀ p ∈ ([] : List (ExecState → Prop)), p (I.startzustand E ρ.start).2) ∧
      (∀ t : I.Schnitt E ρ, ∀ p ∈ ([] : List (ExecState → Prop)), p (ρ.zeit.zustand t.val)) ∧
      (∀ t : I.Schnitt E ρ, (∀ c, E.system.fertig (ρ.zeit.zustand t.val) c) →
        ∀ p ∈ ([] : List (ExecState → Prop)), p (ρ.zeit.zustand t.val))
    exact ⟨fun _ h => (List.not_mem_nil h).elim,
      fun _ _ h => (List.not_mem_nil h).elim,
      fun _ _ _ h => (List.not_mem_nil h).elim⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro ρ lauf t op args need
      exact False.elim need
    · intro ρ lauf t waiting
      obtain ⟨C, nonEmpty, blocked⟩ := waiting
      obtain ⟨c, hc⟩ := nonEmpty
      obtain ⟨b, hb, _⟩ := blocked c hc
      simpa only [execProgram] using hb
    · intro ρ lauf t l h holder bound
      have hnone : E.schranken.halten l = none := by
        rfl
      rw [hnone] at bound
      exact (bound rfl).elim

end Gabbro.Core.Ast.LowLevel
