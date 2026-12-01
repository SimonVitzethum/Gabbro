/-
  File:      core/Core/Aussen/Bindung.lean
  Subject:   VALIDITY AT COMMIT (PERFECT-MODEL §4, step M10): every current identity, right,
             generation and precondition an effect uses holds at its COMMIT, across every
             object it touches: established in the same catalogue event through its own handle.
             No row states stability for any object: an effect whose authorisation rests only
             on an earlier answer is NOT valid at commit under the arbitrary-change rely
             (`fruehere_antwort_ungueltig`); an atomically revalidated operation is valid even
             when its choice depended on an earlier answer (`revalidiert_gueltig`). A program
             that relied on foreign-process stability is refused; revalidation at commit is
             unaffected.
-/
module

public import Core.Katalog.Erfuellbar

@[expose] public section

namespace Gabbro.Core.Aussen

open Gabbro.Core.Katalog

/-- **Validity at commit** of an effect over its touched objects: every identity, right,
    generation and precondition holds at the commit snapshot — established in the same
    catalogue event through the program's own handle. -/
inductive GueltigBeiCommit (p : Plattform) (s : AussenSicht) (q : Frage) : Prop
  | frisch (alle : q.zugriffe.all (s.gueltig q.endpoint) = true) :
      GueltigBeiCommit p s q

/-- A dead outside proves nothing: no access through it is valid at commit. -/
theorem tot_gueltig_falsch (s : AussenSicht) (e : Endpunkt) (t : Zugriff)
    (tot : ∀ o, (s.objects o).alive = false) :
    s.gueltig e t = false := by
  have h := tot t.handle.origin.object
  simp only [AussenSicht.gueltig, h, Bool.and_false, Bool.false_and]

/-- **An effect whose authorisation rests only on an earlier answer is NOT valid at commit**
    under the arbitrary-change rely: the outside is constructed explicitly with every
    object dead, so the same-event check fails. -/
theorem fruehere_antwort_ungueltig (p : Plattform) (s₁ : AussenSicht) (q : Frage)
    (t : Zugriff) (mem : t ∈ q.zugriffe) :
    ∃ s₂ : AussenSicht, (∀ o, (s₂.objects o).alive = false) ∧
      ¬ GueltigBeiCommit p s₂ q := by
  refine ⟨{ s₁ with objects := fun _ => ⟨0, false, false, [], fun _ => 0⟩ }, ?_, ?_⟩
  · intro o
    rfl
  · intro hval
    cases hval with
    | frisch alle =>
      have htrue := (List.all_eq_true.mp alle) t mem
      have hfalse := tot_gueltig_falsch
        ({ s₁ with objects := fun _ => ⟨0, false, false, [], fun _ => 0⟩ } : AussenSicht)
        q.endpoint t (fun _ => rfl)
      rw [hfalse] at htrue
      exact Bool.false_ne_true htrue

/-- The successful catalogue event checks all the touched handles in its commit view. -/
theorem atomar_gueltig {p s q a} (antwort : atomar p s q = .antwort a)
    (erfolg : a.result.isOk = true) : GueltigBeiCommit p s q := by
  cases h : a.result with
  | ok _ => exact .frisch (List.all_eq_true.mpr (atomar_aktuell antwort h).2.2)
  | error _ => rw [h] at erfolg; cases erfolg

/-- **An atomically revalidated operation is valid at commit even when its choice depended
    on an earlier answer**: the commit snapshot establishes every touched identity, right,
    generation and precondition through its own handle. -/
theorem revalidiert_gueltig (p : Plattform) (s : AussenSicht) (q : Frage) (a : Antwort)
    (a₀ : Antwort) (v₀ : AussenWert) (kam : a₀.result = .ok v₀)
    (wahl : AussenWert → Frage) (entschieden : q = wahl v₀)
    (antwort : atomar p s q = .antwort a) (erfolg : a.result.isOk = true) :
    GueltigBeiCommit p s q := by
  exact atomar_gueltig antwort erfolg

/-- Satisfiability: a hosted read is valid at commit. -/
theorem gueltig_erfuellbar (p : Plattform) (bytes : List UInt8) :
    ∃ s q a, GueltigBeiCommit p s q ∧ atomar p s q = .antwort a ∧
      a.result.isOk = true := by
  obtain ⟨s, q, a, _, _, reply, result⟩ := hosted_lesen_erfuellbar p bytes
  have ok : a.result.isOk = true := by simp only [result, Except.isOk, Except.toBool]
  exact ⟨s, q, a,
    .frisch (List.all_eq_true.mpr (atomar_aktuell reply result).2.2), reply, ok⟩

/-- Satisfiability of the negative bundle: an earlier hosted answer succeeds, and a
    changed outside kills the same question. -/
theorem ungueltig_erfuellbar (p : Plattform) (bytes : List UInt8) :
    ∃ s₁ q a s₂, atomar p s₁ q = .antwort a ∧ a.result.isOk = true ∧
      (∀ o, (s₂.objects o).alive = false) ∧ ¬ GueltigBeiCommit p s₂ q := by
  let handle : Handle := ⟨0, ⟨⟨.hosted, 0⟩, 0⟩, [.read]⟩
  let q : Frage := ⟨.hosted, handle, [], .read⟩
  let s : AussenSicht :=
    ⟨fun _ => ⟨0, true, true, bytes, fun _ => 0⟩,
      fun e i => if e = .hosted ∧ i = 0 then some handle else none, fun _ _ => none⟩
  have reply : atomar p s q = .antwort ⟨handle.origin, [handle.origin], .ok (.data bytes)⟩ := rfl
  have ok : (⟨handle.origin, [handle.origin], .ok (.data bytes)⟩ : Antwort).result.isOk = true := by
    simp only [Except.isOk, Except.toBool]
  obtain ⟨s₂, tot, nval⟩ := fruehere_antwort_ungueltig p s q
    ⟨q.handle, q.operation.required⟩ List.mem_cons_self
  exact ⟨s, q, _, s₂, reply, ok, tot, nval⟩

/-- The removed `stabil` branch is refuted: a question whose same-event check fails on a
    snapshot is not valid at commit on it. What only the stability branch validated is now
    refused. -/
theorem stabil_zweig_entfernt (p : Plattform) (s : AussenSicht) (q : Frage)
    (strikt : q.zugriffe.all (s.gueltig q.endpoint) = false) :
    ¬ GueltigBeiCommit p s q := by
  intro hval
  cases hval with
  | frisch alle =>
    rw [strikt] at alle
    exact Bool.false_ne_true alle

end Gabbro.Core.Aussen
