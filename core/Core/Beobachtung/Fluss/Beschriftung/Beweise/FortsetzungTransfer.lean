module

public import Core.Beobachtung.Fluss.Beschriftung.Offen.QuellFortsetzung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Ast Ast.Semantik

private theorem maskiereLokal_idempotent (label : Nat → Etikett) (i : Nat)
    (values : List (Option Dynamisch)) :
    maskiereLokal label i (maskiereLokal label i values) = maskiereLokal label i values := by
  induction values generalizing i with
  | nil => rfl
  | cons value rest ih =>
    by_cases visible : oeffentlich (label i) = true
    · simp only [maskiereLokal, if_pos visible, ih]
    · simp only [maskiereLokal, if_neg visible, ih]

private theorem fortsetzungSicht_idempotent (β : Beschriftung) (k : Fortsetzung) :
    quellFortsetzungSicht β (quellFortsetzungSicht β k) = quellFortsetzungSicht β k := by
  have temp : (fun slot => if oeffentlich (β.temp (k.pc - 1) slot) = true then
      (if oeffentlich (β.temp (k.pc - 1) slot) = true then k.temp slot else none) else none) =
      fun slot => if oeffentlich (β.temp (k.pc - 1) slot) = true then k.temp slot else none := by
    funext slot
    by_cases visible : oeffentlich (β.temp (k.pc - 1) slot) = true
    · simp only [if_pos visible]
    · simp only [if_neg visible]
  simp only [quellFortsetzungSicht, maskiereLokal_idempotent]
  let lokale := maskiereLokal (β.lokal (k.pc - 1)) 0 k.lokale
  exact congrArg (fun t => { k with temp := t, lokale := lokale }) temp

theorem quellSicht_maskiert (β : Beschriftung) (r : Rahmen) :
    (r.maskiereFortsetzungen β).quellSicht β = r.quellSicht β := by
  have stack : (r.fortsetzungen.map (quellFortsetzungSicht β)).map (quellFortsetzungSicht β) =
      r.fortsetzungen.map (quellFortsetzungSicht β) := by
    simp only [List.map_map, Function.comp_def, fortsetzungSicht_idempotent]
  simp only [Rahmen.quellSicht, Rahmen.maskiereFortsetzungen, stack]

theorem quellFortsetzungRueckkehr_kommutiert (β : Beschriftung) (r : Rahmen) (result : Option Dynamisch)
    (edges : ∀ k ∈ r.fortsetzungen, QuellFortsetzungKante β k) :
    ((r.maskiereFortsetzungen β).rueckkehr result).quellSicht β =
      (r.rueckkehr result).quellSicht β := by
  cases r with
  | mk pc temp locals ret stop pass upper globals functions stack name measure regions platform environment =>
    cases stack with
    | nil => rfl
    | cons k rest =>
      have same := quellFortsetzungRueckkehr β (quellFortsetzungSicht β k) k
        (Rahmen.start []) (Rahmen.start []) result result (edges k List.mem_cons_self)
        (fortsetzungSicht_idempotent β k) (fun _ => rfl)
      have temps := same.1
      have locals := same.2
      cases binding : k.eingang with
      | none =>
        simp only [Rahmen.rueckkehr, Rahmen.quellSicht, Rahmen.maskiereFortsetzungen,
          Rahmen.sicht, List.map_cons, quellFortsetzungSicht, binding] at temps locals ⊢
        rw [temps, locals]
        simp only [List.map_map, Function.comp_def, fortsetzungSicht_idempotent]
      | some target =>
        simp only [Rahmen.rueckkehr, Rahmen.quellSicht, Rahmen.maskiereFortsetzungen,
          Rahmen.sicht, List.map_cons, quellFortsetzungSicht, binding] at temps locals ⊢
        rw [temps, locals]
        simp only [List.map_map, Function.comp_def, fortsetzungSicht_idempotent]

end Gabbro.Core.Beobachtung
