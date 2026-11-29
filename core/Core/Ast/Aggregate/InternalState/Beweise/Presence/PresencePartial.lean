/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/PresencePartial.lean
  Subject:   Unconditional fragments of the two pinned presence statements, and the
             exact run-lift obligation that remains for the guarded numeric forms.
             No definition or pinned statement changes.
 -/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypSchritt
public import Core.Ziel.Korrektheit.Waechter.WaechterVorwaerts

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Ziel.Korrektheit.WaechterAnalyse

/-- Slot-form heads decode from the local count alone, hence at every reached head. -/
theorem sourceNumericDecodedPresence_slot (tree : Ast.Unit)
    (checked : checkSourceNumericFacts tree = true) :
    let p := fragment .unit tree
    ∀ platform (run : I.Lauf (p.einheit platform)), I.Laeufe (p.einheit platform) run →
      ∀ (cut : I.Schnitt (p.einheit platform) run) (c : Kontext) (b : Befehl),
        let s := run.zeit.zustand cut.val
        kopf p.code s c = some b → numericSlotInstruction b = true →
        ∃ operands, NumericOperands (s.lokal c) b = some operands := by
  intro p platform run valid cut c b s head slot
  have shape : (∃ dst index, b = .lesen dst index) ∨
      (∃ src index type, b = .zuweisen src index type) ∨
      (∃ src index name labels types field, b = .setzeRecordFeld src index name labels types field) ∨
      (∃ n, b = .blockEnde n) := by
    unfold numericSlotInstruction at slot
    cases b <;> simp only [Bool.false_eq_true] at slot ⊢
    all_goals first | exact Or.inl ⟨_, _, rfl⟩ | exact Or.inr (Or.inl ⟨_, _, _, rfl⟩) |
      exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, rfl⟩)) |
      exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
  exact slotForm_decoded (s.lokal c) b shape

/-- The slot forms whose extra operands are unconditional. -/
theorem sourceNumericOperandPresence_slotFrei (tree : Ast.Unit)
    (checked : checkSourceNumericFacts tree = true) :
    let p := fragment .unit tree
    ∀ platform (run : I.Lauf (p.einheit platform)), I.Laeufe (p.einheit platform) run →
      ∀ (cut : I.Schnitt (p.einheit platform) run) (c : Kontext) (b : Befehl),
        let s := run.zeit.zustand cut.val
        kopf p.code s c = some b →
        ((∃ dst index, b = .lesen dst index) ∨ (∃ n, b = .blockEnde n)) →
        NumericExtraOperands (s.lokal c) b := by
  intro p platform run valid cut c b s head shape
  rcases shape with ⟨dst, index, rfl⟩ | ⟨n, rfl⟩ <;> simp only [NumericExtraOperands]

/-- The run lift for the type-location invariant. The boot and the local-free step
    are already discharged; the one remaining premise is preservation across the
    local-writing instruction forms and across call and return edges, which is the
    open step of the brief. -/
theorem TypLage.lauf_mit (p : Fragment) (platform : Plattform)
    (boot : ∀ k machine regions kanaele c,
      TypLage ((p.quellScopeAt ((startdaten p.eingang p.eintritte k machine regions kanaele).lokal c).pc).getD [])
        ((startdaten p.eingang p.eintritte k machine regions kanaele).lokal c))
    (preserve : ∀ (b : Befehl) (r : Rahmen) live, p.code[r.pc]? = some b → r.Aktiv →
      TypLage ((p.quellScopeAt r.pc).getD []) r → b.Privat ∧
        TypLage ((p.quellScopeAt (b.auswerten r live).pc).getD []) (b.auswerten r live)) :
    ∀ (ρ : I.Lauf (p.einheit platform)), I.Laeufe _ ρ → ∀ (t : Nat) c,
      TypLage ((p.quellScopeAt ((ρ.zeit.zustand t).lokal c).pc).getD [])
        ((ρ.zeit.zustand t).lokal c) := by
  apply privatRahmen_lauf p platform
    (fun r => TypLage ((p.quellScopeAt r.pc).getD []) r)
  · exact boot
  · exact preserve

end Gabbro.Core.Ast.InternalState
