/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/DirectExecutionCoverage.lean
  Subject:   COVERAGE OF THE DIRECT NUMERIC TRANSFERS (S9).
             The source-fact soundness statement supplies the typed operands of each
             reached head. Five instruction forms are constructed from those facts
             and the frame's own integer/value slots; the three forms whose carrier
             is not part of the emitted fact are isolated in one explicit assumption.
             No definition, model or pinned statement is changed.
-/
module

public import Core.Ast.Aggregate.InternalState.DirectExecution
public import Core.Ast.Aggregate.InternalState.SourceFactsRegistry
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- The three forms whose typed carrier is not decoded by `NumericOperands`.
    Coverage of them is the remaining obligation of the direct transfer. -/
theorem numericDirectExecution_of_sound
    (sound : SourceNumericFactsSoundAussage)
    (carried :
      ∀ (tree : Ast.Unit), checkSourceNumericFacts tree = true →
        let p := fragment .unit tree
        ∀ platform (run : I.Lauf (p.einheit platform)), I.Laeufe (p.einheit platform) run →
          ∀ (cut : I.Schnitt (p.einheit platform) run) (c : Kontext) (b : Befehl),
            let s := run.zeit.zustand cut.val
            kopf p.code s c = some b → requiresNumericFacts b = true →
            (match b with
             | .liesArray _ _ _ => True
             | .zuweisen _ _ _ => True
             | .setzeRecordFeld _ _ _ _ _ _ => True
             | _ => False) →
            ∃ after, DirectNumericTransfer (s.lokal c) b after) :
    NumericDirectExecutionAussage := by
  intro tree checked p platform run valid cut c b s head required
  have rows : checkNumericFragment p (sourceNumericFacts tree) = true :=
    (Bool.and_eq_true_iff.mp checked).2
  obtain ⟨row, operands, rowAt, decoded, describes⟩ :=
    sound tree checked platform run valid cut c b head required
  have inBounds := numericBoundsAtHead rows head required rowAt describes
  cases b with
  | lesen dst index =>
      have decoded' : some [Span.index index (s.lokal c).lokale.length] = some operands := by
        simpa only [NumericOperands, numericOperandDecoder] using decoded
      have eq : [Span.index index (s.lokal c).lokale.length] = operands := Option.some.inj decoded'
      have mem : Span.index index (s.lokal c).lokale.length ∈ operands := by
        rw [← eq]
        exact List.mem_cons_self
      have bd := inBounds _ mem
      have lt : index < (s.lokal c).lokale.length := by
        have hle : (index : Int) + 1 ≤ ((s.lokal c).lokale.length : Int) := by
          simpa only [Span.index] using bd.2.2
        omega
      exact ⟨_, .localRead dst ⟨index, lt⟩⟩
  | blockEnde count =>
      have decoded' : some [Span.length count (s.lokal c).lokale.length] = some operands := by
        simpa only [NumericOperands, numericOperandDecoder] using decoded
      have eq : [Span.length count (s.lokal c).lokale.length] = operands := Option.some.inj decoded'
      have mem : Span.length count (s.lokal c).lokale.length ∈ operands := by
        rw [← eq]
        exact List.mem_cons_self
      have bd := inBounds _ mem
      have fits : count ≤ (s.lokal c).lokale.length := by
        have hle : (count : Int) ≤ ((s.lokal c).lokale.length : Int) := by
          simpa only [Span.length] using bd.2.2
        omega
      exact ⟨_, .drop count fits⟩
  | textLength base capacity =>
      cases htext : (s.lokal c).temp base |>.bind (wertAls (.text capacity)) with
      | none =>
          simp only [NumericOperands, numericOperandDecoder, htext, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def, pure, id_eq, s] at decoded
          change (none : Option (List (Span Int))) = some operands at decoded
          cases decoded
      | some text =>
          have decoded' : some [Span.length text.bytes.size capacity] = some operands := by
            simpa only [NumericOperands, numericOperandDecoder, htext, Option.bind_eq_bind, Option.bind_some, Option.pure_def, pure, id_eq, s] using decoded
          have eq : [Span.length text.bytes.size capacity] = operands := Option.some.inj decoded'
          have mem : Span.length text.bytes.size capacity ∈ operands := by
            rw [← eq]
            exact List.mem_cons_self
          exact ⟨_, .textLength base capacity text htext⟩
  | liesArray base element count =>
      cases hzahl : (s.lokal c).zahl (base + 1) with
      | none =>
          have hganz : (s.lokal c).ganz (base + 1) = none := by
            simp only [Rahmen.ganz, hzahl, Option.map_none]
          simp only [NumericOperands, numericOperandDecoder, hganz, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def, pure, id_eq, s] at decoded
          change (none : Option (List (Span Int))) = some operands at decoded
          cases decoded
      | some index =>
          have hganz : (s.lokal c).ganz (base + 1) = some index.zahl.wert := by
            simp only [Rahmen.ganz, hzahl, Option.map_some]
          have decoded' : some [Span.index index.zahl.wert count] = some operands := by
            simpa only [NumericOperands, numericOperandDecoder, hganz, Option.bind_eq_bind, Option.bind_some, Option.pure_def, pure, id_eq, s] using decoded
          have eq : [Span.index index.zahl.wert count] = operands := Option.some.inj decoded'
          have mem : Span.index index.zahl.wert count ∈ operands := by
            rw [← eq]
            exact List.mem_cons_self
          have bd := inBounds _ mem
          have nonneg : 0 ≤ index.zahl.wert := bd.1
          have inBound : index.zahl.wert.toNat < count := by
            have hle : index.zahl.wert + 1 ≤ (count : Int) := by
              simpa only [Span.index] using bd.2.2
            omega
          cases harr : (s.lokal c).temp base |>.bind (wertAls (.array element count)) with
          | none =>
              exact carried tree checked platform run valid cut c (.liesArray base element count)
                head required (by simp)
          | some values =>
              exact ⟨_, .arrayRead base element count values index nonneg inBound harr hzahl⟩
  | textIndex base capacity =>
      cases htext : (s.lokal c).temp base |>.bind (wertAls (.text capacity)) with
      | none =>
          simp only [NumericOperands, numericOperandDecoder, htext, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def, pure, id_eq, s] at decoded
          change (none : Option (List (Span Int))) = some operands at decoded
          cases decoded
      | some text =>
          cases hzahl : (s.lokal c).zahl (base + 1) with
          | none =>
              have hganz : (s.lokal c).ganz (base + 1) = none := by
                simp only [Rahmen.ganz, hzahl, Option.map_none]
              simp only [NumericOperands, numericOperandDecoder, htext, hganz, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def, pure, id_eq, s] at decoded
              change (none : Option (List (Span Int))) = some operands at decoded
              cases decoded
          | some index =>
              have hganz : (s.lokal c).ganz (base + 1) = some index.zahl.wert := by
                simp only [Rahmen.ganz, hzahl, Option.map_some]
              have decoded' : some [Span.index index.zahl.wert text.bytes.size] = some operands := by
                simpa only [NumericOperands, numericOperandDecoder, htext, hganz, Option.bind_eq_bind, Option.bind_some, Option.pure_def, pure, id_eq, s] using decoded
              have eq : [Span.index index.zahl.wert text.bytes.size] = operands := Option.some.inj decoded'
              have mem : Span.index index.zahl.wert text.bytes.size ∈ operands := by
                rw [← eq]
                exact List.mem_cons_self
              have bd := inBounds _ mem
              have nonneg : 0 ≤ index.zahl.wert := bd.1
              have inBound : index.zahl.wert.toNat < text.bytes.size := by
                have hle : index.zahl.wert + 1 ≤ (text.bytes.size : Int) := by
                  simpa only [Span.index] using bd.2.2
                omega
              exact ⟨_, .textRead base capacity text index nonneg inBound htext hzahl⟩
  | substring base capacity =>
      cases htext : (s.lokal c).temp base |>.bind (wertAls (.text capacity)) with
      | none =>
          simp only [NumericOperands, numericOperandDecoder, htext, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def, pure, id_eq, s] at decoded
          change (none : Option (List (Span Int))) = some operands at decoded
          cases decoded
      | some text =>
          cases hfirst : (s.lokal c).zahl (base + 1) with
          | none =>
              have hganz : (s.lokal c).ganz (base + 1) = none := by
                simp only [Rahmen.ganz, hfirst, Option.map_none]
              simp only [NumericOperands, numericOperandDecoder, htext, hganz, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def, pure, id_eq, s] at decoded
              change (none : Option (List (Span Int))) = some operands at decoded
              cases decoded
          | some first =>
              cases hlast : (s.lokal c).zahl (base + 2) with
              | none =>
                  have hganz : (s.lokal c).ganz (base + 2) = none := by
                    simp only [Rahmen.ganz, hlast, Option.map_none]
                  simp only [NumericOperands, numericOperandDecoder, htext, hganz, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def, pure, id_eq, s] at decoded
                  have hg1 : ((run.zeit.zustand cut.val).lokal c).ganz (base + 1) = some first.zahl.wert := by
                    simp only [Rahmen.ganz, hfirst, Option.map_some, s]
                  rw [hg1] at decoded
                  change (none : Option (List (Span Int))) = some operands at decoded
                  cases decoded
              | some last =>
                  have hganzFirst : (s.lokal c).ganz (base + 1) = some first.zahl.wert := by
                    simp only [Rahmen.ganz, hfirst, Option.map_some]
                  have hganzLast : (s.lokal c).ganz (base + 2) = some last.zahl.wert := by
                    simp only [Rahmen.ganz, hlast, Option.map_some]
                  have decoded' : some [⟨first.zahl.wert, last.zahl.wert, text.bytes.size⟩] = some operands := by
                    simpa only [NumericOperands, numericOperandDecoder, htext, hganzFirst, hganzLast, Option.bind_eq_bind, Option.bind_some, Option.pure_def, pure, id_eq, s] using decoded
                  have eq : [⟨first.zahl.wert, last.zahl.wert, text.bytes.size⟩] = operands :=
                    Option.some.inj decoded'
                  have mem : (⟨first.zahl.wert, last.zahl.wert, text.bytes.size⟩ : Span Int) ∈ operands := by
                    rw [← eq]
                    exact List.mem_cons_self
                  have bd := inBounds _ mem
                  have valid : 0 ≤ first.zahl.wert ∧ first.zahl.wert ≤ last.zahl.wert ∧
                      last.zahl.wert ≤ (text.bytes.size : Int) := ⟨bd.1, bd.2.1, bd.2.2⟩
                  exact ⟨_, .slice base capacity text first last valid htext hfirst hlast⟩
  | zuweisen source slot type =>
      exact carried tree checked platform run valid cut c (.zuweisen source slot type)
        head required (by simp)
  | setzeRecordFeld source slot name labels types field =>
      exact carried tree checked platform run valid cut c
        (.setzeRecordFeld source slot name labels types field) head required (by simp)
  | _ =>
      simp only [requiresNumericFacts, numericOperandDecoder, Option.isSome_none] at required
      cases required

end Gabbro.Core.Ast.InternalState
