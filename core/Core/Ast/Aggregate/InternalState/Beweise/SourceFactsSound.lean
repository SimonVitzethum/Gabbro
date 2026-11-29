/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/SourceFactsSound.lean
  Subject:   SOUNDNESS OF THE SOURCE NUMERIC ROWS from the slot-layout premise (S9).
             Slot commands use the layout rows; guarded commands use the frame
             invariant at every ideal cut. No definition or pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.SourceLayout
public import Core.Ast.Aggregate.InternalState.Beweise.SourceFactsTransfer
public import Core.Ziel.Korrektheit.Waechter.WaechterRahmenAlle
public import Core.Ziel.Korrektheit.Waechter.WaechterVorwaerts
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Ziel.Korrektheit.WaechterAnalyse

private theorem keinFremd_of_forward {code : List Befehl}
    (forward : code.all vorwaertsBefehl = true) : code.all keinFremdzugriff = true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hbvor : vorwaertsBefehl b = true := List.all_eq_true.mp forward b hb
  cases b <;>
    simp only [keinFremdzugriff, vorwaertsBefehl, prefixRein, istSteuerung,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.false_and,
      Bool.true_and, Bool.and_true] at hbvor ⊢
  all_goals first | contradiction | exact hbvor

private theorem checkedFactShape (tree : Ast.Unit) (pc : Nat) (b : Befehl)
    (relevant : match b with
      | .liesArray .. | .textIndex .. | .substring .. => True
      | _ => False)
    (hget : (fragment .unit tree).code[pc]? = some b)
    {row : List NumericFact}
    (rowAt : sourceNumericFacts tree pc = some row)
    (rowChecked : row.all NumericFact.check = true) :
    ∃ code fact, row = [fact] ∧ fact.check = true ∧
      guardedNumericFact code b = some fact ∧
      (code = (fragment .unit tree).code ∨
       code = (fragment .unit tree).code.take pc) := by
  let p := fragment .unit tree
  let forward := p.code.all vorwaertsBefehl
  let whole := guardedNumericFact p.code b
  let pref := guardedNumericFact (p.code.take pc) b
  have hsrc : sourceNumericFacts tree pc =
      (if forward && !whole.any NumericFact.check then pref.or whole else whole).map
        (fun f => [f]) := by
    unfold sourceNumericFacts
    cases b <;>
      simp only [List.getElem?_toArray, hget, Option.bind_eq_bind, pure, Option.pure_def]
    all_goals cases relevant
  rw [hsrc] at rowAt
  cases hcond : (forward && !whole.any NumericFact.check) with
  | false =>
      cases hwhole : whole with
      | none => simp [hcond, hwhole] at rowAt
      | some fact =>
          have hrow : row = [fact] := by
            exact (Option.some.inj (by simpa [hcond, hwhole] using rowAt)).symm
          have hfactCheck : fact.check = true := by
            rw [hrow] at rowChecked
            simpa only [List.all_cons, List.all_nil, Bool.and_true] using rowChecked
          refine ⟨p.code, fact, hrow, hfactCheck, ?_, Or.inl rfl⟩
          simpa using hwhole
  | true =>
      cases hpref : pref with
      | none =>
          cases hwhole : whole with
          | none => simp [hcond, hpref, hwhole] at rowAt
          | some fact =>
              have hrow : row = [fact] := by
                exact (Option.some.inj (by simpa [hcond, hpref, hwhole] using rowAt)).symm
              have hfactCheck : fact.check = true := by
                rw [hrow] at rowChecked
                simpa only [List.all_cons, List.all_nil, Bool.and_true] using rowChecked
              refine ⟨p.code, fact, hrow, hfactCheck, ?_, Or.inl rfl⟩
              simpa using hwhole
      | some fact =>
          have hrow : row = [fact] := by
            exact (Option.some.inj (by simpa [hcond, hpref] using rowAt)).symm
          have hfactCheck : fact.check = true := by
            rw [hrow] at rowChecked
            simpa only [List.all_cons, List.all_nil, Bool.and_true] using rowChecked
          refine ⟨p.code.take pc, fact, hrow, hfactCheck, ?_, Or.inr rfl⟩
          simpa [pref] using hpref

private theorem arrayGuardedDescribes (code : List Befehl) (frame : Rahmen)
    (hf : RahmenErfuellt code frame) (base count : Nat)
    (fact : NumericFact)
    (element : Ty .value)
    (hfact : guardedNumericFact code (.liesArray base element count) = some fact)
    (g : Ganzzahl) (hz : frame.zahl (base + 1) = some g) :
    fact.Describes (Span.index g.zahl.wert count) := by
  unfold guardedNumericFact at hfact
  cases hlook : umgebungInt code (base + 1) with
  | none => simp [hlook] at hfact
  | some pair =>
      obtain ⟨lo, hi⟩ := pair
      simp only [hlook, Option.bind_eq_bind, Option.bind_some, pure, Option.pure_def,
        Option.some.injEq] at hfact
      subst fact
      exact arrayFactDescribes code frame hf base count lo hi hlook g hz

private theorem textIndexGuardedDescribes (code : List Befehl) (frame : Rahmen)
    (hf : RahmenErfuellt code frame) (base capacity : Nat)
    (fact : NumericFact)
    (hfact : guardedNumericFact code (.textIndex base capacity) = some fact)
    (d : Dynamisch) (hd : frame.temp base = some d)
    (g : Ganzzahl) (hz : frame.zahl (base + 1) = some g)
    (text : TextValue capacity) (htext : wertAls (.text capacity) d = some text) :
    fact.Describes (Span.index g.zahl.wert text.bytes.size) := by
  unfold guardedNumericFact at hfact
  cases hT : umgebungText code base with
  | none => simp [hT] at hfact
  | some pairT =>
      obtain ⟨minLength, maxLength⟩ := pairT
      cases hI : umgebungInt code (base + 1) with
      | none => simp [hT, hI] at hfact
      | some pairI =>
          obtain ⟨lo, hi⟩ := pairI
          simp only [hT, hI, Option.bind_eq_bind, Option.bind_some, pure, Option.pure_def,
            Option.some.injEq] at hfact
          subst fact
          exact textIndexFactDescribes code frame hf base capacity minLength maxLength lo hi
            hT hI d hd g hz text htext

private theorem substringGuardedDescribes (code : List Befehl) (frame : Rahmen)
    (hf : RahmenErfuellt code frame) (base capacity : Nat)
    (fact : NumericFact)
    (hfact : guardedNumericFact code (.substring base capacity) = some fact)
    (d : Dynamisch) (hd : frame.temp base = some d)
    (first last : Ganzzahl)
    (hzFirst : frame.zahl (base + 1) = some first)
    (hzLast : frame.zahl (base + 2) = some last)
    (text : TextValue capacity) (htext : wertAls (.text capacity) d = some text) :
    fact.Describes ⟨first.zahl.wert, last.zahl.wert, text.bytes.size⟩ := by
  unfold guardedNumericFact at hfact
  cases hT : umgebungText code base with
  | none => simp [hT] at hfact
  | some pairT =>
      obtain ⟨minLength, maxLength⟩ := pairT
      cases hF : umgebungInt code (base + 1) with
      | none => simp [hT, hF] at hfact
      | some pairF =>
          obtain ⟨loFirst, hiFirst⟩ := pairF
          cases hL : umgebungInt code (base + 2) with
          | none => simp [hT, hF, hL] at hfact
          | some pairL =>
              obtain ⟨loLast, hiLast⟩ := pairL
              simp only [hT, hF, hL, Option.bind_eq_bind, Option.bind_some, pure, Option.pure_def,
              Option.some.injEq] at hfact
              subst fact
              exact substringFactDescribes code frame hf base capacity minLength maxLength
                loFirst hiFirst loLast hiLast hT hF hL d hd first last hzFirst hzLast text htext

end Gabbro.Core.Ast.InternalState
