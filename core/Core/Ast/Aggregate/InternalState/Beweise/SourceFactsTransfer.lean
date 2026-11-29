/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/SourceFactsTransfer.lean
  Subject:   Transfer lemmas for SourceNumericFactsSoundAussage (S9).
             A checked source row at a reached head is available and checked;
             the static interval, slot and length facts describe the decoded
             operands once the frame satisfies the joined environments and the
             static local extent agrees with the runtime local count. The two
             run invariants are not supplied by checkSourceNumericFacts, so the
             general soundness statement is not claimed here.
-/
module

public import Core.Ast.Aggregate.InternalState.SourceFacts
public import Core.Ziel.Korrektheit.Waechter.WaechterBedarf
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Ziel.Korrektheit.WaechterAnalyse

/-- At a checked numeric head the static row is present and every fact of it passes
    its own numeric check. This is the availability half of `NumericFactsAtHeads`. -/
private theorem rowAtCheckedHead {p : Fragment} {facts : Nat → Option (List NumericFact)}
    (checked : checkNumericFragment p facts = true)
    {s : Zustand} {c : Kontext} {b : Befehl}
    (head : kopf p.code s c = some b) (required : requiresNumericFacts b = true) :
    ∃ row, facts (s.lokal c).pc = some row ∧ row.all NumericFact.check = true := by
  have located : (b, (s.lokal c).pc) ∈ p.code.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (Gabbro.Core.Ast.Semantik.kopf_code head)
  unfold checkNumericFragment checkNumericCode at checked
  have accepted := List.all_eq_true.mp checked _ located
  change (if requiresNumericFacts b then
      (facts (s.lokal c).pc).any (fun r => !r.isEmpty && r.all NumericFact.check)
    else true) = true at accepted
  simp only [required, if_true] at accepted
  cases hfacts : facts (s.lokal c).pc with
  | none =>
      simp only [hfacts, Option.any_none, Bool.false_eq_true] at accepted
  | some row =>
      have hcheck : (!row.isEmpty && row.all NumericFact.check) = true := by
        simpa only [hfacts, Option.any_some] using accepted
      have hconj : (!row.isEmpty = true) ∧ (row.all NumericFact.check = true) := by
        simpa only [Bool.and_eq_true] using hcheck
      exact ⟨row, hfacts, hconj.2⟩

/-- A slot fact describes the local operand once the emitted extent equals the
    runtime local count. -/
private theorem slotFactDescribes (index : Nat) (extent : Int) (frame : Rahmen)
    (hextent : extent = (frame.lokale.length : Int)) :
    NumericFact.Describes
      (.index (Interval.point (index : Int)) (Interval.point extent))
      (Span.index (index : Int) (frame.lokale.length : Int)) := by
  unfold NumericFact.Describes Span.index Interval.point Interval.Contains
  refine ⟨(index : Int), (frame.lokale.length : Int), rfl, ⟨le_rfl, le_rfl⟩, ?_⟩
  rw [hextent]
  exact ⟨le_rfl, le_rfl⟩

/-- A length fact describes its operand without any run premise: the text value
    carries its own capacity bound. -/
private theorem textLengthFactDescribes (capacity : Nat) (text : TextValue capacity) :
    NumericFact.Describes
      (.span ⟨Interval.point 0, ⟨0, (capacity : Int)⟩, Interval.point (capacity : Int)⟩)
      (Span.length (text.bytes.size : Int) (capacity : Int)) := by
  unfold NumericFact.Describes Span.Abstracts Span.length Interval.point Interval.Contains
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨le_rfl, le_rfl⟩
  · constructor
    · exact Int.ofNat_nonneg _
    · have hb := text.bound
      omega
  · exact ⟨le_rfl, le_rfl⟩

/-- An array-read fact describes its operand when the joined integer environment
    is satisfied at the frame. -/
private theorem arrayFactDescribes (code : List Befehl) (frame : Rahmen)
    (hf : RahmenErfuellt code frame) (base count : Nat) (lo hi : Int)
    (hlook : umgebungInt code (base + 1) = some (lo, hi)) (g : Ganzzahl)
    (hz : frame.zahl (base + 1) = some g) :
    NumericFact.Describes (.index ⟨lo, hi⟩ (Interval.point (count : Int)))
      (Span.index g.zahl.wert (count : Int)) := by
  unfold NumericFact.Describes Span.index Interval.point Interval.Contains
  refine ⟨g.zahl.wert, (count : Int), rfl, ?_, ?_⟩
  · exact hf.1 (base + 1) lo hi hlook g hz
  · exact ⟨le_rfl, le_rfl⟩

/-- A text-index fact describes its operand when both joined environments are
    satisfied at the frame. -/
private theorem textIndexFactDescribes (code : List Befehl) (frame : Rahmen)
    (hf : RahmenErfuellt code frame) (base capacity : Nat)
    (minLength maxLength : Nat) (lo hi : Int)
    (hT : umgebungText code base = some (minLength, maxLength))
    (hI : umgebungInt code (base + 1) = some (lo, hi))
    (d : Dynamisch) (hd : frame.temp base = some d)
    (g : Ganzzahl) (hz : frame.zahl (base + 1) = some g)
    (text : TextValue capacity) (htext : wertAls (.text capacity) d = some text) :
    NumericFact.Describes (.index ⟨lo, hi⟩ ⟨(minLength : Int), (maxLength : Int)⟩)
      (Span.index g.zahl.wert (text.bytes.size : Int)) := by
  obtain ⟨cap, v, hdtext, hbytes⟩ := wertAls_text_form htext
  have hsize := hf.2.1 base minLength maxLength hT d hd cap v hdtext
  unfold NumericFact.Describes Span.index Interval.Contains
  refine ⟨g.zahl.wert, (text.bytes.size : Int), rfl, ?_, ?_⟩
  · exact hf.1 (base + 1) lo hi hI g hz
  · constructor
    · rw [← hbytes]
      have hs := hsize.1
      omega
    · rw [← hbytes]
      have hs := hsize.2
      omega

/-- A substring fact describes its operand when the text-length and both integer
    environments are satisfied at the frame. -/
private theorem substringFactDescribes (code : List Befehl) (frame : Rahmen)
    (hf : RahmenErfuellt code frame) (base capacity : Nat)
    (minLength maxLength : Nat) (loFirst hiFirst loLast hiLast : Int)
    (hT : umgebungText code base = some (minLength, maxLength))
    (hFirst : umgebungInt code (base + 1) = some (loFirst, hiFirst))
    (hLast : umgebungInt code (base + 2) = some (loLast, hiLast))
    (d : Dynamisch) (hd : frame.temp base = some d)
    (first last : Ganzzahl)
    (hzFirst : frame.zahl (base + 1) = some first)
    (hzLast : frame.zahl (base + 2) = some last)
    (text : TextValue capacity) (htext : wertAls (.text capacity) d = some text) :
    NumericFact.Describes
      (.span ⟨⟨loFirst, hiFirst⟩, ⟨loLast, hiLast⟩,
        ⟨(minLength : Int), (maxLength : Int)⟩⟩)
      ⟨first.zahl.wert, last.zahl.wert, (text.bytes.size : Int)⟩ := by
  obtain ⟨cap, v, hdtext, hbytes⟩ := wertAls_text_form htext
  have hsize := hf.2.1 base minLength maxLength hT d hd cap v hdtext
  unfold NumericFact.Describes Span.Abstracts Interval.Contains
  refine ⟨?_, ?_, ?_⟩
  · exact hf.1 (base + 1) loFirst hiFirst hFirst first hzFirst
  · exact hf.1 (base + 2) loLast hiLast hLast last hzLast
  · constructor
    · rw [← hbytes]
      have hs := hsize.1
      omega
    · rw [← hbytes]
      have hs := hsize.2
      omega

end Gabbro.Core.Ast.InternalState
